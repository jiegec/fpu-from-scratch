#!/usr/bin/env python3
"""Synthesize FMul V1-V5 on Nangate45 and optimize timing at a target period.

Two backends are available.  The default is the original Yosys + OpenROAD
flow; ``--tool dc`` runs Synopsys Design Compiler instead.

Per design with ``--tool openroad`` (default):

  generated/sv/<fmt>/FMulV<n>.sv
      -> RTL register wrapper (Verilog reg / always @(posedge clk))
      -> Yosys/ABC + dfflibmap        (Nangate45 gate netlist + cell area)
      -> OpenROAD floorplan + global placement
      -> estimate_parasitics -placement
      -> report_checks                 (placed, before repair)
      -> repair_timing -setup          (size up / buffer / pin swap / clone)
      -> report_checks, report_design_area

Per design with ``--tool dc``:

  generated/sv/<fmt>/FMulV<n>.sv
      -> RTL register wrapper (Verilog reg / always @(posedge clk))
      -> Design Compiler link/uniquify/ungroup
      -> compile_ultra at --period (no retiming)
      -> ddc/sdf/syn.v/sdc + DC reports
      -> area and worst-path slack/time from report_area/report_timing

The register wrapper is mandatory: it registers both the inputs and the
outputs, so every path is a real DFF -> FMul -> DFF path.  The wrapper is
plain Verilog regs; Yosys maps its flops with dfflibmap for OpenROAD, and
Design Compiler maps them for the DC backend.  Because both IO sides are
registered, no input/output delays are applied in the DC flow and register
optimization/retiming is disabled: the reported path is exactly the
combinational FMul between the input and output registers.

Area is the total standard-cell area, including the input/output registers.
Timing is the worst register-to-register path.  The OpenROAD flow is pre-route:
parasitics come from placement, not detailed route, so it is not signoff.  DC
timing uses wire-load models, which is likewise not signoff.

Examples:

  python3 scripts/synth_fmul.py --generate --jobs 4
  python3 scripts/synth_fmul.py --fmt bf16 --version v5 --jobs 1
  python3 scripts/synth_fmul.py --no-repair --jobs 4
  python3 scripts/synth_fmul.py --tool dc --fmt bf16 --version v1 --jobs 1

OpenROAD and dc_shell are not always in PATH.  Pass the binaries explicitly
if needed:

  OPENROAD=/path/to/openroad/bin/openroad python3 scripts/synth_fmul.py
  python3 scripts/synth_fmul.py --tool dc --dc-shell /path/to/dc_shell

For DC, ``--dc-setup`` (default ``~/library.tcl``) is sourced first and
supplies target_library/link_library.  ``--dc-lib`` can override them with a
comma-separated list of .db files.
"""

import argparse
import csv
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CACHE = os.path.join(ROOT, ".cache")
LIB = os.path.join(CACHE, "nangate45", "NangateOpenCellLibrary_typical.lib")
TECH_LEF = os.path.join(CACHE, "nangate45", "NangateOpenCellLibrary.tech.lef")
MACRO_LEF = os.path.join(CACHE, "nangate45", "NangateOpenCellLibrary.macro.lef")
SV_DIR = os.path.join(ROOT, "generated", "sv")
OUT_DIR = os.path.join(ROOT, "synth", "final")
OUT_DIR_DC = os.path.join(ROOT, "synth", "dc")
SITE = "FreePDK45_38x28_10R_NP_162NW_34O"
FORMAT_WIDTH = {"bf16": 16, "fp16": 16, "tf32": 32, "fp32": 32}

ARRIVAL_RE = re.compile(r"^\s*([0-9.]+)\s+data arrival time\s*$", re.M)
SLACK_RE = re.compile(r"^\s*(-?[0-9.]+)\s+slack \((?:MET|VIOLATED)\)\s*$", re.M)
START_RE = re.compile(r"^\s*Startpoint:\s+(\S+)", re.M)
END_RE = re.compile(r"^\s*Endpoint:\s+(\S+)", re.M)
DESIGN_AREA_RE = re.compile(r"Design area\s+([0-9.]+)\s+um\^2")
BUFFER_RE = re.compile(r"Inserted (\d+) buffers")
RESIZE_RE = re.compile(r"Resized (\d+) instances")
SWAP_RE = re.compile(r"Swapped pins on (\d+) instances")
CLONE_RE = re.compile(r"Cloned (\d+) instances")

# Design Compiler report formats.
DC_AREA_RE = re.compile(r"^\s*Total cell area:\s+([0-9.]+)\s*$", re.M)
DC_SLACK_RE = re.compile(
    r"^\s*slack \((?:MET|VIOLATED)\)\s+(-?[0-9.]+)\s*$", re.M
)
DC_ARRIVAL_RE = re.compile(r"^\s*data arrival time\s+([0-9.]+)\s*$", re.M)


def run(cmd, log_path=None, env=None, cwd=ROOT, stdin=None):
    proc = subprocess.run(
        cmd, cwd=cwd, env=env, capture_output=True, text=True, stdin=stdin
    )
    text = proc.stdout + proc.stderr
    if log_path:
        with open(log_path, "w") as f:
            f.write(text)
    return proc.returncode, text


def generate_sv():
    """Run the Chisel generator with writable Coursier caches."""
    env = os.environ.copy()
    env.setdefault("COURSIER_CACHE", os.path.join(CACHE, "coursier"))
    env.setdefault("COURSIER_ARCHIVE_CACHE", os.path.join(CACHE, "coursier-arc"))
    print("generating SystemVerilog: mill --no-daemon fpu.run")
    rc, text = run(["mill", "--no-daemon", "fpu.run"], env=env)
    if rc != 0:
        sys.exit("mill failed:\n" + text[-4000:])


def yosys_map(sources, top, outdir, load, driving_cell, lib):
    """Map one design (FMul, optionally with its RTL wrapper) to Nangate45."""
    os.makedirs(outdir, exist_ok=True)
    netlist = os.path.join(outdir, "netlist.v")
    constr = os.path.join(outdir, "abc.constr")
    log = os.path.join(outdir, "yosys.log")
    with open(constr, "w") as f:
        f.write(f"set_driving_cell {driving_cell}\nset_load {load}\n")

    script = "; ".join([
        "read_verilog -sv " + " ".join(sources),
        f"hierarchy -top {top}",
        "proc",
        "opt",
        "memory",
        "opt",
        "techmap",
        "opt",
        f"dfflibmap -liberty {lib}",
        f"abc -liberty {lib} -constr {constr}",
        "opt_clean",
        f"stat -liberty {lib}",
        f"write_verilog -noattr -noexpr {netlist}",
    ])
    rc, text = run(["yosys", "-p", script], log)
    if rc != 0:
        raise RuntimeError(f"yosys failed for {top}, see {log}")
    return netlist


def write_rtl_reg_wrapper(path, top, width):
    """Input/output register wrapper written as Verilog regs.

    The wrapper contains no library cells.  Yosys maps its flops with
    dfflibmap for OpenROAD, and Design Compiler maps them for the DC backend.
    """
    reg_top = f"{top}Reg"
    out = [
        f"module {reg_top}(",
        "  input clk,",
        f"  input [{width - 1}:0] io_a,",
        f"  input [{width - 1}:0] io_b,",
        "  input [2:0] io_roundingMode,",
        "  input io_tininessMode,",
        f"  output [{width - 1}:0] io_res,",
        "  output io_flags_invalid,",
        "  output io_flags_divide_by_zero,",
        "  output io_flags_overflow,",
        "  output io_flags_underflow,",
        "  output io_flags_inexact",
        ");",
        f"  reg [{width - 1}:0] a_q, b_q, res_q;",
        "  reg [2:0] rm_q;",
        "  reg tiny_q;",
        "  reg f_invalid_q, f_div0_q, f_ovf_q, f_unf_q, f_inexact_q;",
        f"  wire [{width - 1}:0] res_w;",
        "  wire f_invalid_w, f_div0_w, f_ovf_w, f_unf_w, f_inexact_w;",
        "",
        "  always @(posedge clk) begin",
        "    a_q <= io_a;",
        "    b_q <= io_b;",
        "    rm_q <= io_roundingMode;",
        "    tiny_q <= io_tininessMode;",
        "    res_q <= res_w;",
        "    f_invalid_q <= f_invalid_w;",
        "    f_div0_q <= f_div0_w;",
        "    f_ovf_q <= f_ovf_w;",
        "    f_unf_q <= f_unf_w;",
        "    f_inexact_q <= f_inexact_w;",
        "  end",
        "",
        "  assign io_res = res_q;",
        "  assign io_flags_invalid = f_invalid_q;",
        "  assign io_flags_divide_by_zero = f_div0_q;",
        "  assign io_flags_overflow = f_ovf_q;",
        "  assign io_flags_underflow = f_unf_q;",
        "  assign io_flags_inexact = f_inexact_q;",
        "",
        f"  {top} u_fmul (",
        "    .io_a(a_q),",
        "    .io_b(b_q),",
        "    .io_roundingMode(rm_q),",
        "    .io_tininessMode(tiny_q),",
        "    .io_res(res_w),",
        "    .io_flags_invalid(f_invalid_w),",
        "    .io_flags_divide_by_zero(f_div0_w),",
        "    .io_flags_overflow(f_ovf_w),",
        "    .io_flags_underflow(f_unf_w),",
        "    .io_flags_inexact(f_inexact_w)",
        "  );",
        "endmodule",
        "",
    ]
    with open(path, "w") as f:
        f.write("\n".join(out))
    return reg_top


def empty_result(fmt, version, args, error, tool=None):
    return {
        "tool": tool or args.tool,
        "format": fmt,
        "version": version,
        "registers": True,
        "period_ns": args.period,
        "total_area_um2": None,
        "placed_delay_ns": None,
        "opt_delay_ns": None,
        "opt_slack_ns": None,
        "buffers_inserted": 0,
        "gates_resized": 0,
        "pins_swapped": 0,
        "gates_cloned": 0,
        "startpoint": "",
        "endpoint": "",
        "error": error,
    }


def openroad_one(fmt, version, args):
    outdir = os.path.join(args.out, fmt, version)
    os.makedirs(outdir, exist_ok=True)
    width = FORMAT_WIDTH[fmt]
    top = f"FMul{version.upper()}"
    sources = [os.path.join(args.sv, fmt, f"{top}.sv")]
    wrapper = os.path.join(outdir, "reg_wrapper.sv")
    top = write_rtl_reg_wrapper(wrapper, top, width)
    sources.append(wrapper)
    try:
        netlist = yosys_map(sources, top, outdir, args.load,
                            args.driving_cell, args.lib)
    except Exception as exc:
        return empty_result(fmt, version, args, str(exc), "openroad")

    read_verilog = f"read_verilog {netlist}"

    sdc = os.path.join(outdir, "constraints.sdc")
    with open(sdc, "w") as f:
        f.write("\n".join([
            f"create_clock -name clk -period {args.period} [get_ports clk]",
            f"set_driving_cell -lib_cell {args.driving_cell} [all_inputs]",
            f"set_load {args.load} [all_outputs]",
            "",
        ]))

    tcl = os.path.join(outdir, "openroad.tcl")
    commands = [
        f"read_lef {args.tech_lef}",
        f"read_lef {args.macro_lef}",
        f"read_liberty {args.lib}",
        read_verilog,
        f"link_design {top}",
        f"read_sdc {sdc}",
        f"set_wire_rc -signal -layer {args.wire_layer}",
        "initialize_floorplan "
        f"-utilization {args.utilization} -aspect_ratio 1.0 "
        f"-core_space 2.0 -site {args.site}",
        "global_placement -density 0.3 -skip_io",
        "estimate_parasitics -placement",
        "report_checks -path_delay max -group_path_count 1 "
        "-endpoint_path_count 1 -digits 4 -format full_clock_expanded",
    ]
    if args.repair:
        commands.append("repair_timing -setup -skip_buffer_removal")
        commands.append("estimate_parasitics -placement")
        commands.append(
            "report_checks -path_delay max -group_path_count 1 "
            "-endpoint_path_count 1 -digits 4 -format full_clock_expanded"
        )
    commands += ["report_design_area", "exit", ""]
    with open(tcl, "w") as f:
        f.write("\n".join(commands))

    log = os.path.join(outdir, "openroad.log")
    rc, text = run([args.openroad_bin, "-no_init", "-exit", tcl], log)

    arrivals = [float(x) for x in ARRIVAL_RE.findall(text)]
    slacks = [float(x) for x in SLACK_RE.findall(text)]
    starts = START_RE.findall(text)
    ends = END_RE.findall(text)
    area_m = DESIGN_AREA_RE.search(text)
    total_area = float(area_m.group(1)) if area_m else None
    res = {
        "tool": "openroad",
        "format": fmt,
        "version": version,
        "registers": True,
        "period_ns": args.period,
        "total_area_um2": total_area,
        "placed_delay_ns": arrivals[0] if arrivals else None,
        "opt_delay_ns": arrivals[-1] if arrivals else None,
        "opt_slack_ns": slacks[-1] if slacks else None,
        "buffers_inserted": 0,
        "gates_resized": 0,
        "pins_swapped": 0,
        "gates_cloned": 0,
        "startpoint": starts[-1] if starts else "",
        "endpoint": ends[-1] if ends else "",
        "error": "",
    }
    for key, regex in (
        ("buffers_inserted", BUFFER_RE),
        ("gates_resized", RESIZE_RE),
        ("pins_swapped", SWAP_RE),
        ("gates_cloned", CLONE_RE),
    ):
        m = regex.search(text)
        if m:
            res[key] = int(m.group(1))
    if rc != 0 or res["opt_delay_ns"] is None:
        res["error"] = f"openroad rc={rc}"
    return res


def parse_dc_libs(spec):
    """Parse --dc-lib (comma-separated .db paths); empty means use the setup."""
    return [os.path.abspath(os.path.expanduser(p.strip()))
            for p in spec.split(",") if p.strip()]


def read_text(path):
    try:
        with open(path) as f:
            return f.read()
    except OSError:
        return ""


def dc_tcl(fmt, version, args):
    """Build the per-design Design Compiler script.

    One clock, link/uniquify/ungroup, compile_ultra without retiming, then
    netlist and report export.  The IO wrapper registers bound all paths, so
    no input/output delays are needed.
    """
    outdir = os.path.abspath(os.path.join(args.out, fmt, version))
    os.makedirs(outdir, exist_ok=True)
    top = f"FMul{version.upper()}"
    width = FORMAT_WIDTH[fmt]
    wrapper = os.path.join(outdir, "reg_wrapper.sv")
    top = write_rtl_reg_wrapper(wrapper, top, width)
    sources = [os.path.abspath(wrapper), os.path.abspath(
        os.path.join(args.sv, fmt, f"FMul{version.upper()}.sv"))]
    for src in sources:
        if not os.path.exists(src):
            raise FileNotFoundError(f"missing RTL: {src}")

    lines = [
        f"# Generated by scripts/synth_fmul.py for {fmt}/{version}",
        f"# dc_shell -f {os.path.abspath(os.path.join(outdir, 'syn.tcl'))}",
        "",
    ]
    if args.dc_setup and os.path.exists(args.dc_setup):
        lines.append(f"source {{{args.dc_setup}}}")
        lines.append("")
    if args.dc_lib_paths:
        libs = " ".join(f"{{{p}}}" for p in args.dc_lib_paths)
        lines += [
            f"set_app_var target_library [list {libs}]",
            f"set_app_var link_library [list {libs}]",
            "",
        ]
    for src in sources:
        lines.append(f"read_file -format sverilog {{{src}}}")
    lines += [
        "",
        f"if {{[llength [get_designs -exact {top}]] == 0}} {{",
        f'  puts "ERROR: top design {top} not found"',
        "  exit 2",
        "}",
        f"current_design {top}",
    ]
    if args.dc_cores > 0:
        lines.append(f"set_host_options -max_cores {args.dc_cores}")
    lines.append(f"create_clock -name clk -period {args.period} [get_ports clk]")
    lines += [
        "",
        "link",
        "uniquify",
        "ungroup -flatten -all",
        # The IO wrapper registers bound every path.  Do not retime: the goal
        # is to measure the combinational FMul between those registers.
        "compile_ultra",
        "",
        f"write -format ddc -hierarchy -output {top}.ddc",
        f"write_sdf -version 1.0 {top}.sdf",
        f"write -format verilog -hierarchy -output {top}.syn.v",
        f"write_sdc {top}.sdc",
        "",
        f"check_timing > {top}_check_timing.txt",
        f"check_design > {top}_check_design.txt",
        f"report_design > {top}_report_design.txt",
        f"report_area -hierarchy > {top}_report_area.txt",
        f"report_power -hierarchy > {top}_report_power.txt",
        f"report_cell > {top}_report_cell.txt",
        f"report_timing -delay_type max -max_paths 5 > "
        f"{top}_report_timing_setup.txt",
        f"report_timing -delay_type min -max_paths 5 > "
        f"{top}_report_timing_hold.txt",
        f"report_constraint -all_violators > {top}_report_constraint.txt",
        f"report_qor > {top}_report_qor.txt",
        "",
        'puts "SYNTH_DONE"',
        "quit",
        "",
    ]
    tcl = os.path.join(outdir, "syn.tcl")
    with open(tcl, "w") as f:
        f.write("\n".join(lines))
    return outdir, top, tcl


def dc_one(fmt, version, args):
    try:
        outdir, top, tcl = dc_tcl(fmt, version, args)
    except Exception as exc:
        return empty_result(fmt, version, args, str(exc), "dc")
    log = os.path.join(outdir, "dc.log")
    rc, text = run([args.dc_shell, "-f", tcl], log,
                   cwd=outdir, stdin=subprocess.DEVNULL)

    area_text = read_text(os.path.join(outdir, f"{top}_report_area.txt"))
    timing_text = read_text(
        os.path.join(outdir, f"{top}_report_timing_setup.txt"))
    area_m = DC_AREA_RE.search(area_text)
    slack_m = DC_SLACK_RE.search(timing_text)
    arrival_m = DC_ARRIVAL_RE.search(timing_text)
    starts = START_RE.findall(timing_text)
    ends = END_RE.findall(timing_text)

    res = {
        "tool": "dc",
        "format": fmt,
        "version": version,
        "registers": True,
        "period_ns": args.period,
        "total_area_um2": float(area_m.group(1)) if area_m else None,
        "placed_delay_ns": None,
        "opt_delay_ns": float(arrival_m.group(1)) if arrival_m else None,
        "opt_slack_ns": float(slack_m.group(1)) if slack_m else None,
        "buffers_inserted": 0,
        "gates_resized": 0,
        "pins_swapped": 0,
        "gates_cloned": 0,
        "startpoint": starts[0] if starts else "",
        "endpoint": ends[0] if ends else "",
        "error": "",
    }
    problems = []
    if rc != 0:
        problems.append(f"dc_shell rc={rc}")
    if "SYNTH_DONE" not in text:
        problems.append("dc_shell did not finish")
    for line in text.splitlines():
        if line.startswith("Error:"):
            problems.append(line.strip())
            break
    if area_m is None:
        problems.append("missing area report")
    if slack_m is None or arrival_m is None:
        problems.append("missing timing report")
    if problems:
        res["error"] = "; ".join(problems)
    return res


def plot_results(rows, path, tool="openroad", period=1.0):
    """Area and delay summary for one backend."""
    try:
        os.environ.setdefault("MPLCONFIGDIR", os.path.join(CACHE, "mpl"))
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        import numpy as np
    except Exception as exc:
        print(f"skip plot: {exc}", file=sys.stderr)
        return

    fmts = ["bf16", "fp16", "tf32", "fp32"]
    versions = ["v1", "v2", "v3", "v4", "v5"]
    by_key = {(r["format"], r["version"]): r for r in rows}
    x = np.arange(len(versions))
    fig, axes = plt.subplots(2, 4, figsize=(17, 7.5))
    for col, fmt in enumerate(fmts):
        entries = [by_key[(fmt, v)] for v in versions if (fmt, v) in by_key]
        if len(entries) != len(versions):
            continue
        try:
            area = [float(r["total_area_um2"]) for r in entries]
            opt = [float(r["opt_delay_ns"]) for r in entries]
        except (TypeError, ValueError):
            continue
        placed_vals = [r.get("placed_delay_ns") for r in entries]
        has_placed = all(v not in (None, "", "None") for v in placed_vals)

        ax = axes[0, col]
        ax.bar(versions, area, color="#4C72B0", width=0.72)
        for i, val in enumerate(area):
            ax.text(i, val, f"{val:.0f}", ha="center", va="bottom",
                    fontsize=8)
        ax.set_title(fmt)
        if col == 0:
            ax.set_ylabel("total area (um^2)")
        ax.grid(axis="y", alpha=0.3)
        ax.set_axisbelow(True)

        ax = axes[1, col]
        if has_placed:
            placed = [float(v) for v in placed_vals]
            ax.bar(x - 0.18, placed, 0.36, color="#8C8C8C",
                   label="placed, no repair")
            ax.bar(x + 0.18, opt, 0.36, color="#C44E52",
                   label="repair_timing")
        else:
            ax.bar(x, opt, 0.5, color="#C44E52", label="compile_ultra")
        ax.set_xticks(x, versions)
        ax.axhline(period, color="#333333", linestyle="--", linewidth=1.0)
        ax.text(len(versions) - 0.55, period, f"{period:g} ns target",
                ha="right", va="bottom", fontsize=8)
        if col == 0:
            ax.set_ylabel("path delay (ns)")
            ax.legend(fontsize=8, loc="upper left")
        ax.grid(axis="y", alpha=0.3)
        ax.set_axisbelow(True)
    label = "Design Compiler compile_ultra" if tool == "dc" else "OpenROAD"
    fig.suptitle(f"FMul V1-V5 on Nangate45, {label}, {period:g} ns target")
    fig.tight_layout()
    fig.savefig(path, dpi=160)
    print("wrote", path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tool", choices=("openroad", "dc"), default="openroad",
                    help="synthesis backend (default: openroad)")
    ap.add_argument("--openroad-bin",
                    default=os.environ.get("OPENROAD", "openroad"),
                    help="OpenROAD binary, also reads $OPENROAD")
    ap.add_argument("--dc-shell", default=os.environ.get("DC_SHELL", "dc_shell"),
                    help="dc_shell binary, also reads $DC_SHELL")
    ap.add_argument("--dc-setup",
                    default=os.environ.get("DC_SETUP",
                                           os.path.expanduser("~/library.tcl")),
                    help="Tcl file sourced before synthesis (default: "
                         "~/library.tcl)")
    ap.add_argument("--dc-lib", default=os.environ.get("DC_LIB", ""),
                    help="comma-separated .db files; overrides "
                         "target_library/link_library from --dc-setup")
    ap.add_argument("--dc-cores", type=int,
                    default=int(os.environ.get("DC_CORES", "0")),
                    help="set_host_options -max_cores value (0: auto)")
    ap.add_argument("--lib", default=os.environ.get("NANGATE45", LIB))
    ap.add_argument("--tech-lef", default=TECH_LEF)
    ap.add_argument("--macro-lef", default=MACRO_LEF)
    ap.add_argument("--site", default=SITE)
    ap.add_argument("--sv", default=SV_DIR)
    ap.add_argument("--out", default="",
                    help="output directory (default: synth/final for "
                         "openroad, synth/dc for dc)")
    ap.add_argument("--fmt", default="", help="comma-separated: bf16,fp16,tf32,fp32")
    ap.add_argument("--version", default="", help="comma-separated: v1..v5")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--period", type=float, default=1.0,
                    help="target clock period in ns")
    ap.add_argument("--load", type=float, default=5.0,
                    help="output load in fF")
    ap.add_argument("--driving-cell", default="BUF_X1")
    ap.add_argument("--wire-layer", default="metal3")
    ap.add_argument("--utilization", type=float, default=20.0,
                    help="floorplan utilization in percent")
    ap.add_argument("--no-repair", dest="repair", action="store_false",
                    help="only place, do not run repair_timing")
    ap.add_argument("--no-plot", dest="plot", action="store_false")
    ap.add_argument("--generate", action="store_true",
                    help="run mill fpu.run before synthesis")
    ap.add_argument("--plot-only", action="store_true",
                    help="replot an existing results.csv")
    ap.set_defaults(repair=True, plot=True)
    args = ap.parse_args()

    if not args.out:
        args.out = OUT_DIR_DC if args.tool == "dc" else OUT_DIR
    args.dc_lib_paths = parse_dc_libs(args.dc_lib)
    if args.dc_setup:
        args.dc_setup = os.path.abspath(os.path.expanduser(args.dc_setup))
    if args.tool == "dc" and args.dc_cores <= 0:
        args.dc_cores = max(1, min(16, (os.cpu_count() or 4) //
                                  max(1, args.jobs)))

    if args.plot_only:
        csv_path = os.path.join(args.out, "results.csv")
        rows = list(csv.DictReader(open(csv_path)))
        for r in rows:
            r.setdefault("tool", "openroad")
        rows = [r for r in rows
                if r.get("tool") == args.tool
                and str(r.get("registers")) == "True"]
        if not rows:
            sys.exit(f"no {args.tool} rows in {csv_path}")
        plot_results(rows, os.path.join(args.out, "area_delay.png"),
                     tool=args.tool, period=args.period)
        return 0

    if args.tool == "dc":
        if shutil.which(args.dc_shell) is None:
            sys.exit(f"missing dc_shell binary: {args.dc_shell}")
        if args.dc_setup and not os.path.exists(args.dc_setup):
            if not args.dc_lib_paths:
                sys.exit(f"missing DC setup file: {args.dc_setup}")
            print(f"warning: DC setup file not found: {args.dc_setup}",
                  file=sys.stderr)
        for p in args.dc_lib_paths:
            if not os.path.exists(p):
                sys.exit(f"missing DC library: {p}")
    else:
        if not shutil.which(args.openroad_bin):
            sys.exit(f"missing OpenROAD binary: {args.openroad_bin}")
        for p in (args.lib, args.tech_lef, args.macro_lef):
            if not os.path.exists(p):
                sys.exit(f"missing file: {p}")
    if args.generate:
        generate_sv()

    fmts = args.fmt.split(",") if args.fmt else ["bf16", "fp16", "tf32", "fp32"]
    versions = args.version.split(",") if args.version else [
        "v1", "v2", "v3", "v4", "v5"
    ]
    jobs = [(f, v) for f in fmts for v in versions]
    print(f"{len(jobs)} designs, {args.jobs} jobs, tool={args.tool}, "
          f"period={args.period} ns, registers=True")
    if args.tool == "dc":
        print(f"dc_setup={args.dc_setup or '-'} "
              f"dc_lib={','.join(args.dc_lib_paths) or '(from setup)'} "
              f"cores={args.dc_cores}")

    worker = dc_one if args.tool == "dc" else openroad_one
    rows = []
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [ex.submit(worker, f, v, args) for f, v in jobs]
        for fut in as_completed(futs):
            r = fut.result()
            if r["error"]:
                print(f"{r['format']}/{r['version']}: ERR={r['error']}")
            elif r["tool"] == "dc":
                print(
                    f"{r['format']}/{r['version']}: "
                    f"area={r['total_area_um2']}um2 "
                    f"delay={r['opt_delay_ns']}ns "
                    f"slack={r['opt_slack_ns']}ns"
                )
            else:
                print(
                    f"{r['format']}/{r['version']}: "
                    f"area={r['total_area_um2']}um2 "
                    f"placed={r['placed_delay_ns']}ns "
                    f"opt={r['opt_delay_ns']}ns "
                    f"slack={r['opt_slack_ns']}ns "
                    f"buf={r['buffers_inserted']} "
                    f"rsz={r['gates_resized']}"
                )
            rows.append(r)

    csv_path = os.path.join(args.out, "results.csv")
    os.makedirs(args.out, exist_ok=True)

    def row_key(r):
        return (r.get("tool", "openroad"), r["format"], r["version"],
                str(r["registers"]))

    # Merge earlier partial runs, keeping the two backends separate.
    if os.path.exists(csv_path):
        old = list(csv.DictReader(open(csv_path)))
        for r in old:
            r.setdefault("tool", "openroad")
        fresh = {row_key(r) for r in rows}
        rows += [r for r in old if row_key(r) not in fresh]
    rows.sort(key=row_key)

    fields = [
        "tool", "format", "version", "registers", "period_ns",
        "total_area_um2", "placed_delay_ns", "opt_delay_ns", "opt_slack_ns",
        "buffers_inserted", "gates_resized", "pins_swapped", "gates_cloned",
        "startpoint", "endpoint", "error",
    ]
    with open(csv_path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields, extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)
    print("wrote", csv_path)

    if args.plot:
        good = [r for r in rows
                if not r["error"]
                and r.get("tool", "openroad") == args.tool
                and str(r.get("registers")) == "True"]
        if good:
            plot_results(good, os.path.join(args.out, "area_delay.png"),
                         tool=args.tool, period=args.period)
    return 0 if all(not r["error"] for r in rows) else 1


if __name__ == "__main__":
    sys.exit(main())
