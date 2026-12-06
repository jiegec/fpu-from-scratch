#!/usr/bin/env python3
"""Synthesize FMul V1-V5 on Nangate45 or ASAP7 at a target period.

Two backends are available.  The default is the original Yosys + OpenROAD
flow; ``--tool dc`` runs Synopsys Design Compiler instead.

Per design with ``--tool openroad`` (default):

  generated/sv/<fmt>/FMulV<n>.sv
      -> RTL register wrapper (Verilog reg / always @(posedge clk))
      -> Yosys/ABC + dfflibmap        (target-library gate netlist)
      -> OpenROAD floorplan + global placement
      -> estimate_parasitics -placement
      -> repair_timing -setup          (size up / buffer / pin swap / clone)
      -> estimate_parasitics -placement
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

  python3 scripts/syn/synth_fmul.py --generate --jobs 4
  python3 scripts/syn/synth_fmul.py --fmt bf16 --version v5 --jobs 1
  python3 scripts/syn/synth_fmul.py --tool dc --fmt bf16 --version v1 --jobs 1
  python3 scripts/syn/synth_fmul.py --tech asap7 --fmt bf16 --version v1 --jobs 1

Populate the selected technology cache once (Liberty, LEF, and DC .db):

  python3 scripts/syn/download.py --tech nangate45
  python3 scripts/syn/download.py --tech asap7

``--period`` is always in ns.  ASAP7 libraries use 1 ps time units, so the
value is converted internally for SDC/DC and converted back for the reports.

OpenROAD and dc_shell are not always in PATH.  Pass the binaries explicitly
if needed:

  OPENROAD=/path/to/openroad/bin/openroad python3 scripts/syn/synth_fmul.py
  python3 scripts/syn/synth_fmul.py --tool dc --dc-shell /path/to/dc_shell

For DC, ``--dc-setup`` (default ``~/library.tcl``) is sourced first.  Then
target_library/link_library are set from ``.cache/<tech>/*.db`` if those files
exist, or from ``--dc-lib`` (comma-separated .db files) if given.
"""

import argparse
import csv
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__))))
CACHE = os.path.join(ROOT, ".cache")
SV_DIR = os.path.join(ROOT, "generated", "sv")
OUT_DIR_OPENROAD = os.path.join(ROOT, "synth", "openroad")
OUT_DIR_DC = os.path.join(ROOT, "synth", "dc")
FORMAT_WIDTH = {"bf16": 16, "fp16": 16, "tf32": 32, "fp32": 32}

# Per-technology files and constraints.  All paths are relative to
# .cache/<tech>/ and use the official library file names.
TECHS = {
    "nangate45": {
        "name": "Nangate45",
        "libs": ["NangateOpenCellLibrary_typical.lib"],
        "dff_lib": "NangateOpenCellLibrary_typical.lib",
        "tech_lefs": ["NangateOpenCellLibrary.tech.lef"],
        "macro_lefs": ["NangateOpenCellLibrary.macro.mod.lef"],
        "site": "FreePDK45_38x28_10R_NP_162NW_34O",
        "driving_cell": "BUF_X1",
        "wire_layer": "metal3",
        "rc_tcl": "",
        # SDC/DC time values are in library time units (1 ns here).
        "time_scale": 1.0,
    },
    "asap7": {
        "name": "ASAP7 TT",
        "libs": [
            "asap7sc7p5t_AO_RVT_TT_nldm_211120.lib",
            "asap7sc7p5t_INVBUF_RVT_TT_nldm_220122.lib",
            "asap7sc7p5t_OA_RVT_TT_nldm_211120.lib",
            "asap7sc7p5t_SEQ_RVT_TT_nldm_220123.lib",
            "asap7sc7p5t_SIMPLE_RVT_TT_nldm_211120.lib",
        ],
        "dff_lib": "asap7sc7p5t_SEQ_RVT_TT_nldm_220123.lib",
        "tech_lefs": ["asap7_tech_1x_201209.lef"],
        "macro_lefs": ["asap7sc7p5t_28_R_1x_220121a.lef"],
        "site": "asap7sc7p5t",
        "driving_cell": "BUFx2_ASAP7_75t_R",
        # ASAP7 LEF has no RC values; use the platform setRC.tcl instead.
        "wire_layer": "M3",
        "rc_tcl": "setRC.tcl",
        # ASAP7 Liberty/DB time unit is 1 ps.
        "time_scale": 1000.0,
    },
}


def tech_dir(tech):
    return os.path.join(CACHE, tech)


def tech_paths(tech, key):
    return [os.path.join(tech_dir(tech), name) for name in TECHS[tech][key]]


def parse_paths(spec):
    return [os.path.abspath(os.path.expanduser(p.strip()))
            for p in spec.split(",") if p.strip()]


def default_dc_libs(tech):
    """Use pre-generated .db files from .cache/<tech>/ when available."""
    root = tech_dir(tech)
    if not os.path.isdir(root):
        return []
    return sorted(os.path.abspath(os.path.join(root, name))
                  for name in os.listdir(root) if name.endswith(".db"))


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


def yosys_map(sources, top, outdir, load, driving_cell, libs, dff_lib):
    """Map one design (FMul + RTL wrapper) to the target technology."""
    os.makedirs(outdir, exist_ok=True)
    netlist = os.path.join(outdir, "netlist.v")
    constr = os.path.join(outdir, "abc.constr")
    log = os.path.join(outdir, "yosys.log")
    with open(constr, "w") as f:
        f.write(f"set_driving_cell {driving_cell}\nset_load {load}\n")

    lib_args = " ".join(f"-liberty {lib}" for lib in libs)
    script = "; ".join([
        "read_verilog -sv " + " ".join(sources),
        f"hierarchy -top {top}",
        "proc",
        "opt",
        "memory",
        "opt",
        "techmap",
        "opt",
        f"dfflibmap -liberty {dff_lib}",
        f"abc {lib_args} -constr {constr}",
        "opt_clean",
        f"stat {lib_args}",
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
        "tech": args.tech,
        "format": fmt,
        "version": version,
        "registers": True,
        "period_ns": args.period,
        "total_area_um2": None,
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
    outdir = os.path.abspath(os.path.join(args.out, fmt, version))
    os.makedirs(outdir, exist_ok=True)
    width = FORMAT_WIDTH[fmt]
    top = f"FMul{version.upper()}"
    sources = [os.path.join(args.sv, fmt, f"{top}.sv")]
    wrapper = os.path.join(outdir, "reg_wrapper.sv")
    top = write_rtl_reg_wrapper(wrapper, top, width)
    sources.append(wrapper)
    try:
        netlist = yosys_map(sources, top, outdir, args.load,
                            args.driving_cell, args.libs, args.dff_lib)
    except Exception as exc:
        return empty_result(fmt, version, args, str(exc), "openroad")

    read_verilog = f"read_verilog {netlist}"

    sdc = os.path.join(outdir, "constraints.sdc")
    with open(sdc, "w") as f:
        f.write("\n".join([
            f"create_clock -name clk -period "
            f"{args.period * args.time_scale} [get_ports clk]",
            f"set_driving_cell -lib_cell {args.driving_cell} [all_inputs]",
            f"set_load {args.load} [all_outputs]",
            "",
        ]))

    tcl = os.path.join(outdir, "openroad.tcl")
    commands = [f"read_lef {path}" for path in args.tech_lefs]
    commands += [f"read_lef {path}" for path in args.macro_lefs]
    commands += [f"read_liberty {path}" for path in args.libs]
    commands += [
        read_verilog,
        f"link_design {top}",
        f"read_sdc {sdc}",
    ]
    if args.rc_tcl:
        commands.append(f"source {{{args.rc_tcl}}}")
    else:
        commands.append(f"set_wire_rc -signal -layer {args.wire_layer}")
    commands += [
        "initialize_floorplan "
        f"-utilization {args.utilization} -aspect_ratio 1.0 "
        f"-core_space 2.0 -site {args.site}",
        "global_placement -density 0.3 -skip_io",
        "estimate_parasitics -placement",
        "repair_timing -setup -skip_buffer_removal",
        "estimate_parasitics -placement",
        "report_checks -path_delay max -group_path_count 1 "
        "-endpoint_path_count 1 -digits 4 -format full_clock_expanded",
        "report_design_area",
        "exit",
        "",
    ]
    with open(tcl, "w") as f:
        f.write("\n".join(commands))

    log = os.path.join(outdir, "openroad.log")
    rc, text = run([args.openroad_bin, "-no_init", "-exit", tcl], log)

    arrivals = [float(x) / args.time_scale
                for x in ARRIVAL_RE.findall(text)]
    slacks = [float(x) / args.time_scale for x in SLACK_RE.findall(text)]
    starts = START_RE.findall(text)
    ends = END_RE.findall(text)
    area_m = DESIGN_AREA_RE.search(text)
    total_area = float(area_m.group(1)) if area_m else None
    res = {
        "tool": "openroad",
        "tech": args.tech,
        "format": fmt,
        "version": version,
        "registers": True,
        "period_ns": args.period,
        "total_area_um2": total_area,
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
        f"# Generated by scripts/syn/synth_fmul.py for {fmt}/{version}",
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
    lines.append(f"create_clock -name clk -period "
                 f"{args.period * args.time_scale} [get_ports clk]")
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
        "tech": args.tech,
        "format": fmt,
        "version": version,
        "registers": True,
        "period_ns": args.period,
        "total_area_um2": float(area_m.group(1)) if area_m else None,
        "opt_delay_ns": (float(arrival_m.group(1)) / args.time_scale
                         if arrival_m else None),
        "opt_slack_ns": (float(slack_m.group(1)) / args.time_scale
                         if slack_m else None),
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


def plot_results(rows, path, tool="openroad", period=1.0,
                 tech_name="Nangate45"):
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
        label = "repair_timing" if tool == "openroad" else "compile_ultra"
        ax.bar(x, opt, 0.5, color="#C44E52", label=label)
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
    fig.suptitle(f"FMul V1-V5 on {tech_name}, {label}, "
                 f"{period:g} ns target")
    fig.tight_layout()
    fig.savefig(path, dpi=160)
    print("wrote", path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tool", choices=("openroad", "dc"), default="openroad",
                    help="synthesis backend (default: openroad)")
    ap.add_argument("--tech", choices=sorted(TECHS), default="nangate45",
                    help="target technology (default: nangate45)")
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
                         "target_library/link_library and the .cache/<tech> "
                         "default")
    ap.add_argument("--dc-cores", type=int,
                    default=int(os.environ.get("DC_CORES", "0")),
                    help="set_host_options -max_cores value (0: auto)")
    ap.add_argument("--lib", default="",
                    help="comma-separated .lib files (default: .cache/<tech>)")
    ap.add_argument("--dff-lib", default="",
                    help="sequential .lib used by dfflibmap "
                         "(default: per technology)")
    ap.add_argument("--tech-lef", default="",
                    help="comma-separated technology LEF files")
    ap.add_argument("--macro-lef", default="",
                    help="comma-separated macro LEF files")
    ap.add_argument("--rc-tcl", default="",
                    help="Tcl file with set_wire_rc/set_layer_rc "
                         "(default: .cache/<tech>/setRC.tcl if present)")
    ap.add_argument("--site", default="",
                    help="floorplan site (default: per technology)")
    ap.add_argument("--driving-cell", default="",
                    help="ABC/SDC driving cell (default: per technology)")
    ap.add_argument("--wire-layer", default="",
                    help="wire RC layer when --rc-tcl is not used")
    ap.add_argument("--sv", default=SV_DIR)
    ap.add_argument("--out", default="",
                    help="output directory (default: synth/openroad/<tech> "
                         "or synth/dc/<tech>)")
    ap.add_argument("--fmt", default="", help="comma-separated: bf16,fp16,tf32,fp32")
    ap.add_argument("--version", default="", help="comma-separated: v1..v5")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--period", type=float, default=1.0,
                    help="target clock period in ns")
    ap.add_argument("--load", type=float, default=5.0,
                    help="output load in fF")
    ap.add_argument("--utilization", type=float, default=20.0,
                    help="floorplan utilization in percent")
    ap.add_argument("--no-plot", dest="plot", action="store_false")
    ap.add_argument("--generate", action="store_true",
                    help="run mill fpu.run before synthesis")
    ap.add_argument("--plot-only", action="store_true",
                    help="replot an existing results.csv")
    ap.set_defaults(plot=True)
    args = ap.parse_args()

    cfg = TECHS[args.tech]
    root = tech_dir(args.tech)
    args.tech_name = cfg["name"]
    args.time_scale = cfg["time_scale"]
    args.libs = parse_paths(args.lib) or tech_paths(args.tech, "libs")
    if args.dff_lib:
        dff_libs = parse_paths(args.dff_lib)
        if len(dff_libs) != 1:
            sys.exit("--dff-lib expects exactly one .lib file")
        args.dff_lib = dff_libs[0]
    else:
        args.dff_lib = os.path.join(root, cfg["dff_lib"])
    args.tech_lefs = (parse_paths(args.tech_lef)
                      or tech_paths(args.tech, "tech_lefs"))
    args.macro_lefs = (parse_paths(args.macro_lef)
                       or tech_paths(args.tech, "macro_lefs"))
    args.site = args.site or cfg["site"]
    args.driving_cell = args.driving_cell or cfg["driving_cell"]
    args.wire_layer = args.wire_layer or cfg["wire_layer"]
    if not args.rc_tcl and cfg["rc_tcl"]:
        candidate = os.path.join(root, cfg["rc_tcl"])
        if os.path.exists(candidate):
            args.rc_tcl = candidate
    if args.rc_tcl:
        args.rc_tcl = os.path.abspath(os.path.expanduser(args.rc_tcl))

    base = OUT_DIR_DC if args.tool == "dc" else OUT_DIR_OPENROAD
    if not args.out:
        args.out = os.path.join(base, args.tech)
    args.dc_lib_paths = (parse_dc_libs(args.dc_lib)
                         or default_dc_libs(args.tech))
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
            r.setdefault("tech", "nangate45")
        rows = [r for r in rows
                if r.get("tool") == args.tool
                and r.get("tech") == args.tech
                and str(r.get("registers")) == "True"]
        if not rows:
            sys.exit(f"no {args.tool}/{args.tech} rows in {csv_path}")
        plot_results(rows, os.path.join(args.out, "area_delay.png"),
                     tool=args.tool, period=args.period,
                     tech_name=args.tech_name)
        return 0

    if args.tool == "dc":
        if shutil.which(args.dc_shell) is None:
            sys.exit(f"missing dc_shell binary: {args.dc_shell}")
        if args.dc_setup and not os.path.exists(args.dc_setup):
            if not args.dc_lib_paths:
                sys.exit(f"missing DC setup file: {args.dc_setup}")
            print(f"warning: DC setup file not found: {args.dc_setup}",
                  file=sys.stderr)
        if not args.dc_lib_paths and not (
                args.dc_setup and os.path.exists(args.dc_setup)):
            sys.exit("no DC target library: generate .db files with "
                     "scripts/syn/download.py or pass --dc-lib")
        for p in args.dc_lib_paths:
            if not os.path.exists(p):
                sys.exit(f"missing DC library: {p}\n"
                         "run scripts/syn/download.py --tech "
                         f"{args.tech} --db /path/to/library.db")
    else:
        if not shutil.which(args.openroad_bin):
            sys.exit(f"missing OpenROAD binary: {args.openroad_bin}")
        required = args.libs + args.tech_lefs + args.macro_lefs + [args.dff_lib]
        if args.rc_tcl:
            required.append(args.rc_tcl)
        for p in required:
            if not os.path.exists(p):
                sys.exit(f"missing file: {p}\n"
                         "run scripts/syn/download.py --tech "
                         f"{args.tech}")
    if args.generate:
        generate_sv()

    fmts = args.fmt.split(",") if args.fmt else ["bf16", "fp16", "tf32", "fp32"]
    versions = args.version.split(",") if args.version else [
        "v1", "v2", "v3", "v4", "v5"
    ]
    jobs = [(f, v) for f in fmts for v in versions]
    print(f"{len(jobs)} designs, {args.jobs} jobs, tool={args.tool}, "
          f"tech={args.tech}, period={args.period} ns, registers=True")
    print(f"site={args.site} drive={args.driving_cell} "
          f"libs={len(args.libs)} rc="
          f"{os.path.basename(args.rc_tcl) if args.rc_tcl else args.wire_layer}")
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
                    f"delay={r['opt_delay_ns']}ns "
                    f"slack={r['opt_slack_ns']}ns "
                    f"buf={r['buffers_inserted']} "
                    f"rsz={r['gates_resized']}"
                )
            rows.append(r)

    csv_path = os.path.join(args.out, "results.csv")
    os.makedirs(args.out, exist_ok=True)

    def row_key(r):
        return (r.get("tool", "openroad"), r.get("tech", "nangate45"),
                r["format"], r["version"], str(r["registers"]))

    # Merge earlier partial runs, keeping backends and technologies separate.
    if os.path.exists(csv_path):
        old = list(csv.DictReader(open(csv_path)))
        for r in old:
            r.setdefault("tool", "openroad")
            r.setdefault("tech", "nangate45")
        fresh = {row_key(r) for r in rows}
        rows += [r for r in old if row_key(r) not in fresh]
    rows.sort(key=row_key)

    fields = [
        "tool", "tech", "format", "version", "registers", "period_ns",
        "total_area_um2", "opt_delay_ns", "opt_slack_ns",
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
                and r.get("tech", "nangate45") == args.tech
                and str(r.get("registers")) == "True"]
        if good:
            plot_results(good, os.path.join(args.out, "area_delay.png"),
                         tool=args.tool, period=args.period,
                         tech_name=args.tech_name)
    return 0 if all(not r["error"] for r in rows) else 1


if __name__ == "__main__":
    sys.exit(main())
