#!/usr/bin/env python3
"""Synthesize FMul V1-V5 on Nangate45 and optimize timing at a target period.

This is the final, self-contained flow.  It replaces the earlier exploratory
scripts (baseline-only synthesis, separate plotting, etc.).

Per design:

  generated/sv/<fmt>/FMulV<n>.sv
      -> Yosys/ABC                     (Nangate45 gate netlist + cell area)
      -> optional input/output DFF_X1 wrapper
      -> OpenROAD floorplan + global placement
      -> estimate_parasitics -placement
      -> report_checks                 (placed, before repair)
      -> repair_timing -setup          (size up / buffer / pin swap / clone)
      -> report_checks, report_design_area

The register wrapper is the default because a pure combinational block has no
timing paths unless a virtual clock and I/O delays are supplied.  With the
wrapper the path is a real DFF -> FMul -> DFF path, which is what a synthesis
tool expects.  Use --no-registers for the older virtual-clock experiment.

Area is the total standard-cell area, including the input/output DFF_X1
registers.  Timing is the worst register-to-register path.  This is pre-route:
parasitics come from placement, not detailed route, so it is not signoff.

Examples:

  python3 scripts/synth_fmul.py --generate --jobs 4
  python3 scripts/synth_fmul.py --fmt bf16 --version v5 --jobs 1
  python3 scripts/synth_fmul.py --no-registers --no-repair --jobs 4

OpenROAD is not always in PATH.  Pass the binary explicitly if needed:

  python3 scripts/synth_fmul.py --openroad /path/to/openroad/bin/openroad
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
SITE = "FreePDK45_38x28_10R_NP_162NW_34O"

ARRIVAL_RE = re.compile(r"^\s*([0-9.]+)\s+data arrival time\s*$", re.M)
SLACK_RE = re.compile(r"^\s*(-?[0-9.]+)\s+slack \((?:MET|VIOLATED)\)\s*$", re.M)
START_RE = re.compile(r"^Startpoint:\s+(\S+)", re.M)
END_RE = re.compile(r"^Endpoint:\s+(\S+)", re.M)
DESIGN_AREA_RE = re.compile(r"Design area\s+([0-9.]+)\s+um\^2")
BUFFER_RE = re.compile(r"Inserted (\d+) buffers")
RESIZE_RE = re.compile(r"Resized (\d+) instances")
SWAP_RE = re.compile(r"Swapped pins on (\d+) instances")
CLONE_RE = re.compile(r"Cloned (\d+) instances")


def run(cmd, log_path=None, env=None):
    proc = subprocess.run(
        cmd, cwd=ROOT, env=env, capture_output=True, text=True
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


def yosys_map(fmt, version, sv, outdir, load, driving_cell):
    """Map one FMul to Nangate45 and return its cell netlist and area."""
    os.makedirs(outdir, exist_ok=True)
    netlist = os.path.join(outdir, "netlist.v")
    constr = os.path.join(outdir, "abc.constr")
    log = os.path.join(outdir, "yosys.log")
    top = f"FMul{version.upper()}"
    with open(constr, "w") as f:
        f.write(f"set_driving_cell {driving_cell}\nset_load {load}\n")

    script = "; ".join([
        f"read_verilog -sv {sv}",
        f"hierarchy -top {top}",
        "proc",
        "opt",
        "memory",
        "opt",
        "techmap",
        "opt",
        f"abc -liberty {LIB} -constr {constr}",
        "opt_clean",
        f"stat -liberty {LIB}",
        f"write_verilog -noattr -noexpr {netlist}",
    ])
    rc, text = run(["yosys", "-p", script], log)
    if rc != 0:
        raise RuntimeError(f"yosys failed for {fmt}/{version}, see {log}")
    return netlist


def write_reg_wrapper(path, top, width):
    """Gate-level input/output DFF_X1 wrapper for one FMul version."""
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
        f"  wire [{width - 1}:0] a_q, b_q, res_w;",
        "  wire [2:0] rm_q;",
        "  wire tiny_q;",
        "  wire f_invalid_w, f_div0_w, f_ovf_w, f_unf_w, f_inexact_w;",
    ]
    for i in range(width):
        out.append(f"  DFF_X1 u_a_q_{i} (.D(io_a[{i}]), .CK(clk), .Q(a_q[{i}]));")
    for i in range(width):
        out.append(f"  DFF_X1 u_b_q_{i} (.D(io_b[{i}]), .CK(clk), .Q(b_q[{i}]));")
    for i in range(3):
        out.append(f"  DFF_X1 u_rm_q_{i} (.D(io_roundingMode[{i}]), .CK(clk), "
                   f".Q(rm_q[{i}]));")
    out.append("  DFF_X1 u_tiny_q (.D(io_tininessMode), .CK(clk), .Q(tiny_q));")
    out += [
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
    ]
    for i in range(width):
        out.append(f"  DFF_X1 u_res_q_{i} (.D(res_w[{i}]), .CK(clk), "
                   f".Q(io_res[{i}]));")
    for name, wire in (
        ("invalid", "f_invalid_w"),
        ("divide_by_zero", "f_div0_w"),
        ("overflow", "f_ovf_w"),
        ("underflow", "f_unf_w"),
        ("inexact", "f_inexact_w"),
    ):
        out.append(f"  DFF_X1 u_flag_{name}_q (.D({wire}), .CK(clk), "
                   f".Q(io_flags_{name}));")
    out += ["endmodule", ""]
    with open(path, "w") as f:
        f.write("\n".join(out))
    return reg_top


def openroad_one(fmt, version, args):
    outdir = os.path.join(args.out, fmt, version)
    os.makedirs(outdir, exist_ok=True)
    width = {"bf16": 16, "fp16": 16, "tf32": 32, "fp32": 32}[fmt]
    top = f"FMul{version.upper()}"
    try:
        netlist = yosys_map(fmt, version,
                            os.path.join(args.sv, fmt, f"{top}.sv"),
                            outdir, args.load, args.driving_cell)
    except Exception as exc:
        return {"format": fmt, "version": version, "error": str(exc)}

    read_verilog = f"read_verilog {netlist}"
    if args.registers:
        wrapper = os.path.join(outdir, "reg_wrapper.v")
        top = write_reg_wrapper(wrapper, top, width)
        read_verilog = f"read_verilog {wrapper}\nread_verilog {netlist}"

    sdc = os.path.join(outdir, "constraints.sdc")
    with open(sdc, "w") as f:
        clock = (f"create_clock -name clk -period {args.period} [get_ports clk]"
                 if args.registers else
                 f"create_clock -name clk -period {args.period}")
        f.write("\n".join([
            clock,
            "set_input_delay 0.0 -clock clk [all_inputs]",
            "set_output_delay 0.0 -clock clk [all_outputs]",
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
    rc, text = run([args.openroad, "-no_init", "-exit", tcl], log)

    arrivals = [float(x) for x in ARRIVAL_RE.findall(text)]
    slacks = [float(x) for x in SLACK_RE.findall(text)]
    starts = START_RE.findall(text)
    ends = END_RE.findall(text)
    area_m = DESIGN_AREA_RE.search(text)
    total_area = float(area_m.group(1)) if area_m else None
    res = {
        "format": fmt,
        "version": version,
        "registers": args.registers,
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


def plot_results(rows, path):
    """Area and delay summary for the final (register-bounded) run."""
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
        area = [float(by_key[(fmt, v)]["total_area_um2"]) for v in versions
                if (fmt, v) in by_key]
        placed = [float(by_key[(fmt, v)]["placed_delay_ns"]) for v in versions
                  if (fmt, v) in by_key]
        opt = [float(by_key[(fmt, v)]["opt_delay_ns"]) for v in versions
               if (fmt, v) in by_key]
        if len(area) != len(versions):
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
        ax.bar(x - 0.18, placed, 0.36, color="#8C8C8C",
               label="placed, no repair")
        ax.bar(x + 0.18, opt, 0.36, color="#C44E52",
               label="repair_timing")
        ax.set_xticks(x, versions)
        ax.axhline(1.0, color="#333333", linestyle="--", linewidth=1.0)
        ax.text(len(versions) - 0.55, 1.0, "1 GHz", ha="right", va="bottom",
                fontsize=8)
        if col == 0:
            ax.set_ylabel("reg-to-reg delay (ns)")
            ax.legend(fontsize=8, loc="upper left")
        ax.grid(axis="y", alpha=0.3)
        ax.set_axisbelow(True)
    fig.suptitle("FMul V1-V5 on Nangate45, register-bounded, 1 ns target")
    fig.tight_layout()
    fig.savefig(path, dpi=160)
    print("wrote", path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--openroad", default=os.environ.get("OPENROAD", "openroad"))
    ap.add_argument("--lib", default=os.environ.get("NANGATE45", LIB))
    ap.add_argument("--tech-lef", default=TECH_LEF)
    ap.add_argument("--macro-lef", default=MACRO_LEF)
    ap.add_argument("--site", default=SITE)
    ap.add_argument("--sv", default=SV_DIR)
    ap.add_argument("--out", default=OUT_DIR)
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
    ap.add_argument("--no-registers", dest="registers", action="store_false",
                    help="use a virtual clock instead of DFF boundaries")
    ap.add_argument("--no-repair", dest="repair", action="store_false",
                    help="only place, do not run repair_timing")
    ap.add_argument("--no-plot", dest="plot", action="store_false")
    ap.add_argument("--generate", action="store_true",
                    help="run mill fpu.run before synthesis")
    ap.add_argument("--plot-only", action="store_true",
                    help="replot an existing results.csv")
    ap.set_defaults(registers=True, repair=True, plot=True)
    args = ap.parse_args()

    if args.plot_only:
        csv_path = os.path.join(args.out, "results.csv")
        rows = list(csv.DictReader(open(csv_path)))
        plot_results(rows, os.path.join(args.out, "area_delay.png"))
        return 0

    if not shutil.which(args.openroad):
        sys.exit(f"missing OpenROAD binary: {args.openroad}")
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
    print(f"{len(jobs)} designs, {args.jobs} jobs, period={args.period} ns, "
          f"registers={args.registers}, repair={args.repair}")

    rows = []
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [ex.submit(openroad_one, f, v, args) for f, v in jobs]
        for fut in as_completed(futs):
            r = fut.result()
            if r["error"]:
                print(f"{r['format']}/{r['version']}: ERR={r['error']}")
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
    # Merge earlier partial runs by (format, version, register mode).
    if os.path.exists(csv_path):
        old = list(csv.DictReader(open(csv_path)))
        fresh = {(r["format"], r["version"], str(r["registers"]))
                 for r in rows}
        rows += [r for r in old
                 if (r["format"], r["version"], str(r["registers"])) not in fresh]
    rows.sort(key=lambda r: (r["format"], r["version"]))

    fields = [
        "format", "version", "registers", "period_ns",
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
                if not r["error"] and str(r["registers"]) in ("True", "true")]
        if good:
            plot_results(good, os.path.join(args.out, "area_delay.png"))
    return 0 if all(not r["error"] for r in rows) else 1


if __name__ == "__main__":
    sys.exit(main())
