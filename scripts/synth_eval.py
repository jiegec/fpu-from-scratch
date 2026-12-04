#!/usr/bin/env python3
"""Synthesize every FMul version to Nangate45 and measure area and delay.

The flow is deliberately simple and reproducible:

  generated/sv/<fmt>/FMulV<n>.sv
      -> Yosys: proc/opt/techmap/abc -liberty -constr
      -> Nangate45 gate netlist + cell area
      -> OpenSTA: pre-layout critical path

ABC is given a driving cell and an output load.  With -constr it also runs
buffer/upsize/dnsize, so the netlist is not the all-X1 mapping that an
area-only abc run produces.

The Nangate45 liberty is not vendored. Download
``NangateOpenCellLibrary_typical.lib`` from OpenROAD-flow-scripts into
``.cache/nangate45/`` or point ``NANGATE45`` at it.

OpenSTA is the ``sta`` binary shipped with OpenROAD. Some distributions also
have an unrelated ``sta`` statistics program, so pass the real binary through
``--sta`` (or the ``STA`` environment variable).

Example:

  python3 scripts/synth_eval.py --jobs 4
  python3 scripts/synth_eval.py --fmt bf16 --version v5 --force

The reported delay is the data arrival time of the worst input-to-output path.
Inputs are driven by BUF_X1 and outputs drive 5 fF, matching the ABC
constraints.  There is no clock, no parasitic net delay, and no wire-load
estimate: it is a cell-delay-only, pre-layout number meant for comparing
versions, not for signoff.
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
DEFAULT_LIB = os.path.join(
    ROOT, ".cache", "nangate45", "NangateOpenCellLibrary_typical.lib"
)
DEFAULT_SV = os.path.join(ROOT, "generated", "sv")
DEFAULT_OUT = os.path.join(ROOT, "synth")

AREA_RE = re.compile(r"Chip area for module '\\?\w+':\s*([0-9.]+)")
CELLS_RE = re.compile(r"^\s*(\d+)\s+[0-9.E+]+\s+cells\s*$", re.M)
ARRIVAL_RE = re.compile(r"^\s*([0-9.]+)\s+data arrival time\s*$", re.M)
START_RE = re.compile(r"^Startpoint:\s+(\S+)", re.M)
END_RE = re.compile(r"^Endpoint:\s+(\S+)", re.M)
# A path row looks like "   0.0860    0.0860 ^ _434_/ZN (AND4_X1)".
PATH_CELL_RE = re.compile(
    r"^\s+[0-9.]+\s+[0-9.]+\s+[\^v]\s+\S+\s+\((\w+)\)\s*$", re.M
)


def run(cmd, log_path, cwd=ROOT):
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    with open(log_path, "w") as f:
        f.write(proc.stdout)
        f.write(proc.stderr)
    return proc.returncode, proc.stdout + proc.stderr


def yosys_one(fmt, version, sv, lib, outdir, load, driving_cell):
    os.makedirs(outdir, exist_ok=True)
    netlist = os.path.join(outdir, "netlist.v")
    log = os.path.join(outdir, "yosys.log")
    constr = os.path.join(outdir, "abc.constr")
    with open(constr, "w") as f:
        f.write(f"set_driving_cell {driving_cell}\nset_load {load}\n")
    top = f"FMul{version.upper()}"
    script = "; ".join(
        [
            f"read_verilog -sv {sv}",
            f"hierarchy -top {top}",
            "proc",
            "opt",
            "memory",
            "opt",
            "techmap",
            "opt",
            f"abc -liberty {lib} -constr {constr}",
            "opt_clean",
            f"stat -liberty {lib}",
            f"write_verilog -noattr -noexpr {netlist}",
        ]
    )
    rc, text = run(["yosys", "-p", script], log)
    area_m = AREA_RE.search(text)
    cells_m = CELLS_RE.search(text)
    return {
        "area_um2": float(area_m.group(1)) if area_m else None,
        "cells": int(cells_m.group(1)) if cells_m else None,
        "yosys_rc": rc,
    }


def sta_one(top, netlist, lib, outdir, load, driving_cell):
    log = os.path.join(outdir, "timing.rpt")
    tcl = os.path.join(outdir, "sta.tcl")
    with open(tcl, "w") as f:
        f.write(
            "\n".join(
                [
                    f"read_liberty -max {lib}",
                    f"read_verilog {netlist}",
                    f"link_design {top}",
                    "create_clock -name clk -period 10.0",
                    "set_input_delay 0.0 -clock clk [all_inputs]",
                    "set_output_delay 0.0 -clock clk [all_outputs]",
                    f"set_driving_cell -lib_cell {driving_cell} [all_inputs]",
                    f"set_load {load} [all_outputs]",
                    "report_checks -path_delay max -group_path_count 1 "
                    "-endpoint_path_count 1 -digits 4 "
                    "-format full_clock_expanded",
                    "exit",
                    "",
                ]
            )
        )
    rc, text = run([STA, "-no_init", "-exit", tcl], log)
    arrival_m = ARRIVAL_RE.search(text)
    start_m = START_RE.search(text)
    end_m = END_RE.search(text)
    # The first and last rows of the path are the input and output ports.
    path_cells = [
        c for c in PATH_CELL_RE.findall(text) if c not in ("in", "out")
    ] if arrival_m else []
    return {
        "delay_ns": float(arrival_m.group(1)) if arrival_m else None,
        "path_cells": len(path_cells) if arrival_m else None,
        "startpoint": start_m.group(1) if start_m else "",
        "endpoint": end_m.group(1) if end_m else "",
        "sta_rc": rc,
    }


def one_job(fmt, version, sv, lib, outdir, force, load, driving_cell):
    name = f"{fmt}/{version}"
    res = {
        "format": fmt,
        "version": version,
        "area_um2": None,
        "cells": None,
        "delay_ns": None,
        "path_cells": None,
        "startpoint": "",
        "endpoint": "",
        "error": "",
    }
    summary = os.path.join(outdir, "summary.csv")
    constr = os.path.join(outdir, "abc.constr")
    expected_constr = f"set_driving_cell {driving_cell}\nset_load {load}\n"
    cache_ok = (
        os.path.exists(summary)
        and not force
        and os.path.getmtime(summary) >= os.path.getmtime(sv)
        and os.path.exists(constr)
        and open(constr).read() == expected_constr
    )
    if cache_ok:
        with open(summary) as f:
            row = next(csv.DictReader(f), None)
        if row:
            for k in ("area_um2", "cells", "delay_ns", "path_cells",
                      "startpoint", "endpoint"):
                res[k] = row[k]
            return name, res

    os.makedirs(outdir, exist_ok=True)
    y = yosys_one(fmt, version, sv, lib, outdir, load, driving_cell)
    res.update(area_um2=y["area_um2"], cells=y["cells"])
    if y["yosys_rc"] != 0 or y["area_um2"] is None:
        res["error"] = f"yosys rc={y['yosys_rc']}"
        return name, res

    netlist = os.path.join(outdir, "netlist.v")
    s = sta_one(f"FMul{version.upper()}", netlist, lib, outdir, load, driving_cell)
    res.update(
        delay_ns=s["delay_ns"],
        path_cells=s["path_cells"],
        startpoint=s["startpoint"],
        endpoint=s["endpoint"],
    )
    if s["sta_rc"] != 0 or s["delay_ns"] is None:
        res["error"] = f"sta rc={s['sta_rc']}"

    with open(summary, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(res.keys()))
        w.writeheader()
        w.writerow(res)
    return name, res


def main():
    global STA
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", default=os.environ.get("NANGATE45", DEFAULT_LIB))
    ap.add_argument("--sv", default=DEFAULT_SV)
    ap.add_argument("--out", default=DEFAULT_OUT)
    ap.add_argument("--sta", default=os.environ.get("STA", "sta"))
    ap.add_argument("--fmt", default="", help="comma-separated: bf16,fp16,tf32,fp32")
    ap.add_argument("--version", default="", help="comma-separated: v1..v5")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--load", type=float, default=5.0,
                    help="output load in fF (Nangate45 liberty unit)")
    ap.add_argument("--driving-cell", default="BUF_X1",
                    help="input driving cell for ABC and OpenSTA")
    ap.add_argument("--csv", default="", help="default: <out>/results.csv")
    args = ap.parse_args()

    STA = args.sta
    if not os.path.exists(args.lib):
        sys.exit(f"missing liberty: {args.lib}")
    if not shutil.which(STA):
        sys.exit(f"missing OpenSTA binary: {STA}")

    fmts = args.fmt.split(",") if args.fmt else sorted(os.listdir(args.sv))
    fmts = [f for f in fmts if os.path.isdir(os.path.join(args.sv, f))]
    versions = args.version.split(",") if args.version else ["v1", "v2", "v3", "v4", "v5"]

    jobs = []
    for fmt in fmts:
        for version in versions:
            sv = os.path.join(args.sv, fmt, f"FMul{version.upper()}.sv")
            if not os.path.exists(sv):
                print(f"skip missing {sv}", file=sys.stderr)
                continue
            jobs.append((fmt, version, sv, os.path.join(args.out, fmt, version)))
    print(f"{len(jobs)} designs, {args.jobs} jobs")

    rows = []
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [
            ex.submit(one_job, fmt, ver, sv, args.lib, outdir, args.force,
                      args.load, args.driving_cell)
            for fmt, ver, sv, outdir in jobs
        ]
        for fut in as_completed(futs):
            name, res = fut.result()
            print(
                f"{name}: area={res['area_um2']} cells={res['cells']} "
                f"delay={res['delay_ns']} path_cells={res['path_cells']}"
                + (f" ERR={res['error']}" if res["error"] else "")
            )
            rows.append(res)
    csv_path = args.csv or os.path.join(args.out, "results.csv")
    # A run may select only a few formats/versions; keep rows from earlier runs
    # for the rest instead of silently dropping them from the summary.
    if os.path.exists(csv_path):
        old_rows = list(csv.DictReader(open(csv_path)))
        fresh = {(r["format"], r["version"]) for r in rows}
        rows += [r for r in old_rows
                 if (r["format"], r["version"]) not in fresh]
    rows.sort(key=lambda r: (r["format"], r["version"]))

    os.makedirs(os.path.dirname(csv_path) or ".", exist_ok=True)
    with open(csv_path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)
    print("wrote", csv_path)
    return 0 if all(not r["error"] for r in rows) else 1


if __name__ == "__main__":
    sys.exit(main())
