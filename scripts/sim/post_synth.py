#!/usr/bin/env python3
"""Post-synthesis regression for FMul/FAdd/FDiv.

Two netlist sources are supported:

  dc      Simulate the Design Compiler netlists written by
          scripts/syn/synth_fp.py.  Standard-cell behaviour comes from the
          Liberty files; the clocked register wrapper is driven directly.
          This is the default and covers local and external implementations,
          including the native sequential fdiv.multicycle handshake designs.

  yosys   Flatten the generated RTL to generic gates with Yosys, then reuse
          check_ref.py for the comparison.  This needs no DC netlist and is
          useful as a quick structural sanity check.

Examples:
  # All existing ASAP7 fp32 DC netlists
  python3 scripts/sim/post_synth.py

  # One family / one netlist
  python3 scripts/sim/post_synth.py --versions fmul.v6,fadd.v5
  python3 scripts/sim/post_synth.py --versions fmul.fudian --random 5000

  # RTL-to-generic-gate flow
  python3 scripts/sim/post_synth.py --backend yosys --format bf16

DC netlists are discovered under:
  synth/<family>/dc/<tech>/<format>/<version>/*.syn.v
"""

import argparse
import copy
import csv
import os
import random
import shutil
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CACHE = ROOT / ".cache"

sys.path.insert(0, str(HERE))
import check_ref
import fp_ref as ref

sys.path.insert(0, str(ROOT / "scripts"))
from versions import (chisel_top, discover_versions, split_version,
                      supports_format, version_key)

sys.path.insert(0, str(ROOT / "scripts" / "syn"))
import synth_fp

TB_TEMPLATE = HERE / "post_synth_tb.cpp.in"
CELLS_LOCK = threading.Lock()


# ---------------------------------------------------------------------------
# DC netlist flow
# ---------------------------------------------------------------------------
def ensure_cells(tech):
    """Return a Verilog file with behavioural models for all cells."""
    cells = CACHE / tech / "sim_cells.v"
    libs = [Path(p) for p in synth_fp.tech_paths(tech, "libs")]
    missing = [str(p) for p in libs if not p.exists()]
    if missing:
        raise SystemExit("missing Liberty files: " + ", ".join(missing))
    with CELLS_LOCK:
        newest = max(p.stat().st_mtime for p in libs)
        if cells.exists() and cells.stat().st_mtime >= newest:
            return cells
        if shutil.which("yosys") is None:
            raise SystemExit("yosys not found (needed to build cell models)")
        lines = [
            f"read_liberty -ignore_miss_func -ignore_miss_dir {p}"
            for p in libs
        ]
        lines.append(f"write_verilog -noattr {cells}")
        cells.parent.mkdir(parents=True, exist_ok=True)
        cp = subprocess.run(["yosys", "-q", "-p", "\n".join(lines)],
                            text=True, capture_output=True)
        if cp.returncode != 0:
            print(cp.stdout)
            print(cp.stderr)
            raise SystemExit(f"yosys failed to build cell models for {tech}")
        return cells


def find_netlist(version, fmt, tech, root):
    family, _ = split_version(version)
    d = root / family / "dc" / tech / fmt / version
    files = sorted(d.glob("*.syn.v"))
    if not files:
        return None, None
    files.sort(key=lambda p: (not p.name.endswith("Reg.syn.v"), p.name))
    net = files[0]
    return net, net.name[:-len(".syn.v")]


def write_vectors(path, vecs, width):
    import struct
    pack = struct.Struct("<II" if width <= 32 else "<QQ")
    with open(path, "wb") as fh:
        for a, b in vecs:
            fh.write(pack.pack(a, b))


def read_results(path, nvec, width):
    import struct
    pack = struct.Struct("<II" if width <= 32 else "<QQ")
    data = []
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(pack.size)
            if len(chunk) < pack.size:
                break
            data.append(pack.unpack(chunk))
    if len(data) != 5 * nvec:
        raise RuntimeError(f"got {len(data)} result slots for {nvec} vectors")
    return [[data[5 * i + j][0] for j in range(5)] for i in range(nvec)]


def run_dc_one(version, fmt, args, cells):
    net, top = find_netlist(version, fmt, args.tech, args.netlist_root)
    if net is None:
        return dict(version=version, format=fmt, status="SKIP",
                    bad=None, tested=0, vectors=0,
                    note="no synthesized netlist", path="")
    work = CACHE / "postsim" / args.tech / fmt / version
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)

    f = ref.FMTS[fmt]
    vecs = check_ref.gen_vectors(version, f, random.Random(args.seed), args.random)
    write_vectors(work / "vec.bin", vecs, f["width"])

    profile = copy.deepcopy(check_ref.VERSIONS[version])
    profile["check_flags"] = False
    multi_cycle = bool(profile.get("multi_cycle", False))
    tmpl_path = (HERE / "verilator_multicycle_tb.cpp.in"
                 if multi_cycle else TB_TEMPLATE)
    tmpl = tmpl_path.read_text()
    cpp_type = "uint32_t" if f["width"] <= 32 else "uint64_t"
    (work / "tb.cpp").write_text(
        tmpl.replace("@MODULE@", top).replace("@TYPE@", cpp_type)
    )
    obj = work / "obj"
    exe = obj / "sim"
    cmd = [
        "verilator", "--cc", "--exe", "--build", "--top-module", top,
        "-Mdir", str(obj), "-o", "sim", str(work / "tb.cpp"),
        str(cells), str(net), "-CFLAGS", "-O2", "-Wno-fatal",
    ]
    cp = subprocess.run(cmd, text=True, capture_output=True)
    (work / "verilator.log").write_text(cp.stdout + cp.stderr)
    if cp.returncode != 0 or not exe.exists():
        return dict(version=version, format=fmt, status="BUILD-FAIL",
                    bad=None, tested=0, vectors=len(vecs),
                    note="verilator build failed", path=str(work))

    if multi_cycle:
        sim_args = [
            str(exe), "0", "5", str(work / "vec.bin"),
            str(work / "res.bin"), "0", "1",
        ]
    else:
        sim_args = [
            str(exe), str(work / "vec.bin"),
            str(work / "res.bin"), "0", "5",
        ]
    sp = subprocess.run(sim_args,
                        cwd=work, text=True, capture_output=True)
    (work / "sim.log").write_text(sp.stdout + sp.stderr)
    if sp.returncode != 0:
        return dict(version=version, format=fmt, status="SIM-FAIL",
                    bad=None, tested=0, vectors=len(vecs),
                    note="verilator run failed", path=str(work))

    hw = [
        list(x)
        for x in read_results(work / "res.bin", len(vecs), f["width"])
    ]
    res = check_ref.evaluate(profile, f, vecs, hw, args.max_examples)
    bad = res["bad"]
    status = "PASS" if bad == 0 else "FAIL"
    if bad == 0 and not args.keep:
        shutil.rmtree(work)
        work_path = ""
    else:
        work_path = str(work)
    return dict(version=version, format=fmt, status=status,
                bad=bad, tested=res["tested"], vectors=len(vecs),
                note=" | ".join(res["examples"][:args.max_examples]),
                path=work_path)


def run_dc(args, versions, formats):
    cells = ensure_cells(args.tech)
    print(f"cell models: {cells}")
    print(f"{len(versions) * len(formats)} netlists, {args.jobs} jobs, "
          f"{args.random} random vectors/format")

    jobs = [(fmt, v) for fmt in formats for v in versions]
    rows = []
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = {ex.submit(run_dc_one, v, fmt, args, cells): (fmt, v)
                for fmt, v in jobs}
        for fut in as_completed(futs):
            r = fut.result()
            rows.append(r)
            if r["status"] == "SKIP":
                print(f"[{r['version']}] {r['format']}: SKIP ({r['note']})")
            elif r["status"] == "PASS":
                print(f"[{r['version']}] {r['format']}: vectors={r['vectors']:,} "
                      f"tested={r['tested']:,} bad=0 PASS")
            else:
                print(f"[{r['version']}] {r['format']}: {r['status']} "
                      f"vectors={r['vectors']:,} tested={r['tested']:,} "
                      f"bad={r['bad']}")
                if r["note"]:
                    print(f"    {r['note']}")
                if r["path"]:
                    print(f"    work: {r['path']}")

    rows.sort(key=lambda r: (r["version"], r["format"]))
    if args.csv:
        path = Path(os.path.abspath(os.path.expanduser(args.csv)))
        path.parent.mkdir(parents=True, exist_ok=True)
        with open(path, "w", newline="") as fh:
            w = csv.DictWriter(fh, fieldnames=[
                "version", "format", "status", "vectors", "tested", "bad",
                "note", "path"])
            w.writeheader()
            for r in rows:
                w.writerow(r)
        print("wrote", path)

    ok = all(r["status"] in ("PASS", "SKIP") for r in rows)
    return 0 if ok else 1


# ---------------------------------------------------------------------------
# Yosys generic-netlist flow
# ---------------------------------------------------------------------------
def yosys_netlist(version, fmt):
    top = chisel_top(version)
    src = ROOT / "generated" / "sv" / fmt / f"{top}.sv"
    outdir = ROOT / "synth" / "postsim" / fmt
    outdir.mkdir(parents=True, exist_ok=True)
    out = outdir / f"{top}.sv"
    script = (
        f"read_verilog -sv {src}; hierarchy -top {top}; "
        f"proc; opt; flatten; techmap; opt; "
        f"write_verilog -noattr {out}"
    )
    cp = subprocess.run(["yosys", "-q", "-p", script], cwd=ROOT,
                        text=True, capture_output=True)
    if cp.returncode:
        raise SystemExit(f"yosys failed for {version}/{fmt}:\n{cp.stderr[-2000:]}")
    return out


def run_yosys(args, versions, formats):
    if args.csv or args.keep:
        print("note: --csv/--keep apply only to --backend dc", file=sys.stderr)
    failed = False
    for version in versions:
        family, local = split_version(version)
        if not local.startswith("v"):
            raise SystemExit(
                f"{version}: --backend yosys only supports local Chisel versions")
        for fmt in formats:
            if not supports_format(version, fmt):
                continue
            out = yosys_netlist(version, fmt)
            print(f"netlist {version} {fmt}: {out.relative_to(ROOT)}")
            # The v6 generic netlist triggers a Verilator issue, while
            # iverilog handles it correctly.  Keep iverilog as the default
            # for this backend; --sim verilator is still available.
            sim = "iverilog" if args.sim == "auto" else args.sim
            cp = subprocess.run([
                sys.executable, str(HERE / "check_ref.py"),
                "--version", version,
                "--format", fmt,
                "--random", str(args.random),
                "--seed", str(args.seed),
                "--max-examples", str(args.max_examples),
                "--jobs", str(args.jobs),
                "--rtl-dir", str(ROOT / "synth" / "postsim"),
                "--sim", sim,
            ], cwd=ROOT)
            failed = failed or cp.returncode != 0
    return 1 if failed else 0


# ---------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--backend", choices=("dc", "yosys"), default="dc",
                    help="netlist source (default: dc)")
    ap.add_argument("--version", "--versions", dest="version", default="",
                    help="comma-separated canonical versions (default: all)")
    ap.add_argument("--format", default="fp32",
                    help="comma-separated formats (default: fp32)")
    ap.add_argument("--tech", default="asap7", choices=sorted(synth_fp.TECHS),
                    help="technology of the DC netlists")
    ap.add_argument("--netlist-root", default=str(ROOT / "synth"),
                    help="root containing <op>/dc/<tech>/<fmt>/<version>/")
    ap.add_argument("--random", type=int, default=2000,
                    help="random vectors per format plus corner vectors")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--max-examples", type=int, default=5)
    ap.add_argument("--keep", action="store_true",
                    help="keep Verilator work directories (dc backend)")
    ap.add_argument("--csv", default="",
                    help="optional CSV summary path (dc backend)")
    ap.add_argument("--sim", default="auto",
                    choices=["auto", "iverilog", "verilator"],
                    help="simulator for --backend yosys (default: auto)")
    args = ap.parse_args()
    args.netlist_root = Path(os.path.abspath(
        os.path.expanduser(args.netlist_root)))

    if args.version:
        versions = args.version.split(",")
    else:
        versions = discover_versions(include_fudian=True,
                                     include_hardfloat=True,
                                     include_cvfpu=True)
        if args.backend == "yosys":
            versions = [v for v in versions
                        if split_version(v)[1].startswith("v")]
    for v in versions:
        if "." not in v:
            raise SystemExit(f"version {v!r} is not canonical")
    versions.sort(key=version_key)
    formats = args.format.split(",")

    if args.backend == "dc":
        if args.sim == "iverilog":
            raise SystemExit(
                "dc backend uses Verilator; use --backend yosys for iverilog")
        return run_dc(args, versions, formats)
    return run_yosys(args, versions, formats)


if __name__ == "__main__":
    sys.exit(main())
