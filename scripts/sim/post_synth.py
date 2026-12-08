#!/usr/bin/env python3
"""Post-synthesis regression for the Chisel FAdd/FMul versions.

Each selected RTL design is flattened with Yosys to a generic gate netlist,
then simulated with the normal reference-model testbench.  The generic
netlist keeps the original module ports, so scripts/sim/check_ref.py can be
reused via its --rtl-dir option.

Examples:
  python3 scripts/sim/post_synth.py
  python3 scripts/sim/post_synth.py --versions fadd.v3,fadd.v4,fmul.v6
  python3 scripts/sim/post_synth.py --format bf16 --random 2000
"""

import argparse
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent))
from versions import discover_versions, split_version, version_key

MODULE = {"fmul": "FMul", "fadd": "FAdd"}


def netlist(version, fmt):
    family, local = split_version(version)
    top = f"{MODULE[family]}{local.upper()}"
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


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--format", default="bf16",
                    choices=["bf16", "fp16", "tf32", "fp32"])
    ap.add_argument("--versions", default="",
                    help="comma-separated versions (default: all Chisel versions)")
    ap.add_argument("--random", type=int, default=1000)
    ap.add_argument("--sim", default="iverilog", choices=["iverilog", "verilator"])
    ap.add_argument("--max-examples", type=int, default=3)
    args = ap.parse_args()

    if args.versions:
        versions = args.versions.split(",")
    else:
        versions = [v for v in discover_versions()
                    if split_version(v)[1].startswith("v")]
    versions = sorted(versions, key=version_key)

    for version in versions:
        out = netlist(version, args.format)
        print(f"netlist {version} {args.format}: {out.relative_to(ROOT)}")
        cp = subprocess.run([
            sys.executable, str(HERE / "check_ref.py"),
            "--version", version,
            "--format", args.format,
            "--random", str(args.random),
            "--max-examples", str(args.max_examples),
            "--rtl-dir", str(ROOT / "synth" / "postsim"),
            "--sim", args.sim,
        ], cwd=ROOT)
        if cp.returncode:
            raise SystemExit(f"post-synthesis test failed for {version}/{args.format}")
    print("PASS: all post-synthesis regressions matched")


if __name__ == "__main__":
    main()
