#!/usr/bin/env python3
"""One entry point for all FMul/FAdd tests.

Runs, in order:
  1. scripts/sim/check_ref.py       -- exact reference-model regression (FMul/FAdd)
  2. scripts/sim/check_testfloat.py  -- Berkeley TestFloat f16/f32 vectors

Missing RTL / TestFloat binaries are built automatically (use --no-build to
forbid that, or --build to force a rebuild).  Both suites run even if the first
one fails, and the final exit status is non-zero if either suite failed.

Examples:
  python3 scripts/sim/run_all.py
  python3 scripts/sim/run_all.py --build
  python3 scripts/sim/run_all.py --skip-testfloat
  python3 scripts/sim/run_all.py --random 50000 --vectors 100000
"""

import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
PY = sys.executable
PLATFORM = os.environ.get("TESTFLOAT_PLATFORM", "Linux-x86_64-GCC")

sys.path.insert(0, str(HERE.parent))
from versions import (GENERATOR_COMMANDS, discover_fmul_versions,
                      discover_fadd_versions, split_version)


def run(cmd):
    print(f"\n$ {' '.join(str(x) for x in cmd)}", flush=True)
    return subprocess.run([str(x) for x in cmd], cwd=ROOT).returncode


def have_rtl():
    rtl = []
    for version in discover_fmul_versions():
        _, local = split_version(version)
        if local.startswith("v"):
            rtl.append((version, f"FMulV{local[1:]}.sv"))
    for version in discover_fadd_versions():
        _, local = split_version(version)
        if local.startswith("v"):
            rtl.append((version, f"FAddV{local[1:]}.sv"))
    return bool(rtl) and all(
        (ROOT / "generated" / "sv" / fmt / name).is_file()
        for fmt in ("fp32", "tf32", "fp16", "bf16")
        for _, name in rtl
    )


def have_testfloat():
    return (
        ROOT
        / "third_party"
        / "berkeley-testfloat-3"
        / "build"
        / PLATFORM
        / "testfloat_gen"
    ).is_file()


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    build = ap.add_mutually_exclusive_group()
    build.add_argument(
        "--build",
        action="store_true",
        help="force rebuilding RTL and TestFloat before testing",
    )
    build.add_argument(
        "--no-build",
        action="store_true",
        help="never build; fail if RTL/TestFloat is missing",
    )
    ap.add_argument(
        "--skip-testfloat",
        action="store_true",
        help="run only the reference-model suite",
    )
    ap.add_argument(
        "--random",
        type=int,
        default=15000,
        help="random normal pairs per format for check_ref.py",
    )
    ap.add_argument(
        "--vectors",
        type=int,
        default=50000,
        help="TestFloat cases per mode (minimum 46464 at level 1)",
    )
    ap.add_argument("--seed", type=int, default=20261202)
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(4, os.cpu_count() or 1),
        help="parallel (version, format) jobs per suite (default: up to 4)",
    )
    args = ap.parse_args()

    allow_build = not args.no_build
    need_build = args.build

    if args.build or not have_rtl():
        if not allow_build:
            print("ERROR: generated RTL is missing and --no-build was given", file=sys.stderr)
            return 2
        need_build = True

    if not args.skip_testfloat and (args.build or not have_testfloat()):
        if not allow_build:
            print(
                "ERROR: testfloat_gen is missing and --no-build was given\n"
                "run scripts/sim/build_testfloat.sh or omit --no-build",
                file=sys.stderr,
            )
            return 2
        need_build = True

    if args.build or need_build:
        if shutil.which("mill") is None:
            print("ERROR: mill not found", file=sys.stderr)
            return 2
        print("=== building generated RTL ===")
        for cmd in GENERATOR_COMMANDS:
            if run(cmd) != 0:
                print("ERROR: RTL build failed", file=sys.stderr)
                return 1
        if not args.skip_testfloat:
            print("=== building Berkeley TestFloat ===")
            if run([str(HERE / "build_testfloat.sh")]) != 0:
                print("ERROR: TestFloat build failed", file=sys.stderr)
                return 1

    results = {}

    print("\n=== reference-model regression ===")
    results["reference"] = (
        run(
            [
                PY,
                str(HERE / "check_ref.py"),
                "--random",
                str(args.random),
                "--seed",
                str(args.seed),
                "--jobs",
                str(args.jobs),
            ]
        )
        == 0
    )

    if not args.skip_testfloat:
        print("\n=== Berkeley TestFloat ===")
        results["testfloat"] = (
            run(
                [
                    PY,
                    str(HERE / "check_testfloat.py"),
                    "--vectors",
                    str(args.vectors),
                    "--seed",
                    str(args.seed),
                    "--jobs",
                    str(args.jobs),
                ]
            )
            == 0
        )

    print("\n=== summary ===")
    for name, ok in results.items():
        print(f"{name:12s}: {'PASS' if ok else 'FAIL'}")
    ok = all(results.values())
    print("ALL PASS" if ok else "SOME TESTS FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
