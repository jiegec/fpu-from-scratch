#!/usr/bin/env python3
"""Run FMul V1/V2/V3/V4 against Berkeley TestFloat vectors.

TestFloat's `testfloat_gen` produces f16/f32 cases together with the
SoftFloat reference result and exception flags.  The generated (a, b) pairs
are simulated with scripts/tb_fmul.sv and compared bit-for-bit.

TestFloat 3e has arithmetic only for f16/f32 (bf16 is conversion-only), so
bf16/tf32 remain covered by scripts/check_fmul.py.

Domains:
  v1: normal inputs/results, RTZ
  v2: normal inputs/results, all four rounding modes
  v3: normal/subnormal inputs, normal/subnormal/zero results, all four modes
      (overflow results and zero/inf/NaN inputs are skipped)
  v4: all inputs and results, including overflow and special values; NaNs are
      compared as "is NaN", ignoring payload and sign

Examples:
  scripts/build_testfloat.sh
  python3 scripts/check_testfloat.py
  python3 scripts/check_testfloat.py --version v3 --format fp32 --vectors 100000
  python3 scripts/check_testfloat.py --build
"""

import argparse
import os
import subprocess
import sys
from pathlib import Path

import check_fmul as base
import fmul_ref as ref

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PLATFORM = os.environ.get("TESTFLOAT_PLATFORM", "Linux-x86_64-GCC")
DEFAULT_BIN = (
    ROOT
    / "third_party"
    / "berkeley-testfloat-3"
    / "build"
    / PLATFORM
    / "testfloat_gen"
)
TF_FORMATS = {"fp32": "f32", "fp16": "f16"}
TF_ROUND = {"rne": "near_even", "rz": "minMag", "ru": "max", "rd": "min"}
FLAG_OVERFLOW = 0x04


def build_testfloat():
    cp = subprocess.run([str(HERE / "build_testfloat.sh")], cwd=ROOT)
    if cp.returncode != 0:
        raise SystemExit("TestFloat build failed")


def find_binary(path):
    binary = Path(path) if path else DEFAULT_BIN
    if not binary.is_file():
        raise SystemExit(
            f"missing {binary}\n"
            "run `scripts/build_testfloat.sh` or pass --build/--binary"
        )
    return binary


def generate(binary, fmt_name, mode, n, seed, level):
    tf_fmt = TF_FORMATS[fmt_name]
    cmd = [
        str(binary),
        f"-{tf_fmt}",
        f"-r{TF_ROUND[mode]}",
        "-n",
        str(n),
        "-seed",
        str(seed),
        "-level",
        str(level),
        f"{tf_fmt}_mul",
    ]
    cp = subprocess.run(cmd, text=True, capture_output=True)
    if cp.returncode != 0:
        print(cp.stdout)
        print(cp.stderr)
        raise SystemExit(
            f"testfloat_gen failed for {fmt_name}/{mode} "
            f"(TestFloat requires at least 46464 cases at level 1)"
        )

    rows = []
    for line in cp.stdout.splitlines():
        fields = line.split()
        if len(fields) != 4:
            continue
        try:
            a, b, z, flags = (int(x, 16) for x in fields)
        except ValueError:
            continue
        rows.append((a, b, z, flags))
    return rows


def in_domain(version, f, a, b, z, flags):
    ka = ref.classify(a, f)[0]
    kb = ref.classify(b, f)[0]
    kz = ref.classify(z, f)[0]

    if version in ("v1", "v2"):
        # normal operands, and an exact product that is normal
        if ka != "normal" or kb != "normal":
            return False
        if flags & FLAG_OVERFLOW:
            return False
        k = ref.product_exponent(a, b, f)
        eMin = 1 - f["bias"]
        eMax = (1 << f["eBits"]) - 2 - f["bias"]
        if k is None or not (eMin <= k < eMax):
            return False
        return kz == "normal"

    if version == "v4":
        # V4 handles every input class and every result category.
        return True

    # v3: normal/subnormal operands, no overflow; zero/subnormal results ok
    if ka not in ("normal", "subnormal") or kb not in ("normal", "subnormal"):
        return False
    if flags & FLAG_OVERFLOW:
        return False
    return kz in ("normal", "subnormal", "zero")


def same_result(version, f, got, expect):
    """V4 canonicalizes NaNs, so compare only NaN-ness for NaN results."""
    if version == "v4" and ref.is_nan(expect, f):
        return ref.is_nan(got, f)
    return got == expect


def example(f, a, b, mode, dut, expect, flags):
    w = f["width"] // 4
    return (
        f"a=0x{a:0{w}x} b=0x{b:0{w}x} {mode}: "
        f"dut=0x{dut:0{w}x} ref=0x{expect:0{w}x} flags=0x{flags:02x}"
    )


def run_mode(binary, version, fmt_name, mode, bit, n, seed, level, max_examples):
    f = ref.FMTS[fmt_name]
    rows = generate(binary, fmt_name, mode, n, seed, level)
    kept = [r for r in rows if in_domain(version, f, *r)]
    vecs = [(a, b) for a, b, _, _ in kept]
    hw = base.run_dut(version, fmt_name, vecs)

    bad = 0
    mode_diff = 0
    examples = []
    for i, (a, b, z, flags) in enumerate(kept):
        if version == "v1" and len(set(hw[i])) != 1:
            mode_diff += 1
        got = hw[i][bit]
        if not same_result(version, f, got, z):
            bad += 1
            if len(examples) < max_examples:
                examples.append(example(f, a, b, mode, got, z, flags))

    return dict(
        generated=len(rows),
        kept=len(kept),
        bad=bad,
        mode_diff=mode_diff,
        examples=examples,
    )


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--version", choices=["all", "v1", "v2", "v3", "v4"], default="all")
    ap.add_argument(
        "--format",
        choices=["all", "fp32", "fp16"],
        default="all",
        help="TestFloat only supports f32/f16 arithmetic; bf16/tf32 use check_fmul.py",
    )
    ap.add_argument(
        "--vectors",
        type=int,
        default=50000,
        help="test cases per mode (TestFloat minimum is 46464 at level 1)",
    )
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--level", type=int, choices=[1, 2], default=1)
    ap.add_argument("--binary", default=None)
    ap.add_argument("--build", action="store_true")
    ap.add_argument("--max-examples", type=int, default=5)
    ap.add_argument(
        "--sim", choices=["auto", "iverilog", "verilator"], default="auto"
    )
    args = ap.parse_args()

    if args.build:
        build_testfloat()
    base.SIMULATOR = base.choose_simulator(args.sim)
    print(f"simulator: {base.SIMULATOR}")
    binary = find_binary(args.binary)

    # keep TestFloat work files separate from check_fmul.py
    base.WORK = ROOT / "out" / "testfloat"

    versions = ["v1", "v2", "v3", "v4"] if args.version == "all" else [args.version]
    formats = ["fp32", "fp16"] if args.format == "all" else [args.format]

    failures = 0
    for version in versions:
        profile = base.VERSIONS[version]
        for fmt_name in formats:
            if version == "v1":
                res = run_mode(
                    binary,
                    version,
                    fmt_name,
                    "rz",
                    1,
                    args.vectors,
                    args.seed,
                    args.level,
                    args.max_examples,
                )
                mode_inv = "yes" if res["mode_diff"] == 0 else "no"
                ok = res["bad"] == 0 and res["mode_diff"] == 0
                print(
                    f"[testfloat v1] {fmt_name:4s}: "
                    f"RTZ {res['bad']}/{res['kept']} "
                    f"mode_invariant={mode_inv} "
                    f"{'PASS' if ok else 'FAIL'}"
                )
                for e in res["examples"]:
                    print(f"    {e}")
                if not ok:
                    failures += 1
                continue

            parts = []
            ok = True
            for mode, bit in profile["tb_modes"]:
                res = run_mode(
                    binary,
                    version,
                    fmt_name,
                    mode,
                    bit,
                    args.vectors,
                    args.seed,
                    args.level,
                    args.max_examples,
                )
                parts.append(f"{mode.upper()}:{res['bad']}/{res['kept']}")
                for e in res["examples"]:
                    print(f"    {e}")
                if res["bad"]:
                    ok = False
            print(
                f"[testfloat {version}] {fmt_name:4s}: "
                + " ".join(parts)
                + f" {'PASS' if ok else 'FAIL'}"
            )
            if not ok:
                failures += 1

    print(f"\nwork files: {base.WORK.relative_to(ROOT)}")
    if failures:
        print(f"FAIL: {failures} run(s) had mismatches")
        return 1
    print("PASS: all TestFloat vectors matched")
    return 0


if __name__ == "__main__":
    sys.exit(main())
