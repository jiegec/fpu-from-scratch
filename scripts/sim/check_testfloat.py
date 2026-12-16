#!/usr/bin/env python3
"""Run FPU implementations against Berkeley TestFloat vectors.

TestFloat's `testfloat_gen` produces f16/f32 cases together with the
SoftFloat reference result and exception flags.  The generated (a, b) pairs
are simulated with scripts/sim/tb_fmul.sv and compared bit-for-bit.

TestFloat 3e has arithmetic only for f16/f32 (bf16 is conversion-only), so
bf16/tf32 remain covered by scripts/sim/check_ref.py.

The exhaustive f16/f32 mulAdd case set is larger than six million level-1
vectors, so fmuladd streams TestFloat's endless level-2 generator and stops
after --vectors cases.  Two-operand operations use the exhaustive level-1/2
case set.  --level therefore does not apply to fmuladd.

Domains:
  fmul.v1: normal inputs/results, RTZ
  fmul.v2: normal inputs/results, all five rounding modes
  fmul.v3: normal/subnormal inputs, normal/subnormal/zero results
      (overflow results and zero/inf/NaN inputs are skipped)
  fmul.v4: all inputs and results, including overflow and special values;
           NaNs are compared as "is NaN", ignoring payload and sign.
  fmul.v5+: same domain; under Verilator, exception flags are also compared.
  fmul.fudian: same result domain as fmul.v5; fixed after-rounding tininess.
  fmul.hardfloat: same result domain as fmul.v5; both before/after tininess.
  fadd.v1: positive normal operands, RTZ, normal results only.
  fmuladd.v1: full domain and all five rounding modes; flags are compared
      under Verilator.
  fdiv.v1: positive normal operands, RTZ, normal results only.
  fdiv.v2: normal operands, all five rounding modes, normal results only.

Examples:
  scripts/sim/build_testfloat.sh
  python3 scripts/sim/check_testfloat.py
  python3 scripts/sim/check_testfloat.py --version fmul.v3 --format fp32 --vectors 100000
  python3 scripts/sim/check_testfloat.py --version fdiv.v1 --format fp16
  python3 scripts/sim/check_testfloat.py --version fmuladd.v1 --format fp16
  python3 scripts/sim/check_testfloat.py --build
"""

import argparse
import concurrent.futures
import os
import subprocess
import sys
from pathlib import Path

import check_ref as base
import fp_ref as ref
from versions import family_info, version_key

PROFILES = {
    **base.MUL_VERSIONS, **base.FADD_VERSIONS,
    **base.FMULADD_VERSIONS, **base.FDIV_VERSIONS,
}

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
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
TF_ROUND = {
    "rne": "near_even",
    "rz": "minMag",
    "ru": "max",
    "rd": "min",
    "rna": "near_maxMag",
}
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
            "run `scripts/sim/build_testfloat.sh` or pass --build/--binary"
        )
    return binary


def generate(binary, fmt_name, mode, n, seed, level, tininess, op="mul"):
    tf_fmt = TF_FORMATS[fmt_name]
    operands = family_info(op)["operands"]
    fields = operands + 2
    function = f"{tf_fmt}_{family_info(op)['testfloat_op']}"
    cmd = [
        str(binary),
        f"-{tf_fmt}",
        f"-r{TF_ROUND[mode]}",
        "-seed",
        str(seed),
        f"-tininess{tininess}",
    ]
    # Exhaustive mulAdd vectors are enormous (more than six million level-1
    # cases), so stream an endless level-2 sequence and stop at the requested
    # count.  Two-operand operations still use TestFloat's exhaustive mode.
    stream = operands == 3
    if stream:
        cmd.append("-forever")
    else:
        cmd += ["-n", str(n), "-level", str(level)]
    cmd.append(function)

    rows = []

    def parse(line):
        f = line.split()
        if len(f) != fields:
            return None
        try:
            return (
                tuple(int(x, 16) for x in f[:operands]),
                int(f[operands], 16),
                int(f[operands + 1], 16),
            )
        except ValueError:
            return None

    if stream:
        proc = subprocess.Popen(
            cmd, text=True, bufsize=1,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        for line in proc.stdout:
            row = parse(line)
            if row is not None:
                rows.append(row)
                if len(rows) >= n:
                    break
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()
        stderr = proc.stderr.read()
        if len(rows) < n:
            print(stderr)
            raise SystemExit(
                f"testfloat_gen failed for {fmt_name}/{mode} "
                f"(wanted {n} cases, got {len(rows)})"
            )
    else:
        cp = subprocess.run(cmd, text=True, capture_output=True)
        if cp.returncode != 0:
            print(cp.stdout)
            print(cp.stderr)
            raise SystemExit(
                f"testfloat_gen failed for {fmt_name}/{mode} "
                f"(TestFloat requires at least 46464 cases at level 1)"
            )
        for line in cp.stdout.splitlines():
            row = parse(line)
            if row is not None:
                rows.append(row)
    return rows


def in_domain(version, f, operands, z, flags):
    profile = PROFILES[version]
    classified = [ref.classify(x, f) for x in operands]
    kinds = [item[0] for item in classified]
    kz = ref.classify(z, f)[0]

    if any(kind not in profile["input_kinds"] for kind in kinds):
        return False
    if profile.get("positive_normal") and any(
        item[0] != "normal" or item[1] != 0 for item in classified
    ):
        return False
    if flags & FLAG_OVERFLOW and "overflow" not in profile["output_cats"]:
        return False

    if profile.get("op") == "fmul" and profile["normal_only"]:
        # normal operands, and an exact product that is normal
        if any(kind != "normal" for kind in kinds):
            return False
        k = ref.product_exponent(operands[0], operands[1], f)
        eMin = 1 - f["bias"]
        eMax = (1 << f["eBits"]) - 2 - f["bias"]
        if k is None or not (eMin <= k < eMax):
            return False
        return kz == "normal"

    if profile["full_domain"]:
        return True

    return kz in profile["output_cats"]


def is_nan_bits(raw, f):
    maxe = (1 << f["eBits"]) - 1
    exp = (raw >> (f["mBits"] + f["pad"])) & maxe
    man = (raw >> f["pad"]) & ((1 << f["mBits"]) - 1)
    return exp == maxe and man != 0


def same_result(version, f, got, expect):
    """V4+ canonicalize NaNs, so compare only NaN-ness for NaN results."""
    if got == expect:
        return True
    if PROFILES[version]["canonical_nan"] and is_nan_bits(expect, f):
        return is_nan_bits(got, f)
    return False


def example(f, operands, mode, dut, expect, flags):
    w = f["width"] // 4
    prefix = " ".join(
        f"{name}=0x{x:0{w}x}"
        for name, x in zip(("a", "b", "c"), operands)
    )
    return (
        f"{prefix} {mode}: "
        f"dut=0x{dut:0{w}x} ref=0x{expect:0{w}x} flags=0x{flags:02x}"
    )


def run_mode(binary, version, fmt_name, mode, bit, n, seed, level, max_examples,
             data_tag=None, tininess="after", compare_flags=False, op="mul"):
    f = ref.FMTS[fmt_name]
    rows = generate(binary, fmt_name, mode, n, seed, level, tininess, op)
    if PROFILES[version]["full_domain"]:
        # V4+ cover every input class and every result category.
        kept = rows
    else:
        kept = [r for r in rows if in_domain(version, f, *r)]
    vecs = [operands for operands, _, _ in kept]
    single_mode = base.SIMULATOR == "verilator"
    use_flags = single_mode and compare_flags
    if single_mode:
        hw = base.run_dut(
            version, fmt_name, vecs, rm_start=bit, rm_count=1,
            data_tag=data_tag, show_flags=use_flags,
            tininess=1 if tininess == "after" else 0,
        )
    else:
        hw = base.run_dut(version, fmt_name, vecs, data_tag=data_tag)

    bad = 0
    flag_bad = 0
    mode_diff = 0
    examples = []
    for i, (operands, z, flags) in enumerate(kept):
        if (not single_mode and PROFILES[version]["rtz_only"]
                and len(set(hw[i])) != 1):
            mode_diff += 1
        got = hw[i][0] if single_mode else hw[i][bit]
        if not same_result(version, f, got, z):
            bad += 1
            if len(examples) < max_examples:
                examples.append(example(f, operands, mode, got, z, flags))
        if use_flags:
            got_flags = hw[i][1]
            expected_flags = flags & 0x1f
            if got_flags != expected_flags:
                flag_bad += 1
                if len(examples) < max_examples:
                    examples.append(
                        "flags " + " ".join(
                            f"{name}=0x{x:0{f['width']//4}x}"
                            for name, x in zip(("a", "b", "c"), operands)
                        ) + f" {mode}: "
                        f"dut=0x{got_flags:02x} ref=0x{expected_flags:02x}"
                    )

    return dict(
        generated=len(rows),
        kept=len(kept),
        bad=bad,
        flag_bad=flag_bad,
        mode_diff=mode_diff,
        examples=examples,
    )


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    all_versions = sorted(PROFILES, key=version_key)
    ap.add_argument("--version", default="all",
                    help="version name, e.g. fmul.v1 or fadd.v1 (default: all)")
    ap.add_argument(
        "--format",
        choices=["all", "fp32", "fp16"],
        default="all",
        help="TestFloat only supports f32/f16 arithmetic; bf16/tf32 use check_ref.py",
    )
    ap.add_argument(
        "--vectors",
        type=int,
        default=50000,
        help="test cases per mode (TestFloat minimum is 46464 at level 1 "
             "for two-operand operations; fmuladd streams this many cases)",
    )
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--level", type=int, choices=[1, 2], default=1)
    ap.add_argument(
        "--tininess", choices=["before", "after"], default="after",
        help="underflow tininess mode (default: after)",
    )
    ap.add_argument("--binary", default=None)
    ap.add_argument("--build", action="store_true")
    ap.add_argument("--max-examples", type=int, default=5)
    ap.add_argument(
        "--sim", choices=["auto", "iverilog", "verilator"], default="auto"
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(4, os.cpu_count() or 1),
        help="parallel (version, format) jobs (default: up to 4)",
    )
    args = ap.parse_args()

    if args.version != "all" and "." not in args.version:
        ap.error("--version must be canonical, e.g. fmul.v1 or fadd.v1")

    base.VERSIONS = PROFILES
    if args.version != "all" and args.version not in PROFILES:
        ap.error(f"unknown version: {args.version}")

    if args.build:
        build_testfloat()
    base.SIMULATOR = base.choose_simulator(args.sim)
    print(f"simulator: {base.SIMULATOR}")
    binary = find_binary(args.binary)

    # keep TestFloat work files separate from check_ref.py
    base.WORK = ROOT / "out" / "testfloat"

    versions = list(PROFILES) if args.version == "all" else [args.version]
    formats = ["fp32", "fp16"] if args.format == "all" else [args.format]

    def run_pair(version, fmt_name):
        profile = PROFILES[version]
        lines = []
        ok = True
        compare_flags = (profile["check_flags"]
                         and base.SIMULATOR == "verilator")
        if profile["rtz_only"]:
            res = run_mode(
                binary, version, fmt_name, "rz", 1,
                args.vectors, args.seed, args.level, args.max_examples,
                tininess=args.tininess, compare_flags=compare_flags,
                op=profile["op"],
            )
            mode_inv = "yes" if res["mode_diff"] == 0 else "no"
            ok = res["bad"] == 0 and res["mode_diff"] == 0
            lines.append(
                f"[testfloat {version}] {fmt_name:4s}: "
                f"RTZ {res['bad']}/{res['kept']} "
                f"mode_invariant={mode_inv} "
                f"{'PASS' if ok else 'FAIL'}"
            )
            lines.extend(f"    {e}" for e in res["examples"])
            return lines, ok

        parts = []
        for mode, bit in profile["tb_modes"]:
            res = run_mode(
                binary, version, fmt_name, mode, bit,
                args.vectors, args.seed, args.level, args.max_examples,
                tininess=args.tininess, compare_flags=compare_flags,
                op=profile["op"],
            )
            parts.append(f"{mode.upper()}:{res['bad']}/{res['kept']}")
            if compare_flags:
                parts.append(f"FLAGS:{res['flag_bad']}")
            lines.extend(f"    {e}" for e in res["examples"])
            if res["bad"] or res["flag_bad"]:
                ok = False
        lines.append(
            f"[testfloat {version}] {fmt_name:4s}: "
            + " ".join(parts)
            + f" {'PASS' if ok else 'FAIL'}"
        )
        return lines, ok

    pairs = [(version, fmt) for version in versions for fmt in formats]
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(lambda p: run_pair(*p), pairs))

    failures = 0
    for lines, ok in results:
        for line in lines:
            print(line)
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
