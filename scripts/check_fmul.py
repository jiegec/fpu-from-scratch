#!/usr/bin/env python3
"""Manual regression runner for FMulV1 / FMulV2 / FMulV3.

The RTL is the generated SystemVerilog under generated/sv/<fmt>/.
Each run compiles scripts/tb_fmul.sv with iverilog, drives every vector with
all four roundingMode encodings, and compares the result against the exact
IEEE-754 model in fmul_ref.py.

Examples:
    # generate the RTL first (or pass --build)
    mill --no-daemon fpu.run
    python3 scripts/check_fmul.py

    python3 scripts/check_fmul.py --version v3 --format fp16
    python3 scripts/check_fmul.py --version v2 --random 50000
    python3 scripts/check_fmul.py --build

Supported domains:
    v1: normal inputs, normal results, RTZ (roundingMode is ignored)
    v2: normal inputs, normal results, all four rounding modes
    v3: normal/subnormal inputs; normal/subnormal/zero results; all four modes
        (overflow is skipped; zero/inf/NaN inputs are skipped)

Work files (vec.hex / res.hex / sim) are kept under out/fmul_tests/.
"""

import argparse
import random
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

import fmul_ref as ref

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TB = HERE / "tb_fmul.sv"
WORK = ROOT / "out" / "fmul_tests"
DUT_MODULE = {"v1": "FMulV1", "v2": "FMulV2", "v3": "FMulV3"}


# ---------------------------------------------------------------------------
# Vector generation
# ---------------------------------------------------------------------------
def add_signs(vecs, f, a, b):
    sb = 1 << (f["width"] - 1)
    for sa in (0, 1):
        for sb2 in (0, 1):
            vecs.append((a | (sa * sb), b | (sb2 * sb)))


def gen_normal(f, rng, n_random):
    """Normal operands, including exponent/mantissa corners and directed
    rounding cases."""
    m, bias = f["mBits"], f["bias"]
    maxe = (1 << f["eBits"]) - 1
    vecs = []

    # exponent boundary sweep with corner mantissas and all sign combinations
    exps = sorted({1, 2, max(1, bias - 1), bias, bias + 1, maxe - 1, maxe})
    mans = [0, 1, 2, (1 << m) - 1, 1 << (m - 1), (1 << m) - 2]
    for ea in exps:
        for eb in exps:
            for ma in mans:
                for mb in mans:
                    for sa in (0, 1):
                        for sb in (0, 1):
                            vecs.append(
                                (
                                    ref.encode(sa, ea, ma, f),
                                    ref.encode(sb, eb, mb, f),
                                )
                            )

    # random normal pairs
    for _ in range(n_random):
        ea = rng.randrange(1, maxe)
        eb = rng.randrange(1, maxe)
        vecs.append(
            (
                ref.encode(rng.getrandbits(1), ea, rng.getrandbits(m), f),
                ref.encode(rng.getrandbits(1), eb, rng.getrandbits(m), f),
            )
        )

    # directed cases: 1.5^2, tie, sticky, near 2.0, max*2 (overflow skipped later)
    one = ref.encode(0, bias, 0, f)
    one_ulp = ref.encode(0, bias, 1, f)
    half = ref.encode(0, bias, 1 << (m - 1), f)
    just_below_two = ref.encode(0, bias, (1 << m) - 2, f)
    maxf = ref.encode(0, maxe - 1, (1 << m) - 1, f)
    two = ref.encode(0, bias + 1, 0, f)
    sticky_a = ref.encode(0, 1, (1 << m) - 1, f)
    sticky_b = ref.encode(0, bias - 1, (1 << m) - 1, f)
    for a, b in [
        (half, half),
        (half, one_ulp),
        (half, ref.encode(0, bias, 3, f)),  # exact tie, ties-to-even
        (just_below_two, one_ulp),  # rounding carry across a binade
        (sticky_a, sticky_b),  # sticky bit below the guard
        (maxf, one),
        (maxf, two),
        (one, one_ulp),
    ]:
        add_signs(vecs, f, a, b)
    return vecs


def gen_v3(f, rng, n_random):
    """Normal and subnormal operands, including subnormal-result cases."""
    vecs = gen_normal(f, rng, n_random)
    m, bias = f["mBits"], f["bias"]
    maxe = (1 << f["eBits"]) - 1

    # subnormal mantissas: exhaustive for 16-bit formats / tf32, sampled for fp32
    if m <= 10:
        subm = list(range(1, 1 << m))
    else:
        subm = sorted(
            {1, 2, 3, (1 << m) - 1, (1 << m) - 2}
            | {1 << i for i in range(m)}
            | {rng.randrange(1, 1 << m) for _ in range(300)}
        )

    # normal partners: exponent corners + random
    partners = []
    for e in (1, bias - 1, bias, bias + 1, maxe - 1):
        for man in (0, 1, (1 << m) - 1):
            partners.append(ref.encode(0, e, man, f))
    partners += [
        ref.encode(0, rng.randrange(1, maxe), rng.getrandbits(m), f)
        for _ in range(15)
    ]

    # subnormal * normal (both operand orders, all sign combinations)
    for sman in subm:
        s = ref.encode(0, 0, sman, f)
        for p in partners:
            for sa in (0, 1):
                for sb in (0, 1):
                    sb_bit = 1 << (f["width"] - 1)
                    vecs.append((s | (sa * sb_bit), p | (sb * sb_bit)))
                    vecs.append((p | (sa * sb_bit), s | (sb * sb_bit)))

    # subnormal * subnormal (samples; exercises the far-underflow path)
    for _ in range(300):
        ma = subm[rng.randrange(len(subm))]
        mb = subm[rng.randrange(len(subm))]
        for sa in (0, 1):
            for sb in (0, 1):
                vecs.append(
                    (
                        ref.encode(sa, 0, ma, f),
                        ref.encode(sb, 0, mb, f),
                    )
                )

    # directed subnormal / underflow / overflow cases
    one = ref.encode(0, bias, 0, f)
    two = ref.encode(0, bias + 1, 0, f)
    min_norm = ref.encode(0, 1, 0, f)
    min_sub = ref.encode(0, 0, 1, f)
    max_sub = ref.encode(0, 0, (1 << m) - 1, f)
    maxf = ref.encode(0, maxe - 1, (1 << m) - 1, f)
    for a, b in [
        (min_sub, one),
        (min_sub, two),
        (min_sub, min_sub),
        (min_sub, maxf),
        (max_sub, two),
        (min_norm, min_norm),
        (maxf, two),
    ]:
        add_signs(vecs, f, a, b)
    return vecs


# ---------------------------------------------------------------------------
# Simulation
# ---------------------------------------------------------------------------
def build_rtl():
    if shutil.which("mill") is None:
        raise SystemExit("mill not found; build the RTL manually with `mill fpu.run`")
    print("building: mill --no-daemon fpu.run")
    cp = subprocess.run(["mill", "--no-daemon", "fpu.run"], cwd=ROOT)
    if cp.returncode != 0:
        raise SystemExit("RTL build failed")


def run_dut(version, fmt_name, vecs):
    f = ref.FMTS[fmt_name]
    if shutil.which("iverilog") is None:
        raise SystemExit("iverilog not found (install Icarus Verilog)")

    dut = ROOT / "generated" / "sv" / fmt_name / f"{DUT_MODULE[version]}.sv"
    if not dut.exists():
        raise SystemExit(
            f"missing {dut}\nrun `mill --no-daemon fpu.run` or pass --build"
        )

    work = WORK / version / fmt_name
    work.mkdir(parents=True, exist_ok=True)
    hexw = f["width"] // 4
    with open(work / "vec.hex", "w") as fh:
        for a, b in vecs:
            fh.write(f"{a:0{hexw}x} {b:0{hexw}x}\n")

    exe = work / "sim"
    cmd = [
        "iverilog",
        "-g2012",
        f"-DDUT_MODULE={DUT_MODULE[version]}",
        f"-DWIDTH={f['width']}",
        "-o",
        str(exe),
        str(TB),
        str(dut),
    ]
    cp = subprocess.run(cmd, cwd=work, text=True, capture_output=True)
    if cp.returncode != 0:
        print(cp.stdout)
        print(cp.stderr)
        raise SystemExit(f"iverilog failed for {version}/{fmt_name}")

    sp = subprocess.run(["vvp", str(exe)], cwd=work, text=True, capture_output=True)
    if sp.returncode != 0:
        print(sp.stdout)
        print(sp.stderr)
        raise SystemExit(f"simulation failed for {version}/{fmt_name}")

    result = [int(x, 16) for x in (work / "res.hex").read_text().split()]
    if len(result) != 4 * len(vecs):
        raise SystemExit(
            f"{version}/{fmt_name}: got {len(result)} results for {len(vecs)} vectors"
        )
    return [result[4 * i : 4 * i + 4] for i in range(len(vecs))], work


# ---------------------------------------------------------------------------
# Comparison
# ---------------------------------------------------------------------------
def example(f, a, b, mode, dut, expect):
    w = f["width"] // 4
    return (
        f"a=0x{a:0{w}x} b=0x{b:0{w}x} {mode}: "
        f"dut=0x{dut:0{w}x} ref=0x{expect:0{w}x} "
        f"({ref.raw_to_float(dut, f):+.8g} vs {ref.raw_to_float(expect, f):+.8g})"
    )


def evaluate(version, fmt_name, vecs, hw, max_examples):
    f = ref.FMTS[fmt_name]
    eMin = 1 - f["bias"]
    eMax = (1 << f["eBits"]) - 2 - f["bias"]

    res = dict(
        vectors=len(vecs),
        tested=0,
        skipped=0,
        bad=0,
        examples=[],
        mode_tested=Counter(),
        mode_bad=Counter(),
        cat_tested=Counter(),
        cat_bad=Counter(),
        mode_diff=0,
    )

    for i, (a, b) in enumerate(vecs):
        ka = ref.classify(a, f)[0]
        kb = ref.classify(b, f)[0]

        if version in ("v1", "v2"):
            # normal operands, and an exact product that is normal: no
            # subnormal-output / overflow handling in V1/V2.
            if ka != "normal" or kb != "normal":
                res["skipped"] += 1
                continue
            k = ref.product_exponent(a, b, f)
            if k is None or not (eMin <= k < eMax):
                res["skipped"] += 1
                continue

            if version == "v1":
                cat, expect = ref.ieee_ref(a, b, f, "rz")
                if cat != "normal":
                    res["skipped"] += 1
                    continue
                res["tested"] += 1
                if len(set(hw[i])) != 1:
                    res["mode_diff"] += 1
                for bit, mode in ref.MODES:
                    if hw[i][bit] != expect:
                        res["bad"] += 1
                        if len(res["examples"]) < max_examples:
                            res["examples"].append(
                                example(f, a, b, f"{mode}->rtz", hw[i][bit], expect)
                            )
            else:
                for bit, mode in ref.MODES:
                    cat, expect = ref.ieee_ref(a, b, f, mode)
                    if cat != "normal":
                        continue
                    res["mode_tested"][mode] += 1
                    if hw[i][bit] != expect:
                        res["bad"] += 1
                        res["mode_bad"][mode] += 1
                        if len(res["examples"]) < max_examples:
                            res["examples"].append(
                                example(f, a, b, mode, hw[i][bit], expect)
                            )
        else:
            # V3: normal/subnormal operands, normal/subnormal/zero results.
            if ka not in ("normal", "subnormal") or kb not in ("normal", "subnormal"):
                res["skipped"] += 1
                continue
            for bit, mode in ref.MODES:
                cat, expect = ref.ieee_ref(a, b, f, mode)
                if cat not in ("normal", "subnormal", "zero"):
                    res["skipped"] += 1
                    continue
                res["cat_tested"][(cat, mode)] += 1
                if hw[i][bit] != expect:
                    res["bad"] += 1
                    res["cat_bad"][(cat, mode)] += 1
                    if len(res["examples"]) < max_examples:
                        res["examples"].append(
                            example(f, a, b, mode, hw[i][bit], expect)
                        )
    return res


def report(version, fmt_name, res):
    if version == "v1":
        ok = res["bad"] == 0 and res["mode_diff"] == 0
        print(
            f"[v1] {fmt_name:4s}: vectors={res['vectors']:,} "
            f"tested={res['tested']:,} skipped={res['skipped']:,} "
            f"bad={res['bad']} mode_invariant={'yes' if res['mode_diff'] == 0 else 'no'} "
            f"{'PASS' if ok else 'FAIL'}"
        )
    elif version == "v2":
        parts = " ".join(
            f"{mode.upper()}:{res['mode_bad'][mode]}/{res['mode_tested'][mode]}"
            for _, mode in ref.MODES
        )
        ok = res["bad"] == 0
        print(
            f"[v2] {fmt_name:4s}: vectors={res['vectors']:,} "
            f"skipped={res['skipped']:,} {parts} {'PASS' if ok else 'FAIL'}"
        )
    else:
        parts = []
        for cat in ("normal", "subnormal", "zero"):
            tested = sum(res["cat_tested"][(cat, mode)] for _, mode in ref.MODES)
            bad = sum(res["cat_bad"][(cat, mode)] for _, mode in ref.MODES)
            parts.append(f"{cat}:{bad}/{tested}")
        ok = res["bad"] == 0
        print(
            f"[v3] {fmt_name:4s}: vectors={res['vectors']:,} "
            f"skipped={res['skipped']:,} " + " ".join(parts) + f" {'PASS' if ok else 'FAIL'}"
        )
    for e in res["examples"]:
        print(f"    {e}")


# ---------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--version", choices=["all", "v1", "v2", "v3"], default="all")
    ap.add_argument(
        "--format", choices=["all"] + list(ref.FMTS), default="all"
    )
    ap.add_argument(
        "--random",
        type=int,
        default=15000,
        help="number of random normal pairs per format (default 15000)",
    )
    ap.add_argument("--seed", type=int, default=20261202)
    ap.add_argument("--max-examples", type=int, default=5)
    ap.add_argument(
        "--build",
        action="store_true",
        help="run `mill --no-daemon fpu.run` before testing",
    )
    args = ap.parse_args()

    if args.build:
        build_rtl()

    ref.model_selftest()
    print("reference model self-test: OK")

    versions = ["v1", "v2", "v3"] if args.version == "all" else [args.version]
    formats = list(ref.FMTS) if args.format == "all" else [args.format]
    rng = random.Random(args.seed)

    failures = 0
    for version in versions:
        for fmt_name in formats:
            f = ref.FMTS[fmt_name]
            vecs = (
                gen_normal(f, rng, args.random)
                if version in ("v1", "v2")
                else gen_v3(f, rng, args.random)
            )
            hw, work = run_dut(version, fmt_name, vecs)
            res = evaluate(version, fmt_name, vecs, hw, args.max_examples)
            report(version, fmt_name, res)
            if res["bad"] or (version == "v1" and res["mode_diff"]):
                failures += 1

    print(f"\nwork files: {WORK.relative_to(ROOT)}")
    if failures:
        print(f"FAIL: {failures} run(s) had mismatches")
        return 1
    print("PASS: all runs matched the IEEE-754 reference")
    return 0


if __name__ == "__main__":
    sys.exit(main())
