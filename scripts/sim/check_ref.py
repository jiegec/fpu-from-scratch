#!/usr/bin/env python3
"""Regression runner for all discovered FPU versions.

One vector generator and one evaluator are shared by all versions.

The generated SystemVerilog in generated/sv/<fmt>/ is simulated with Verilator
(or iverilog, scripts/sim/tb_fmul.sv) and compared bit-for-bit against the
exact reference model in fp_ref.py.

Examples:
    mill -i fpu.runMain fpu.FMul
    python3 scripts/sim/check_ref.py
    python3 scripts/sim/check_ref.py --version fmul.v3 --format fp16
    python3 scripts/sim/check_ref.py --build
    python3 scripts/sim/check_ref.py --version fadd.v1 --format fp32
    python3 scripts/sim/check_ref.py --version fmuladd.v1 --format fp16
    python3 scripts/sim/check_ref.py --version fdiv.v1 --format fp32
    python3 scripts/sim/check_ref.py --version fmuladd.v1 --format fp64
"""

import argparse
from array import array
import concurrent.futures
import glob
import multiprocessing
import os
import random
import shutil
import subprocess
import sys
import threading
from collections import Counter
from pathlib import Path

import fp_ref as ref

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TB = HERE / "tb_fmul.sv"
TB_MULTI = HERE / "tb_fdiv_multi.sv"
WORK = ROOT / "out" / "fmul_tests"
SIMULATOR = "iverilog"
RTL_DIR = None

sys.path.insert(0, str(HERE.parent))
from versions import (GENERATOR_COMMANDS, chisel_top, discover_versions,
                      family_info, root_family, split_version, supports_format,
                      version_key)


def choose_simulator(requested):
    if requested == "auto":
        return "verilator" if shutil.which("verilator") else "iverilog"
    return requested

# Per-version test domain.  "tb_modes" maps each reference rounding mode to the
# result slot produced by tb_fmul.sv (which always drives rm = 0..3).
def _profile(version):
    _, local = split_version(version)
    n = int(local[1:])
    full = n >= 4
    return dict(
        module=f"FMul{local.upper()}",
        tb_modes=[("rz", 1)] if n == 1 else
                 [(mode, bit) for bit, mode in ref.MODES],
        input_kinds=({"normal", "subnormal", "zero", "inf", "nan"}
                     if full else
                     {"normal", "subnormal"} if n == 3 else {"normal"}),
        output_cats=({"normal", "subnormal", "zero", "inf", "nan",
                      "overflow"} if full else
                     {"normal", "subnormal", "zero"} if n == 3 else
                     {"normal"}),
        normal_only=n <= 2,
        mode_invariant=n == 1,
        rtz_only=n == 1,
        subnormal_vectors=n >= 3,
        special_vectors=full,
        full_domain=full,
        canonical_nan=full,
        check_flags=n >= 5,
        op="fmul",
        positive_normal=False,
        operands=2,
    )


def _external_profile(version):
    """Profiles for emitted foreign implementations (fudian/hardfloat)."""
    return dict(
        module="",
        tb_modes=[(mode, bit) for bit, mode in ref.MODES],
        input_kinds={"normal", "subnormal", "zero", "inf", "nan"},
        output_cats={"normal", "subnormal", "zero", "inf", "nan", "overflow"},
        normal_only=False,
        mode_invariant=False,
        rtz_only=False,
        subnormal_vectors=True,
        special_vectors=True,
        full_domain=True,
        canonical_nan=True,
        check_flags=True,
        op="fmul",
        positive_normal=False,
        operands=2,
    )


_DISCOVERED = discover_versions(
    include_fudian=True, include_hardfloat=True, include_cvfpu=True)


def _fadd_profile(version):
    # FAddV1 is RTZ-only; V2+ support all five rounding modes.
    _, local = split_version(version)
    n = int(local[1:])
    return dict(
        module=f"FAdd{local.upper()}",
        tb_modes=([("rz", 1)] if n == 1 else
                  [(mode, bit) for bit, mode in ref.MODES]),
        input_kinds=({"normal", "subnormal", "zero", "inf", "nan"}
                     if n >= 4 else
                     {"normal", "subnormal"} if n >= 3 else {"normal"}),
        output_cats=({"normal", "subnormal", "zero", "inf", "nan",
                      "overflow"} if n >= 4 else
                     {"normal", "subnormal", "zero"} if n >= 3 else
                     {"normal"}),
        normal_only=False,
        mode_invariant=n == 1,
        rtz_only=n == 1,
        subnormal_vectors=n >= 3,
        special_vectors=n >= 4,
        full_domain=n >= 4,
        canonical_nan=n >= 4,
        check_flags=n >= 5,
        op="fadd",
        positive_normal=n <= 2,
        operands=2,
    )


def _external_add_profile(version):
    return dict(
        module="",
        tb_modes=[(mode, bit) for bit, mode in ref.MODES],
        input_kinds={"normal", "subnormal", "zero", "inf", "nan"},
        output_cats={"normal", "subnormal", "zero", "inf", "nan", "overflow"},
        normal_only=False,
        mode_invariant=False,
        rtz_only=False,
        subnormal_vectors=True,
        special_vectors=True,
        full_domain=True,
        canonical_nan=True,
        check_flags=False,
        op="fadd",
        positive_normal=False,
        operands=2,
    )


def _fmuladd_profile(version):
    _, local = split_version(version)
    n = int(local[1:])
    return dict(
        module=f"FMulAdd{local.upper()}",
        tb_modes=[(mode, bit) for bit, mode in ref.MODES],
        input_kinds={"normal", "subnormal", "zero", "inf", "nan"},
        output_cats={"normal", "subnormal", "zero", "inf", "nan", "overflow"},
        normal_only=False,
        mode_invariant=False,
        rtz_only=False,
        subnormal_vectors=True,
        special_vectors=True,
        full_domain=True,
        canonical_nan=True,
        check_flags=n >= 1,
        op="fmuladd",
        positive_normal=False,
        operands=3,
    )


def _fdiv_profile(version):
    family, local = split_version(version)
    multi_cycle = family == "fdiv.multicycle"
    n = 8 if multi_cycle else int(local[1:])
    full = n >= 4
    return dict(
        module=chisel_top(version),
        tb_modes=([("rz", 1)] if n == 1 else
                  [(mode, bit) for bit, mode in ref.MODES]),
        input_kinds=({"normal", "subnormal", "zero", "inf", "nan"}
                     if full else
                     {"normal", "subnormal"} if n >= 3 else {"normal"}),
        output_cats=({"normal", "subnormal", "zero", "inf", "nan",
                      "overflow"} if full else
                     {"normal", "subnormal", "zero"} if n >= 3 else
                     {"normal"}),
        normal_only=n <= 2,
        mode_invariant=n == 1,
        rtz_only=n == 1,
        subnormal_vectors=n >= 3,
        special_vectors=n >= 4,
        full_domain=full,
        canonical_nan=n >= 4,
        check_flags=n >= 5,
        multi_cycle=multi_cycle,
        op="fdiv",
        positive_normal=n == 1,
        operands=2,
    )


MUL_VERSIONS = {
    v: (_profile(v) if split_version(v)[1].startswith("v")
        else _external_profile(v))
    for v in _DISCOVERED if split_version(v)[0] == "fmul"
}
FADD_VERSIONS = {
    v: (_fadd_profile(v) if split_version(v)[1].startswith("v")
        else _external_add_profile(v))
    for v in _DISCOVERED if split_version(v)[0] == "fadd"
}
FMULADD_VERSIONS = {
    v: _fmuladd_profile(v) for v in _DISCOVERED
    if split_version(v)[0] == "fmuladd"
}
FDIV_VERSIONS = {
    v: _fdiv_profile(v) for v in _DISCOVERED
    if root_family(split_version(v)[0]) == "fdiv"
}
VERSIONS = {
    **MUL_VERSIONS, **FADD_VERSIONS, **FMULADD_VERSIONS, **FDIV_VERSIONS
}

# Operations whose exception flags are compared by the reference runner.
FLAG_CHECK_OPS = {"fadd", "fmuladd", "fdiv"}


# ---------------------------------------------------------------------------
# Vector generation (shared by all versions)
# ---------------------------------------------------------------------------
def add_signed(vecs, f, a, b):
    """Append all four sign combinations of an unsigned (a, b) pair."""
    sb = 1 << (f["width"] - 1)
    for sa in (0, 1):
        for sb2 in (0, 1):
            vecs.append((a | (sa * sb), b | (sb2 * sb)))


def mantissa_patterns(m):
    mask = (1 << m) - 1
    pats = {
        0,
        1,
        2,
        3,
        mask,
        mask - 1,
        mask - 2,
        1 << (m - 1),
        1 << (m - 2),
        int("01" * ((m + 1) // 2), 2) & mask,
        int("10" * ((m + 1) // 2), 2) & mask,
    }
    for k in range(0, m, max(1, m // 4)):
        pats.add(1 << k)
    return sorted(pats)


def gen_common(f, rng, n_random):
    """Normal operands: exponent/mantissa corners, patterns, random pairs and
    directed rounding boundaries."""
    m, bias = f["mBits"], f["bias"]
    maxe = (1 << f["eBits"]) - 1
    maxn = maxe - 1  # largest normal exponent field
    vecs = []

    def enc(sign, exp, man):
        return ref.encode(sign, exp, man, f)

    # exponent corner sweep with corner mantissas
    corners = [0, 1, (1 << m) - 1, 1 << (m - 1)]
    exps = sorted({1, 2, max(1, bias - 1), bias, bias + 1, maxn - 1, maxn})
    for ea in exps:
        for eb in exps:
            for ma in corners:
                for mb in corners:
                    add_signed(vecs, f, enc(0, ea, ma), enc(0, eb, mb))

    # mantissa pattern sweep at a few representative exponents
    pats = mantissa_patterns(m)
    for ea in (1, bias - 1, bias, maxn):
        for eb in (1, bias - 1, bias, maxn):
            for ma in pats:
                for mb in pats:
                    add_signed(vecs, f, enc(0, ea, ma), enc(0, eb, mb))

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

    # directed normal cases
    one = enc(0, bias, 0)
    one_ulp = enc(0, bias, 1)
    half = enc(0, bias, 1 << (m - 1))
    just_below_two = enc(0, bias, (1 << m) - 2)
    just_below_one = enc(0, bias - 1, (1 << m) - 1)
    maxf = enc(0, maxn, (1 << m) - 1)
    min_norm = enc(0, 1, 0)
    two = enc(0, bias + 1, 0)
    tie_b = enc(0, bias, 3)  # 1 + 3*2^-m
    sticky_b = enc(0, bias - 1, (1 << m) - 1)

    cases = [
        (one, one),
        (one, one_ulp),
        (half, half),
        (half, one_ulp),
        (half, tie_b),  # exact tie
        (just_below_two, one_ulp),  # rounding carry across a binade
        (one, just_below_one),
        (maxf, one),
        (maxf, two),  # overflow (skipped by V1/V2/V3)
        (min_norm, one),
        (min_norm, one_ulp),
        (enc(0, 1, (1 << m) - 1), sticky_b),  # sticky bit
    ]

    # ties / carries / sticky at several binades
    for e in (1, 2, bias - 1, bias, maxn - 1, maxn):
        cases.append((enc(0, e, 1 << (m - 1)), tie_b))
        cases.append((enc(0, e, (1 << m) - 2), one_ulp))
        cases.append((enc(0, e, (1 << m) - 1), sticky_b))

    for a, b in cases:
        add_signed(vecs, f, a, b)
    return vecs


def gen_subnormal(f, rng):
    """V3 extras: subnormal operands and subnormal/zero results."""
    m, bias = f["mBits"], f["bias"]
    maxe = (1 << f["eBits"]) - 1
    maxn = maxe - 1
    vecs = []

    def enc(sign, exp, man):
        return ref.encode(sign, exp, man, f)

    # exhaustive subnormal mantissas for 16-bit formats / tf32; sampled for fp32
    if m <= 10:
        subm = list(range(1, 1 << m))
    else:
        subm = sorted(
            {1, 2, 3, (1 << m) - 1, (1 << m) - 2}
            | {1 << i for i in range(m)}
            | {rng.randrange(1, 1 << m) for _ in range(300)}
        )

    # normal partners: exponents around the normal/subnormal boundary and max
    partners = []
    for e in (1, 2, bias - 1, bias, bias + 1, maxn):
        for man in (0, 1, (1 << m) - 1):
            partners.append(enc(0, e, man))
    partners += [
        enc(0, rng.randrange(1, maxe), rng.getrandbits(m))
        for _ in range(8)
    ]

    # subnormal x normal, both orders and all sign combinations
    for sman in subm:
        s = enc(0, 0, sman)
        for p in partners:
            add_signed(vecs, f, s, p)
            add_signed(vecs, f, p, s)

    # subnormal x subnormal samples (extreme underflow / zero results)
    for _ in range(200):
        ma = subm[rng.randrange(len(subm))]
        mb = subm[rng.randrange(len(subm))]
        add_signed(vecs, f, enc(0, 0, ma), enc(0, 0, mb))

    # directed subnormal / boundary cases
    one = enc(0, bias, 0)
    one_ulp = enc(0, bias, 1)
    one_tie = enc(0, bias, 3)  # 1 + 3*2^-m
    half = enc(0, bias, 1 << (m - 1))
    quarter = enc(0, bias, 1 << (m - 2))
    three_quarters = enc(0, bias, 3 << (m - 2))
    just_below_one = enc(0, bias - 1, (1 << m) - 1)
    maxf = enc(0, maxn, (1 << m) - 1)
    two = enc(0, bias + 1, 0)
    min_norm = enc(0, 1, 0)
    min_sub = enc(0, 0, 1)
    two_sub = enc(0, 0, 2)
    max_sub = enc(0, 0, (1 << m) - 1)
    eighth = enc(0, bias - 3, 0)

    cases = [
        (min_sub, one),  # exact subnormal
        (min_sub, two),
        (min_sub, half),  # 1.5 quantum -> tie in subnormal grid
        (min_sub, quarter),  # 1.25 quantum
        (min_sub, three_quarters),  # 1.75 quantum
        (min_sub, one_ulp),  # tiny sticky bit
        (min_sub, one_tie),
        (min_sub, min_norm),  # normal result near 2^eMin
        (min_sub, maxf),
        (min_sub, just_below_one),
        (min_sub, min_sub),  # zero
        (min_sub, max_sub),
        (two_sub, half),  # 2.5 quantum -> tie to even
        (two_sub, one_ulp),
        (max_sub, half),  # subnormal / normal boundary
        (max_sub, quarter),
        (max_sub, eighth),  # right shift with a non-zero fraction
        (min_norm, quarter),
        (max_sub, one),
        (max_sub, two),
        (max_sub, max_sub),  # zero
        (min_norm, just_below_one),  # exact subnormal, rounds to min normal
        (min_norm, half),
        (min_norm, min_norm),  # zero for RNE/RTZ/RDN; min subnormal for RUP
        (min_norm, min_sub),
        (min_norm, two),
        (min_sub, two_sub),  # extreme underflow, rightShift > mBits
        (maxf, two),  # overflow (skipped)
    ]

    # Output-subnormal GRS coverage.
    # min_sub * 2^k has rightShift = mBits - k, so k = 0..mBits covers
    # rightShift = mBits..0, including 1, 2, 3 and 4.
    for k in range(m + 1):
        cases.append((min_sub, enc(0, bias + k, 0)))

    # A few larger exponents, giving normal results near 2^eMin.
    for k in (bias - 1, bias, bias + 1, maxn - bias):
        e = bias + k
        if 1 <= e <= maxn:
            cases.append((min_sub, enc(0, e, 0)))

    # min_sub * subnormal(2^j) gives rightShift > mBits; the j = 0 / j = m-1
    # points are the smallest and largest subnormal multipliers.
    for j in range(m):
        cases.append((min_sub, enc(0, 0, 1 << j)))

    for a, b in cases:
        add_signed(vecs, f, a, b)
    return vecs


def gen_special(f):
    """Zero, infinity, NaN, and normal/subnormal corner values, all pairs."""
    m, bias = f["mBits"], f["bias"]
    maxe = (1 << f["eBits"]) - 1
    maxn = maxe - 1

    def enc(sign, exp, man):
        return ref.encode(sign, exp, man, f)

    vals = [
        enc(0, 0, 0),  # zero
        enc(0, maxe, 0),  # infinity
        ref.nan_bits(f),  # canonical qNaN
        enc(0, maxe, 1),  # signaling NaN
        enc(0, 1, 0),  # min normal
        enc(0, maxn, (1 << m) - 1),  # max normal
        enc(0, 0, 1),  # min subnormal
        enc(0, 0, (1 << m) - 1),  # max subnormal
        enc(0, bias, 0),  # 1.0
        enc(0, bias, 1),  # 1 + ulp
    ]
    vecs = []
    for a in vals:
        for b in vals:
            add_signed(vecs, f, a, b)
    return vecs


def gen_fdiv(profile, f, rng, n_random):
    """Division vectors: normal corners plus optional operand/output domains."""
    m, bias = f["mBits"], f["bias"]
    vecs = gen_common(f, rng, n_random)
    if profile["subnormal_vectors"]:
        vecs.extend(gen_subnormal(f, rng))
    if profile["special_vectors"]:
        vecs.extend(gen_special(f))

    def enc(sign, exp, man):
        return ref.encode(sign, exp, man, f)

    # Directed quotients with repeating binary expansions, exact quotients,
    # and rounding boundaries at several binades.
    one = enc(0, bias, 0)
    one_ulp = enc(0, bias, 1)
    one_tie = enc(0, bias, 3)
    just_below_two = enc(0, bias, (1 << m) - 2)
    just_below_one = enc(0, bias - 1, (1 << m) - 1)
    maxf = enc(0, (1 << f["eBits"]) - 2, (1 << m) - 1)
    min_norm = enc(0, 1, 0)
    min_sub = enc(0, 0, 1)
    max_sub = enc(0, 0, (1 << m) - 1)
    cases = [
        (one, one_ulp),
        (one_ulp, one),
        (one, one_tie),
        (one_tie, one),
        (one_ulp, one_tie),
        (one_tie, one_ulp),
        (just_below_two, one_tie),
        (just_below_one, one_ulp),
        (maxf, one_ulp),
        (one_ulp, maxf),
        (min_norm, one_ulp),
        (min_norm, just_below_one),
        (min_sub, one),
        (min_sub, just_below_two),
        (max_sub, one),
        (max_sub, min_norm),
        (max_sub, min_sub),
        (min_norm, max_sub),
    ]
    for a, b in cases:
        add_signed(vecs, f, a, b)
    return vecs


def gen_fma(f, rng, n_random):
    """Full-domain FMA vectors, including cancellation and single rounding."""
    m, bias = f["mBits"], f["bias"]
    maxe = (1 << f["eBits"]) - 1
    maxn = maxe - 1
    signmask = 1 << (f["width"] - 1)

    def enc(sign, exp, man):
        return ref.encode(sign, exp, man, f)

    def flip(raw):
        return raw ^ signmask

    qnan = ref.nan_bits(f)
    # A low mantissa bit is non-zero and below the quiet bit for all formats.
    snan = enc(0, maxe, 1)

    finite_core = [
        enc(0, 0, 0),
        enc(0, 1, 0),
        enc(0, maxn, (1 << m) - 1),
        enc(0, 0, 1),
        enc(0, 0, (1 << m) - 1),
        enc(0, bias, 0),
        enc(0, bias, 1),
        enc(0, bias - 1, (1 << m) - 1),
    ]
    specials = []
    for raw in finite_core:
        specials.extend((raw, flip(raw)))
    specials.extend((
        enc(0, maxe, 0),
        enc(1, maxe, 0),
        qnan,
        flip(qnan),
        snan,
    ))
    c_specials = [
        enc(0, 0, 0),
        enc(1, 0, 0),
        enc(0, maxe, 0),
        qnan,
        enc(0, bias, 0),
        enc(1, bias, 0),
        enc(0, 0, 1),
        enc(0, 0, (1 << m) - 1),
    ]
    vecs = []
    for a in specials:
        for b in specials:
            for c in c_specials:
                vecs.append((a, b, c))

    # Cancellation cases: use c = -(a * b rounded to nearest) so the FMA
    # exposes the residual that a separate multiply and add would discard.
    pats = mantissa_patterns(m)
    near = []
    for e in sorted({1, bias - 1, bias, maxn}):
        for man in pats:
            near.append(enc(0, e, man))
    for a in near:
        va = ref.finite_me(a, f)
        for b in near:
            vb = ref.finite_me(b, f)
            M = va[0] * vb[0]
            E = va[1] + vb[1]
            _, mag = ref.round_mag(M, E, f, "rne", 0)
            product = mag << f["pad"]
            c = flip(product)
            vecs.append((a, b, c))
            vecs.append((flip(a), flip(b), flip(c)))

    # Random full-width triples exercise every input class and the single
    # rounding path without relying on the corner sweeps.
    for _ in range(n_random):
        vecs.append((
            rng.getrandbits(f["width"]),
            rng.getrandbits(f["width"]),
            rng.getrandbits(f["width"]),
        ))
    return vecs


def gen_vectors(version, f, rng, n_random):
    profile = VERSIONS[version]
    if profile.get("op") == "fmuladd":
        vecs = gen_fma(f, rng, n_random)
    elif profile.get("op") == "fdiv":
        vecs = gen_fdiv(profile, f, rng, n_random)
    else:
        vecs = gen_common(f, rng, n_random)
        if profile["subnormal_vectors"]:
            vecs.extend(gen_subnormal(f, rng))
        if profile["special_vectors"]:
            vecs.extend(gen_special(f))
    # remove duplicates while keeping order
    return list(dict.fromkeys(vecs))


# ---------------------------------------------------------------------------
# Simulation
# ---------------------------------------------------------------------------
def build_rtl():
    if shutil.which("mill") is None:
        raise SystemExit("mill not found; build the RTL manually")
    for cmd in GENERATOR_COMMANDS:
        print("building:", " ".join(cmd))
        cp = subprocess.run(cmd, cwd=ROOT)
        if cp.returncode != 0:
            raise SystemExit("RTL build failed")


BUILD_LOCKS = {}


def run_dut_verilator(
    module, duts, work, width, vecs, rm_start=0, rm_count=5, data=None,
    show_flags=False, tininess=1, incdirs=(), multi_cycle=False
):
    """Fast combinational simulation via Verilator."""
    if shutil.which("verilator") is None:
        raise SystemExit("verilator not found")
    if width > 64:
        raise SystemExit(f"verilator testbench does not support width {width}")
    work.mkdir(parents=True, exist_ok=True)
    data = work if data is None else data
    data.mkdir(parents=True, exist_ok=True)
    operands = len(vecs[0])
    typecode = "I" if width <= 32 else "Q"
    cpp_type = "uint32_t" if width <= 32 else "uint64_t"
    vals = array(typecode)
    for vec in vecs:
        vals.extend(vec)
    with open(data / "vec.bin", "wb") as fh:
        vals.tofile(fh)

    cpp = work / "sim.cpp"
    tmpl_path = HERE / (
        "verilator_multicycle_tb.cpp.in"
        if multi_cycle
        else "verilator_tb.cpp.in"
    )
    tmpl = tmpl_path.read_text()
    cpp_text = (
        tmpl.replace("@MODULE@", module)
        .replace("@OPERANDS@", str(operands))
        .replace("@TYPE@", cpp_type)
    )
    obj = work / "obj_dir"
    exe = obj / "sim"
    with BUILD_LOCKS.setdefault(str(work), threading.Lock()):
        if not cpp.exists() or cpp.read_text() != cpp_text:
            cpp.write_text(cpp_text)
        inputs = [cpp, tmpl_path, *duts]
        stale = not exe.exists() or any(
            exe.stat().st_mtime < p.stat().st_mtime for p in inputs
        )
        if stale:
            cmd = [
                "verilator", "--cc", "--exe", "--build", "--top-module", module,
                "-Mdir", str(obj), "-o", "sim", str(cpp),
                *[f"-I{d}" for d in incdirs],
                *[str(d) for d in duts],
                "-CFLAGS", "-O3", "-Wno-fatal",
            ]
            cp = subprocess.run(cmd, cwd=data, text=True, capture_output=True)
            if cp.returncode != 0:
                print(cp.stdout)
                print(cp.stderr)
                raise SystemExit(f"verilator failed for {module}/{width}")
    sp = subprocess.run(
        [str(exe), str(rm_start), str(rm_count),
         str(data / "vec.bin"), str(data / "res.bin"),
         "1" if show_flags else "0", str(tininess), str(operands)],
        cwd=data, text=True, capture_output=True
    )
    if sp.returncode != 0:
        print(sp.stdout)
        print(sp.stderr)
        raise SystemExit(f"verilator sim failed for {module}/{width}")
    result = array(typecode)
    stride = 2 if show_flags else 1
    want = rm_count * stride * len(vecs)
    with open(data / "res.bin", "rb") as fh:
        try:
            result.fromfile(fh, want)
        except EOFError:
            pass
    if len(result) != want:
        raise SystemExit(
            f"{module}/{width}: got {len(result)} results for {len(vecs)} vectors"
        )
    return [
        result[rm_count * stride * i : rm_count * stride * (i + 1)].tolist()
        for i in range(len(vecs))
    ]


def run_dut(version, fmt_name, vecs, rm_start=0, rm_count=5, data_tag=None,
            show_flags=False, tininess=1):
    f = ref.FMTS[fmt_name]
    if SIMULATOR == "verilator":
        if shutil.which("verilator") is None:
            raise SystemExit("verilator not found")
    elif shutil.which("iverilog") is None:
        raise SystemExit("iverilog not found (install Icarus Verilog)")

    family, local = split_version(version)
    if RTL_DIR:
        if local in ("fudian", "hardfloat"):
            prefix = ("Fudian" if local == "fudian" else "Hardfloat")
            module = f"{prefix}{family_info(family)['module_prefix']}_{fmt_name}"
        elif local == "cvfpu":
            module = f"Cvfpu{family_info(family)['module_prefix']}_{fmt_name}"
        else:
            module = VERSIONS[version]["module"] or chisel_top(version)
        rtl_root = Path(RTL_DIR).resolve()
        dut = rtl_root / fmt_name / f"{module}.sv"
        if not dut.exists():
            raise SystemExit(f"missing {dut}")
        duts = [dut]
        incdirs = ()
    elif local in ("fudian", "hardfloat"):
        prefix = ("Fudian" if local == "fudian" else "Hardfloat")
        module = f"{prefix}{family_info(family)['module_prefix']}_{fmt_name}"
        op_dir = family_info(family)["sv_subdir"]
        ext_dir = (ROOT / "third_party" / local / "generated" / "sv"
                   / op_dir / fmt_name)
        duts = sorted(Path(p) for p in glob.glob(str(ext_dir / "*.sv")))
        incdirs = ()
        if not duts:
            raise SystemExit(
                f"missing {ext_dir}/*.sv\n"
                f"run `mill --no-daemon emit.run` in third_party/{local}"
            )
    elif local == "cvfpu":
        module = f"Cvfpu{family_info(family)['module_prefix']}_{fmt_name}"
        # The cvfpu filelist also gives the compile order for its packages.
        flist = ROOT / "third_party" / "cvfpu" / "filelist.f"
        duts = [ROOT / p.strip() for p in flist.read_text().splitlines()
                if p.strip() and not p.strip().startswith("#")]
        incdirs = (ROOT / "third_party" / "cvfpu" / "cvfpu" /
                   "src" / "common_cells" / "include",)
        if not all(p.is_file() for p in duts):
            raise SystemExit(f"missing CVFPU sources from {flist}")
    else:
        module = VERSIONS[version]["module"]
        rtl_root = (Path(RTL_DIR).resolve() if RTL_DIR
                    else ROOT / "generated" / "sv")
        dut = rtl_root / fmt_name / f"{module}.sv"
        if not dut.exists():
            build_cmd = family_info(family)["build_main"]
            raise SystemExit(
                f"missing {dut}\nrun `mill -i fpu.runMain {build_cmd}` or pass --build"
            )
        duts = [dut]
        incdirs = ()

    work = WORK / version / fmt_name
    data = work if data_tag is None else work / data_tag
    profile = VERSIONS[version]
    multi_cycle = bool(profile.get("multi_cycle", False))
    if SIMULATOR == "verilator":
        return run_dut_verilator(
            module, duts, work, f["width"], vecs, rm_start, rm_count, data,
            show_flags, tininess, incdirs, multi_cycle
        )
    data.mkdir(parents=True, exist_ok=True)
    hexw = f["width"] // 4
    with open(data / "vec.hex", "w") as fh:
        for vec in vecs:
            fh.write(" ".join(f"{x:0{hexw}x}" for x in vec) + "\n")

    exe = data / "sim"
    cmd = [
        "iverilog",
        "-g2012",
        f"-DDUT_MODULE={module}",
        f"-DWIDTH={f['width']}",
    ]
    if len(vecs[0]) == 3:
        cmd.append("-DOPERANDS3")
    cmd += [
        "-o", str(exe), str(TB_MULTI if multi_cycle else TB),
        *[f"-I{d}" for d in incdirs],
        *[str(d) for d in duts],
    ]
    cp = subprocess.run(cmd, cwd=data, text=True, capture_output=True)
    if cp.returncode != 0:
        print(cp.stdout)
        print(cp.stderr)
        raise SystemExit(f"iverilog failed for {version}/{fmt_name}")

    sp = subprocess.run(["vvp", str(exe)], cwd=data, text=True, capture_output=True)
    if sp.returncode != 0:
        print(sp.stdout)
        print(sp.stderr)
        raise SystemExit(f"simulation failed for {version}/{fmt_name}")

    result = [int(x, 16) for x in (data / "res.hex").read_text().split()]
    if len(result) != 5 * len(vecs):
        raise SystemExit(
            f"{version}/{fmt_name}: got {len(result)} results for {len(vecs)} vectors"
        )
    return [result[5 * i : 5 * i + 5] for i in range(len(vecs))]


# ---------------------------------------------------------------------------
# Evaluation (shared by all versions)
# ---------------------------------------------------------------------------
def evaluate(profile, f, vecs, hw, max_examples):
    eMin = 1 - f["bias"]
    eMax = (1 << f["eBits"]) - 2 - f["bias"]
    res = dict(
        vectors=len(vecs),
        tested=0,
        skipped_vec=0,
        skipped_cmp=0,
        bad=0,
        mode_diff=0,
        examples=[],
        per=Counter(),
        per_bad=Counter(),
        flag_bad=0,
        flags_checked=False,
    )

    modes = [mode for mode, _ in profile["tb_modes"]]
    compare_flags = (profile.get("op") in FLAG_CHECK_OPS
                     and profile.get("check_flags", False)
                     and SIMULATOR == "verilator")
    stride = 2 if compare_flags else 1
    res["flags_checked"] = compare_flags
    op = profile.get("op")
    for i, vec in enumerate(vecs):
        kinds = [ref.classify(x, f)[0] for x in vec]
        if any(kind not in profile["input_kinds"] for kind in kinds):
            res["skipped_vec"] += 1
            continue

        if profile.get("positive_normal") and any(
            kind != "normal" or (x >> (f["width"] - 1))
            for kind, x in zip(kinds, vec)
        ):
            res["skipped_vec"] += 1
            continue

        if op == "fadd":
            refs = ref.ieee_add_modes(vec[0], vec[1], f, modes)
        elif op == "fmuladd":
            refs = ref.ieee_fma_modes(vec[0], vec[1], vec[2], f, modes)
        elif op == "fdiv":
            if profile["normal_only"]:
                k = ref.quotient_exponent(vec[0], vec[1], f)
                if k is None or not (eMin <= k <= eMax):
                    res["skipped_vec"] += 1
                    continue
            refs = ref.ieee_div_modes(vec[0], vec[1], f, modes)
        else:
            if profile["normal_only"]:
                k = ref.product_exponent(vec[0], vec[1], f)
                if k is None or not (eMin <= k < eMax):
                    res["skipped_vec"] += 1
                    continue
            refs = ref.ieee_ref_modes(vec[0], vec[1], f, modes)

        result_slots = {
            hw[i][slot * stride] for slot in range(len(hw[i]) // stride)
        }
        if profile["mode_invariant"] and len(result_slots) != 1:
            res["mode_diff"] += 1
        for (mode, bit), (cat, expect) in zip(profile["tb_modes"], refs):
            if cat not in profile["output_cats"]:
                res["skipped_cmp"] += 1
                continue
            res["tested"] += 1
            res["per"][(cat, mode)] += 1
            got = hw[i][bit * stride]
            if got != expect:
                res["bad"] += 1
                res["per_bad"][(cat, mode)] += 1
                if len(res["examples"]) < max_examples:
                    w = f["width"] // 4
                    prefix = " ".join(
                        f"{name}=0x{x:0{w}x}"
                        for name, x in zip(("a", "b", "c"), vec)
                    )
                    res["examples"].append(
                        f"{prefix} {mode}: "
                        f"dut=0x{got:0{w}x} ref=0x{expect:0{w}x} "
                        f"({ref.raw_to_float(got, f):+.8g} vs "
                        f"{ref.raw_to_float(expect, f):+.8g})"
                    )
            if compare_flags:
                if op == "fadd":
                    inv, ov, un, ix = ref.add_flags(
                        vec[0], vec[1], f, mode
                    )
                    exp_flags = (
                        (int(inv) << 4) | (int(ov) << 2)
                        | (int(un) << 1) | int(ix)
                    )
                elif op == "fmuladd":
                    inv, ov, un, ix = ref.fma_flags(
                        vec[0], vec[1], vec[2], f, mode
                    )
                    exp_flags = (
                        (int(inv) << 4) | (int(ov) << 2)
                        | (int(un) << 1) | int(ix)
                    )
                else:
                    inv, dz, ov, un, ix = ref.div_flags(
                        vec[0], vec[1], f, mode
                    )
                    exp_flags = (
                        (int(inv) << 4) | (int(dz) << 3) | (int(ov) << 2)
                        | (int(un) << 1) | int(ix)
                    )
                got_flags = hw[i][bit * stride + 1]
                if got_flags != exp_flags:
                    res["flag_bad"] += 1
                    if len(res["examples"]) < max_examples:
                        w = f["width"] // 4
                        prefix = " ".join(
                            f"{name}=0x{x:0{w}x}"
                            for name, x in zip(("a", "b", "c"), vec)
                        )
                        res["examples"].append(
                            f"flags {prefix} {mode}: "
                            f"dut=0x{got_flags:02x} ref=0x{exp_flags:02x}"
                        )
    return res


def report(version, fmt_name, res):
    skipped = res["skipped_vec"] + res["skipped_cmp"]
    profile = VERSIONS[version]
    if profile["rtz_only"]:
        ok = res["bad"] == 0 and res["mode_diff"] == 0
        print(
            f"[{version}] {fmt_name:4s}: vectors={res['vectors']:,} "
            f"tested={res['tested']:,} skipped={skipped:,} "
            f"bad={res['bad']} mode_invariant="
            f"{'yes' if res['mode_diff'] == 0 else 'no'} "
            f"{'PASS' if ok else 'FAIL'}"
        )
    elif profile["normal_only"]:
        parts = " ".join(
            f"{mode.upper()}:{res['per_bad'][('normal', mode)]}"
            f"/{res['per'][('normal', mode)]}"
            for _, mode in ref.MODES
        )
        ok = res["bad"] == 0
        print(
            f"[{version}] {fmt_name:4s}: vectors={res['vectors']:,} "
            f"skipped={skipped:,} {parts} {'PASS' if ok else 'FAIL'}"
        )
    else:
        cats = ["normal", "subnormal", "zero"]
        if profile["full_domain"]:
            cats += ["inf", "nan", "overflow"]
        parts = []
        for cat in cats:
            tested = sum(res["per"][(cat, mode)] for _, mode in ref.MODES)
            bad = sum(res["per_bad"][(cat, mode)] for _, mode in ref.MODES)
            parts.append(f"{cat}:{bad}/{tested}")
        if res["flags_checked"]:
            parts.append(f"flags:{res['flag_bad']}")
        ok = res["bad"] == 0 and res["flag_bad"] == 0
        print(
            f"[{version}] {fmt_name:4s}: vectors={res['vectors']:,} "
            f"skipped={skipped:,} " + " ".join(parts) + f" {'PASS' if ok else 'FAIL'}"
        )
    for e in res["examples"]:
        print(f"    {e}")


# ---------------------------------------------------------------------------
def run_one_job(job):
    idx, version, fmt_name, seed, n_random, max_examples = job
    f = ref.FMTS[fmt_name]
    rng = random.Random(seed + idx * 1000003)
    vecs = gen_vectors(version, f, rng, n_random)
    profile = VERSIONS[version]
    show_flags = (
        profile.get("check_flags", False)
        and profile.get("op") in FLAG_CHECK_OPS
        and SIMULATOR == "verilator"
    )
    hw = run_dut(version, fmt_name, vecs, show_flags=show_flags)
    res = evaluate(profile, f, vecs, hw, max_examples)
    return version, fmt_name, res


# ---------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    all_versions = sorted(VERSIONS, key=version_key)
    ap.add_argument("--version", default="all",
                    help="version name, e.g. fmul.v1 or fadd.v1 (default: all)")
    ap.add_argument("--format", choices=["all"] + list(ref.FMTS), default="all")
    ap.add_argument(
        "--random",
        type=int,
        default=15000,
        help="number of random normal pairs per format (default 15000)",
    )
    ap.add_argument("--seed", type=int, default=20261202)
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
    ap.add_argument(
        "--rtl-dir",
        default=None,
        help="override generated/sv root (for post-synthesis netlists)",
    )
    ap.add_argument(
        "--build",
        action="store_true",
        help="build the selected RTL family before testing",
    )
    args = ap.parse_args()

    if args.version != "all" and "." not in args.version:
        ap.error("--version must be canonical, e.g. fmul.v1 or fadd.v1")

    if args.build:
        build_rtl()

    global SIMULATOR, RTL_DIR
    RTL_DIR = args.rtl_dir
    if args.version != "all" and args.version not in VERSIONS:
        ap.error(f"unknown version: {args.version}")
    SIMULATOR = choose_simulator(args.sim)
    print(f"simulator: {SIMULATOR}")
    ref.model_selftest()
    print("reference model self-test: OK")

    versions = list(VERSIONS) if args.version == "all" else [args.version]
    formats = list(ref.FMTS) if args.format == "all" else [args.format]

    jobs = []
    for vi, version in enumerate(versions):
        for fi, fmt_name in enumerate(formats):
            if not supports_format(version, fmt_name):
                continue
            jobs.append(
                (vi * len(formats) + fi, version, fmt_name,
                 args.seed, args.random, args.max_examples)
            )

    if args.jobs <= 1:
        results = [run_one_job(job) for job in jobs]
    else:
        ctx = multiprocessing.get_context("fork")
        with concurrent.futures.ProcessPoolExecutor(
            max_workers=args.jobs, mp_context=ctx
        ) as pool:
            results = list(pool.map(run_one_job, jobs))

    failures = 0
    for version, fmt_name, res in results:
        report(version, fmt_name, res)
        if res["bad"] or res["mode_diff"] or res["flag_bad"]:
            failures += 1

    print(f"\nwork files: {WORK.relative_to(ROOT)}")
    if failures:
        print(f"FAIL: {failures} run(s) had mismatches")
        return 1
    print("PASS: all runs matched the IEEE-754 reference")
    return 0


if __name__ == "__main__":
    sys.exit(main())
