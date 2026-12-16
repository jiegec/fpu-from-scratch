#!/usr/bin/env python3
"""Formal checks for discovered FMul/FAdd/FMulAdd/FDiv versions.

For every selected version/format:
  1. Yosys lowers the generated SystemVerilog to SMT-LIB bit-vectors.
  2. A query is appended that compares io_res with `fp.mul` (FMul),
     `fp.add` (FAdd), `fp.fma` (FMulAdd), or `fp.div` (FDiv) from SMT-LIB's
     FloatingPoint theory.
  3. Z3 or Bitwuzla checks the negation; `unsat` means the property holds.

Bitwuzla uses FP equality instead of Z3's non-standard fp.to_ieee_bv.  It is
useful for fp16 (Float16 is a standard format); this Bitwuzla build does not
enable the experimental bf16 format.

FAdd is checked on positive normal operands where the exact sum is normal.
FAddV1 is RTZ-only; FAddV2+ are checked for all five rounding modes by
mapping the local rm encoding (RNE=0, RTZ=1, RUP=2, RDN=3, RNA=4) to
SMT-LIB's RNE/RTZ/RTP/RTN/RNA.

FMul domains:
  v1/v2: normal operands with a safe exponent band, so the exact product is
         normal and no overflow/underflow occurs.  This proves the datapath on
         that subset, not the entire supported domain.
  v3:    non-zero normal/subnormal operands with an exponent bound that rules
         out overflow; normal/subnormal/zero results are compared.
  v4+:   full input domain, including special values and overflow.  NaN
         results are compared by isNaN, ignoring payload/sign.

FMulAdd and FDiv domains:
  fmuladd.v1: full input/output domain and all five rounding modes.  NaN
              results are compared by isNaN, ignoring payload/sign.
  fdiv.v1:    positive normal operands whose exact quotient lies in the
              normal result range [2^eMin, 2^(eMax + 1)), so RTZ produces
              a normal result without overflow or underflow.  The
              roundingMode input is left arbitrary, as in the hardware.
  fdiv.v2:    normal operands of either sign, exact quotient in the same
              range, and all five rounding modes.  The result must be
              normal for the selected rounding mode.
  fdiv.v4+:   full input domain (normal, subnormal, zero, infinity, NaN) and
              all five rounding modes.  NaN results are compared by isNaN.

Notes:
  * bf16 is tractable with Z3 4.13; the full V4/V5 bf16 proof succeeds.
  * fp16/fp32 full proofs are typically `unknown`/timeout with Z3's FP theory;
    use decomposition or a stronger FP solver for those.
  * These are conditional proofs: v1/v2/v3 have explicit domain assumptions.
  * `--domain normal-band` for fmuladd keeps all three operands normal with
    biased exponents in a narrow band and requires a normal result.  For fdiv
    it additionally narrows the two operand exponents; the surrounding
    positive-normal/normal-result assumptions remain.
  * `--domain normal-operands` keeps every operand normal with arbitrary
    exponents and no restriction on the result.  For fmuladd this excludes
    only subnormal/zero/infinity/NaN inputs.
  * `--cases` (also accepted as `--fma-cases`) proves a full-domain
    implementation by splitting the input classes into any-NaN,
    no-NaN-with-infinity, and the finite normal/subnormal/zero patterns
    (9 for two operands, 27 for fmuladd).  Finite patterns with subnormal
    operands that do not finish directly are split by the leading-one
    position of every subnormal mantissa.  This supports fmul/fadd/fdiv v4+
    and fmuladd.
  * For fdiv.v1/v2, an overflow that rounds toward zero produces the
    largest finite normal number, so `fp.isNormal ref` alone does not
    exclude overflow.  The query constrains the exact quotient range from
    the operand exponents and mantissas instead.
  * Z3 can report SAT with an invalid model for `fp.fma` queries
    (`:model_validate true` reports "an invalid model was generated").  Treat
    an invalid-model SAT result as inconclusive.  For Bitwuzla, `--sat-solver
    kissat` is much faster than the default Cadical backend on FMA queries.

Examples:
  python3 scripts/sim/formal_fp.py
  python3 scripts/sim/formal_fp.py --format bf16 --version fmul.v4
  python3 scripts/sim/formal_fp.py --version fmul.v1 --format fp16 --timeout 300
  python3 scripts/sim/formal_fp.py --version fmuladd.v1 --format bf16
  python3 scripts/sim/formal_fp.py --version fmul.v9 --format fp16 \
      --solver bitwuzla --cases --jobs 24 --timeout 30
  python3 scripts/sim/formal_fp.py --version fmuladd.v1 --format fp16 \
      --solver bitwuzla --cases --jobs 24 --timeout 30
  python3 scripts/sim/formal_fp.py --version fdiv.v1 --format bf16
"""

import argparse
import concurrent.futures
import os
import subprocess
import sys
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUT = ROOT / "out" / "formal"

sys.path.insert(0, str(HERE.parent))
from versions import chisel_top, discover_versions, family_info, split_version, version_key

FORMATS = {
    "bf16": dict(width=16, eBits=8, sBits=8, expHi=14, expLo=7),
    "fp16": dict(width=16, eBits=5, sBits=11, expHi=14, expLo=10),
    "fp32": dict(width=32, eBits=8, sBits=24, expHi=30, expLo=23),
    # tf32 keeps its 19 meaningful bits in [31:13].
    "tf32": dict(
        width=32, eBits=8, sBits=11, expHi=30, expLo=23,
        refHi=31, refLo=13
    ),
}


def run(cmd, timeout=None):
    return subprocess.run(
        [str(x) for x in cmd], cwd=ROOT, text=True, capture_output=True, timeout=timeout
    )


def build_smt2(version, fmt_name, yosys):
    fmt = FORMATS[fmt_name]
    family, local = split_version(version)
    module = chisel_top(version)
    build_cmd = f"mill -i fpu.runMain {family_info(family)['build_main']}"
    sv = ROOT / "generated" / "sv" / fmt_name / f"{module}.sv"
    if not sv.is_file():
        raise SystemExit(f"missing {sv}; run `{build_cmd}` first")
    OUT.mkdir(parents=True, exist_ok=True)
    smt2 = OUT / f"{module}_{fmt_name}.smt2"
    script = (
        f"read_verilog -sv {sv}; "
        f"prep -top {module}; "
        f"write_smt2 {smt2}"
    )
    cp = run([yosys, "-q", "-p", script])
    if cp.returncode != 0:
        print(cp.stdout)
        print(cp.stderr)
        raise SystemExit(f"yosys failed for {module}/{fmt_name}")
    return smt2, module, fmt


def make_query(version, fmt_name, smt2, module, fmt, timeout_ms, fp_eq, domain):
    body = smt2.read_text()
    w, eb, sb = fmt["width"], fmt["eBits"], fmt["sBits"]
    hi, lo = fmt["expHi"], fmt["expLo"]
    if "refHi" in fmt:
        a_ref = f"((_ extract {fmt['refHi']} {fmt['refLo']}) a)"
        b_ref = f"((_ extract {fmt['refHi']} {fmt['refLo']}) b)"
        res_bits = f"((_ extract {fmt['refHi']} {fmt['refLo']}) res)"
        res_fp = f"((_ to_fp {eb} {sb}) {res_bits})"
    else:
        a_ref, b_ref, res_bits = "a", "b", "res"
        res_fp = f"((_ to_fp {eb} {sb}) res)"

    q = f"""(set-logic ALL)
(set-option :timeout {timeout_ms})
{body}
(declare-const st |{module}_s|)
(define-fun a () (_ BitVec {w}) (|{module}_n io_a| st))
(define-fun b () (_ BitVec {w}) (|{module}_n io_b| st))
(define-fun rm () (_ BitVec 3) (|{module}_n io_roundingMode| st))
(define-fun res () (_ BitVec {w}) (|{module}_n io_res| st))
(assert (bvule rm (_ bv4 3)))
(define-fun ea () (_ BitVec {eb}) ((_ extract {hi} {lo}) a))
(define-fun ebv () (_ BitVec {eb}) ((_ extract {hi} {lo}) b))
(define-fun fa () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) {a_ref}))
(define-fun fb () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) {b_ref}))
(define-fun rr () (_ FloatingPoint {eb} {sb}) (fp.mul RNE fa fb))
(define-fun rz () (_ FloatingPoint {eb} {sb}) (fp.mul RTZ fa fb))
(define-fun ru () (_ FloatingPoint {eb} {sb}) (fp.mul RTP fa fb))
(define-fun rd () (_ FloatingPoint {eb} {sb}) (fp.mul RTN fa fb))
(define-fun ref () (_ FloatingPoint {eb} {sb})
  (ite (= rm #b000) rr
    (ite (= rm #b001) rz
      (ite (= rm #b010) ru
        (ite (= rm #b011) rd
          (fp.mul RNA fa fb))))))
(define-fun rf () (_ FloatingPoint {eb} {sb}) {res_fp})
"""
    if "refHi" in fmt:
        pad = fmt["refLo"]
        q += f"(define-fun pad_ok () Bool (= ((_ extract {pad - 1} 0) res) (_ bv0 {pad})))\n"
    else:
        q += "(define-fun pad_ok () Bool true)\n"
    bias = (1 << (eb - 1)) - 1
    _, local = split_version(version)
    ver = int(local[1:])
    if domain == "normal-operands":
        q += f"""(assert (fp.isNormal fa))
(assert (fp.isNormal fb))
"""
    if domain == "normal-band":
        lo, hi = bias - 2, bias + 2
        q += f"""(assert (or (fp.isNormal fa) (fp.isSubnormal fa)))
(assert (or (fp.isNormal fb) (fp.isSubnormal fb)))
(assert (and (bvuge ea (_ bv{lo} {eb})) (bvule ea (_ bv{hi} {eb}))))
(assert (and (bvuge ebv (_ bv{lo} {eb})) (bvule ebv (_ bv{hi} {eb}))))
"""
        if ver == 1:
            q += f"(assert (not (and pad_ok (= {res_bits} (fp.to_ieee_bv rz)))))\n"
        elif fp_eq:
            q += "(assert (not (and pad_ok (= rf ref))))\n"
        else:
            q += f"(assert (not (and pad_ok (= {res_bits} (fp.to_ieee_bv ref)))))\n"
    elif ver in (1, 2):
        # Keep the exact product safely in the normal range.  This is a
        # conditional proof on a subset of the full v1/v2 domain.
        band_lo, band_hi = bias - 4, bias + 4
        q += f"""(assert (and (bvuge ea (_ bv{band_lo} {eb})) (bvule ea (_ bv{band_hi} {eb}))))
(assert (and (bvuge ebv (_ bv{band_lo} {eb})) (bvule ebv (_ bv{band_hi} {eb}))))
"""
        refexpr = "rz" if ver == 1 else "ref"
        if fp_eq:
            q += f"(assert (not (and pad_ok (= rf {refexpr}))))\n"
        else:
            q += f"(assert (not (and pad_ok (= {res_bits} (fp.to_ieee_bv {refexpr})))))\n"
    elif ver == 3:
        # Non-zero finite inputs.  The exponent bound rules out overflow;
        # subnormal/zero outputs are still allowed.
        bound = (3 * bias - 1) // 2
        q += f"""(assert (or (fp.isNormal fa) (fp.isSubnormal fa)))
(assert (or (fp.isNormal fb) (fp.isSubnormal fb)))
(assert (bvule ea (_ bv{bound} {eb})))
(assert (bvule ebv (_ bv{bound} {eb})))
"""
        if fp_eq:
            q += "(assert (not (and pad_ok (= rf ref))))\n"
        else:
            q += f"(assert (not (and pad_ok (= {res_bits} (fp.to_ieee_bv ref)))))\n"
    else:
        # Full v4 domain.  V4 canonicalizes NaN; ignore payload/sign for NaN.
        if fp_eq:
            q += """(assert
  (not
    (and pad_ok
      (or
        (and (fp.isNaN ref) (fp.isNaN rf))
        (and (not (fp.isNaN ref)) (= rf ref))))))
"""
        else:
            q += f"""(assert
  (not
    (and pad_ok
      (or
        (and (fp.isNaN ref) (fp.isNaN rf))
        (and (not (fp.isNaN ref)) (= {res_bits} (fp.to_ieee_bv ref)))))))
"""
    q += "(check-sat)\n"
    if not fp_eq:
        q += "(get-info :reason-unknown)\n"
    return q




def make_add_query(version, fmt_name, smt2, module, fmt, timeout_ms, fp_eq,
                   domain):
    body = smt2.read_text()
    w, eb, sb = fmt["width"], fmt["eBits"], fmt["sBits"]
    hi, lo = fmt["expHi"], fmt["expLo"]
    if "refHi" in fmt:
        a_ref = f"((_ extract {fmt['refHi']} {fmt['refLo']}) a)"
        b_ref = f"((_ extract {fmt['refHi']} {fmt['refLo']}) b)"
        res_bits = f"((_ extract {fmt['refHi']} {fmt['refLo']}) res)"
        res_fp = f"((_ to_fp {eb} {sb}) {res_bits})"
    else:
        a_ref, b_ref, res_bits = "a", "b", "res"
        res_fp = f"((_ to_fp {eb} {sb}) res)"

    _, local = split_version(version)
    ver = int(local[1:])
    if ver == 1:
        rm_defs = ""
        ref_def = "(define-fun ref () (_ FloatingPoint %d %d) (fp.add RTZ fa fb))" % (eb, sb)
    else:
        # FAddV2+ use the local rounding encoding:
        #   RNE=0, RTZ=1, RUP=2, RDN=3, RNA=4.
        # SMT-LIB names are RNE, RTZ, RTP, RTN, RNA.
        rm_defs = f"""(define-fun rm () (_ BitVec 3) (|{module}_n io_roundingMode| st))
(assert (bvule rm #b100))
(define-fun rne () (_ FloatingPoint {eb} {sb}) (fp.add RNE fa fb))
(define-fun rtz () (_ FloatingPoint {eb} {sb}) (fp.add RTZ fa fb))
(define-fun rup () (_ FloatingPoint {eb} {sb}) (fp.add RTP fa fb))
(define-fun rdn () (_ FloatingPoint {eb} {sb}) (fp.add RTN fa fb))
(define-fun rna () (_ FloatingPoint {eb} {sb}) (fp.add RNA fa fb))
"""
        ref_def = f"""(define-fun ref () (_ FloatingPoint {eb} {sb})
  (ite (= rm #b000) rne
    (ite (= rm #b001) rtz
      (ite (= rm #b010) rup
        (ite (= rm #b011) rdn rna)))))"""

    q = f"""(set-logic ALL)
(set-option :timeout {timeout_ms})
{body}
(declare-const st |{module}_s|)
(define-fun a () (_ BitVec {w}) (|{module}_n io_a| st))
(define-fun b () (_ BitVec {w}) (|{module}_n io_b| st))
(define-fun res () (_ BitVec {w}) (|{module}_n io_res| st))
(define-fun ea () (_ BitVec {eb}) ((_ extract {hi} {lo}) a))
(define-fun ebv () (_ BitVec {eb}) ((_ extract {hi} {lo}) b))
(define-fun fa () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) {a_ref}))
(define-fun fb () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) {b_ref}))
{rm_defs}{ref_def}
(define-fun rf () (_ FloatingPoint {eb} {sb}) {res_fp})
"""
    if "refHi" in fmt:
        pad = fmt["refLo"]
        q += f"(define-fun pad_ok () Bool (= ((_ extract {pad - 1} 0) res) (_ bv0 {pad})))\n"
    else:
        q += "(define-fun pad_ok () Bool true)\n"
    if domain == "normal-operands":
        q += """(assert (fp.isNormal fa))
(assert (fp.isNormal fb))
"""
    if ver >= 4:
        # Full input/result domain.  V4/V5 canonicalize NaN, so compare
        # NaN-ness instead of payload and sign.
        if fp_eq:
            q += """(assert
  (not
    (and pad_ok
      (or
        (and (fp.isNaN ref) (fp.isNaN rf))
        (and (not (fp.isNaN ref)) (= rf ref))))))
"""
        else:
            q += f"""(assert
  (not
    (and pad_ok
      (or
        (and (fp.isNaN ref) (fp.isNaN rf))
        (and (not (fp.isNaN ref)) (= {res_bits} (fp.to_ieee_bv ref)))))))
"""
    elif ver == 3:
        # V3 supports non-zero normal/subnormal inputs.  Bound both exponent
        # fields one below maxFinite so that addition cannot overflow; this is
        # a conditional proof on the no-overflow subset of the V3 domain.
        bound = (1 << eb) - 3
        q += f"""(assert (or (fp.isNormal fa) (fp.isSubnormal fa)))
(assert (or (fp.isNormal fb) (fp.isSubnormal fb)))
(assert (bvule ea (_ bv{bound} {eb})))
(assert (bvule ebv (_ bv{bound} {eb})))
"""
        if fp_eq:
            q += "(assert (not (and pad_ok (= rf ref))))\n"
        else:
            q += f"(assert (not (and pad_ok (= {res_bits} (fp.to_ieee_bv ref)))))\n"
    else:
        q += """(assert (= ((_ extract %d %d) a) #b0))
(assert (= ((_ extract %d %d) b) #b0))
(assert (fp.isNormal fa))
(assert (fp.isNormal fb))
(assert (fp.isNormal ref))
""" % (w - 1, w - 1, w - 1, w - 1)
        if domain == "normal-band":
            bias = (1 << (eb - 1)) - 1
            band_lo, band_hi = bias - 4, bias + 4
            q += f"""(assert (and (bvuge ea (_ bv{band_lo} {eb})) (bvule ea (_ bv{band_hi} {eb}))))
(assert (and (bvuge ebv (_ bv{band_lo} {eb})) (bvule ebv (_ bv{band_hi} {eb}))))
"""
        if fp_eq:
            q += "(assert (not (and pad_ok (= rf ref))))\n"
        else:
            q += f"(assert (not (and pad_ok (= {res_bits} (fp.to_ieee_bv ref)))))\n"
    q += "(check-sat)\n"
    if not fp_eq:
        q += "(get-info :reason-unknown)\n"
    return q


def make_fma_query(version, fmt_name, smt2, module, fmt, timeout_ms, fp_eq,
                   domain):
    body = smt2.read_text()
    w, eb, sb = fmt["width"], fmt["eBits"], fmt["sBits"]
    hi, lo = fmt["expHi"], fmt["expLo"]
    if "refHi" in fmt:
        a_ref = f"((_ extract {fmt['refHi']} {fmt['refLo']}) a)"
        b_ref = f"((_ extract {fmt['refHi']} {fmt['refLo']}) b)"
        c_ref = f"((_ extract {fmt['refHi']} {fmt['refLo']}) c)"
        res_bits = f"((_ extract {fmt['refHi']} {fmt['refLo']}) res)"
        res_fp = f"((_ to_fp {eb} {sb}) {res_bits})"
    else:
        a_ref, b_ref, c_ref = "a", "b", "c"
        res_bits = "res"
        res_fp = f"((_ to_fp {eb} {sb}) res)"

    # FMA uses the local rounding encoding:
    #   RNE=0, RTZ=1, RUP=2, RDN=3, RNA=4.
    # SMT-LIB names are RNE, RTZ, RTP, RTN, RNA.
    q = f"""(set-logic ALL)
(set-option :timeout {timeout_ms})
{body}
(declare-const st |{module}_s|)
(define-fun a () (_ BitVec {w}) (|{module}_n io_a| st))
(define-fun b () (_ BitVec {w}) (|{module}_n io_b| st))
(define-fun c () (_ BitVec {w}) (|{module}_n io_c| st))
(define-fun rm () (_ BitVec 3) (|{module}_n io_roundingMode| st))
(define-fun res () (_ BitVec {w}) (|{module}_n io_res| st))
(assert (bvule rm #b100))
(define-fun ea () (_ BitVec {eb}) ((_ extract {hi} {lo}) a))
(define-fun ebv () (_ BitVec {eb}) ((_ extract {hi} {lo}) b))
(define-fun ec () (_ BitVec {eb}) ((_ extract {hi} {lo}) c))
(define-fun fa () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) {a_ref}))
(define-fun fb () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) {b_ref}))
(define-fun fc () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) {c_ref}))
(define-fun rne () (_ FloatingPoint {eb} {sb}) (fp.fma RNE fa fb fc))
(define-fun rtz () (_ FloatingPoint {eb} {sb}) (fp.fma RTZ fa fb fc))
(define-fun rup () (_ FloatingPoint {eb} {sb}) (fp.fma RTP fa fb fc))
(define-fun rdn () (_ FloatingPoint {eb} {sb}) (fp.fma RTN fa fb fc))
(define-fun rna () (_ FloatingPoint {eb} {sb}) (fp.fma RNA fa fb fc))
(define-fun ref () (_ FloatingPoint {eb} {sb})
  (ite (= rm #b000) rne
    (ite (= rm #b001) rtz
      (ite (= rm #b010) rup
        (ite (= rm #b011) rdn rna)))))
(define-fun rf () (_ FloatingPoint {eb} {sb}) {res_fp})
"""
    if "refHi" in fmt:
        pad = fmt["refLo"]
        q += f"(define-fun pad_ok () Bool (= ((_ extract {pad - 1} 0) res) (_ bv0 {pad})))\n"
    else:
        q += "(define-fun pad_ok () Bool true)\n"

    if domain == "normal-band":
        bias = (1 << (eb - 1)) - 1
        band_lo, band_hi = bias - 4, bias + 4
        q += f"""(assert (fp.isNormal fa))
(assert (fp.isNormal fb))
(assert (fp.isNormal fc))
(assert (and (bvuge ea (_ bv{band_lo} {eb})) (bvule ea (_ bv{band_hi} {eb}))))
(assert (and (bvuge ebv (_ bv{band_lo} {eb})) (bvule ebv (_ bv{band_hi} {eb}))))
(assert (and (bvuge ec (_ bv{band_lo} {eb})) (bvule ec (_ bv{band_hi} {eb}))))
(assert (fp.isNormal ref))
"""
        if fp_eq:
            q += "(assert (not (and pad_ok (= rf ref))))\n"
        else:
            q += f"(assert (not (and pad_ok (= {res_bits} (fp.to_ieee_bv ref)))))\n"
    elif domain == "normal-operands":
        q += """(assert (fp.isNormal fa))
(assert (fp.isNormal fb))
(assert (fp.isNormal fc))
"""
        if fp_eq:
            q += """(assert
  (not
    (and pad_ok
      (or
        (and (fp.isNaN ref) (fp.isNaN rf))
        (and (not (fp.isNaN ref)) (= rf ref))))))
"""
        else:
            q += f"""(assert
  (not
    (and pad_ok
      (or
        (and (fp.isNaN ref) (fp.isNaN rf))
        (and (not (fp.isNaN ref)) (= {res_bits} (fp.to_ieee_bv ref)))))))
"""
    else:
        # Full domain.  FMulAddV1 canonicalizes NaN, so ignore payload/sign
        # for NaN results.
        if fp_eq:
            q += """(assert
  (not
    (and pad_ok
      (or
        (and (fp.isNaN ref) (fp.isNaN rf))
        (and (not (fp.isNaN ref)) (= rf ref))))))
"""
        else:
            q += f"""(assert
  (not
    (and pad_ok
      (or
        (and (fp.isNaN ref) (fp.isNaN rf))
        (and (not (fp.isNaN ref)) (= {res_bits} (fp.to_ieee_bv ref)))))))
"""
    q += "(check-sat)\n"
    if not fp_eq:
        q += "(get-info :reason-unknown)\n"
    return q


CASE_CLASS_PRED = {
    "N": "fp.isNormal",
    "S": "fp.isSubnormal",
    "Z": "fp.isZero",
}
CASE_FP_NAMES = {
    "fmul": ("fa", "fb"),
    "fadd": ("fa", "fb"),
    "fdiv": ("fa", "fb"),
    "fmuladd": ("fa", "fb", "fc"),
}
CASE_RAW_NAMES = {
    "fmul": ("a", "b"),
    "fadd": ("a", "b"),
    "fdiv": ("a", "b"),
    "fmuladd": ("a", "b", "c"),
}


def _case_query(base, constraints):
    check = "(check-sat)\n"
    assert check in base
    return base.replace(check, constraints + check, 1)


def _leading_constraints(fmt, raw, k):
    """Assert that raw's mantissa has its highest set bit at position k."""
    m_bits = fmt["sBits"] - 1
    pad = fmt["width"] - fmt["eBits"] - fmt["sBits"]
    hi = pad + m_bits - 1
    lo = pad + k
    lines = []
    if k < m_bits - 1:
        zeros = "0" * (m_bits - 1 - k)
        lines.append(
            f"(assert (= ((_ extract {hi} {lo + 1}) {raw}) #b{zeros}))\n"
        )
    lines.append(f"(assert (= ((_ extract {lo} {lo}) {raw}) #b1))\n")
    return "".join(lines)


def _run_case_query(name, query, workdir, args):
    path = workdir / f"{name}.smt2"
    path.write_text(query)
    if args.solver == "bitwuzla":
        cmd = [
            args.bitwuzla, "--lang", "smt2",
            "--sat-solver", args.sat_solver, str(path),
        ]
    else:
        cmd = [args.z3, "-smt2", str(path)]
    try:
        cp = subprocess.run(
            cmd, cwd=ROOT, text=True, capture_output=True,
            timeout=args.timeout,
        )
    except subprocess.TimeoutExpired:
        return "timeout", path
    lines = cp.stdout.strip().splitlines()
    verdict = lines[0].strip() if lines else "error"
    if verdict == "sat" and "an invalid model was generated" in (
        cp.stdout + cp.stderr
    ):
        verdict = "sat-invalid"
    return verdict, path


def _verdict_priority(verdict):
    return {
        "sat": 4,
        "error": 3,
        "sat-invalid": 2,
        "timeout": 1,
        "unknown": 1,
    }.get(verdict, 0)


def _case_base_query(family, version, fmt_name, smt2, module, fmt,
                     timeout_ms, fp_eq):
    if family == "fmul":
        return make_query(
            version, fmt_name, smt2, module, fmt, timeout_ms, fp_eq, "auto"
        )
    if family == "fadd":
        return make_add_query(
            version, fmt_name, smt2, module, fmt, timeout_ms, fp_eq, "auto"
        )
    if family == "fmuladd":
        return make_fma_query(
            version, fmt_name, smt2, module, fmt, timeout_ms, fp_eq, "auto"
        )
    return make_div_query(
        version, fmt_name, smt2, module, fmt, timeout_ms, fp_eq, "auto"
    )


def run_cases(version, fmt_name, smt2, module, fmt, args, fp_eq):
    """Prove a full-domain implementation by splitting all input classes.

    Any NaN, no-NaN-with-infinity, and all finite normal/subnormal/zero
    patterns are checked as separate queries.  Patterns containing subnormal
    operands that do not finish directly are split by the leading-one
    position of every subnormal mantissa.  Returns (verdict, detail_lines),
    where verdict is PROVEN, SAT, ERROR, or UNKNOWN.
    """
    family, _ = split_version(version)
    fp_names = CASE_FP_NAMES[family]
    raw_names = CASE_RAW_NAMES[family]
    base = _case_base_query(
        family, version, fmt_name, smt2, module, fmt,
        args.timeout * 1000, fp_eq,
    )
    # Let the subprocess timeout control each case query.
    base = base.replace(
        f"(set-option :timeout {args.timeout * 1000})\n", ""
    )
    if args.solver == "z3":
        base = base.replace(
            "(set-logic ALL)\n",
            "(set-logic ALL)\n(set-option :model_validate true)\n",
            1,
        )
    workdir = OUT / "cases"
    workdir.mkdir(parents=True, exist_ok=True)

    nan_terms = " ".join(f"(fp.isNaN {fp})" for fp in fp_names)
    not_nan = " ".join(f"(not (fp.isNaN {fp}))" for fp in fp_names)
    inf_terms = " ".join(f"(fp.isInfinite {fp})" for fp in fp_names)
    direct_cases = [
        ("nan", f"(assert (or {nan_terms}))\n"),
        ("inf", f"(assert (and {not_nan} (or {inf_terms})))\n"),
    ]
    finite_classes = list(product("NSZ", repeat=len(fp_names)))
    finite_names = {"".join(classes) for classes in finite_classes}
    for classes in finite_classes:
        tag = "".join(classes)
        constraints = "".join(
            f"(assert ({CASE_CLASS_PRED[cls]} {fp}))\n"
            for cls, fp in zip(classes, fp_names)
        )
        direct_cases.append((tag, constraints))

    print(
        f"    {len(direct_cases)} direct cases, {args.jobs} jobs",
        flush=True,
    )
    results = {}
    futures_map = {}
    with concurrent.futures.ThreadPoolExecutor(
        max_workers=args.jobs
    ) as pool:
        for name, constraints in direct_cases:
            fut = pool.submit(
                _run_case_query, f"direct_{name}",
                _case_query(base, constraints), workdir, args,
            )
            futures_map[fut] = name
        for fut in concurrent.futures.as_completed(futures_map):
            results[futures_map[fut]] = list(fut.result())

    pending = []
    for name, constraints in direct_cases:
        verdict = results[name][0]
        classes = name if name in finite_names else None
        if verdict in ("unsat", "sat", "error"):
            continue
        if classes is None or "S" not in classes:
            continue
        pending.append((name, constraints, classes))

    split_jobs = []
    m_bits = fmt["sBits"] - 1
    for name, constraints, classes in pending:
        sub_indices = [i for i, cls in enumerate(classes) if cls == "S"]
        for positions in product(range(m_bits), repeat=len(sub_indices)):
            extra = constraints
            for idx, k in zip(sub_indices, positions):
                extra += _leading_constraints(
                    fmt, raw_names[idx], k
                )
            pos_tag = "_".join(
                f"{raw_names[idx]}{k}"
                for idx, k in zip(sub_indices, positions)
            )
            split_jobs.append((name, f"split_{name}_{pos_tag}", extra))

    split_bad = {}
    if split_jobs:
        print(f"    {len(split_jobs)} leading-bit split queries", flush=True)
        futures_map = {}
        with concurrent.futures.ThreadPoolExecutor(
            max_workers=args.jobs
        ) as pool:
            for name, query_name, extra in split_jobs:
                fut = pool.submit(
                    _run_case_query, query_name,
                    _case_query(base, extra), workdir, args,
                )
                futures_map[fut] = name
            for fut in concurrent.futures.as_completed(futures_map):
                name = futures_map[fut]
                verdict, path = fut.result()
                if verdict == "unsat":
                    continue
                prev = split_bad.get(name)
                if prev is None or (
                    _verdict_priority(verdict) > _verdict_priority(prev[0])
                ):
                    split_bad[name] = (verdict, path)
        for name, _, classes in pending:
            n_split = m_bits ** sum(cls == "S" for cls in classes)
            verdict, path = split_bad.get(name, ("unsat", None))
            results[name] = [verdict, path, f"split {n_split}"]

    verdicts = [results[name][0] for name, _ in direct_cases]
    details = []
    if all(verdict == "unsat" for verdict in verdicts):
        return "PROVEN", details
    if any(verdict == "sat" for verdict in verdicts):
        overall = "SAT"
    elif any(
        verdict not in
        ("unsat", "sat", "timeout", "unknown", "sat-invalid")
        for verdict in verdicts
    ):
        overall = "ERROR"
    else:
        overall = "UNKNOWN"
    for name, _ in direct_cases:
        result = results[name]
        if result[0] == "unsat":
            continue
        mode = result[2] if len(result) > 2 else "direct"
        details.append(f"{name}: {result[0]} ({mode}) query: {result[1]}")
    return overall, details


def make_div_query(version, fmt_name, smt2, module, fmt, timeout_ms, fp_eq,
                   domain):
    body = smt2.read_text()
    w, eb, sb = fmt["width"], fmt["eBits"], fmt["sBits"]
    hi, lo = fmt["expHi"], fmt["expLo"]
    if "refHi" in fmt:
        a_ref = f"((_ extract {fmt['refHi']} {fmt['refLo']}) a)"
        b_ref = f"((_ extract {fmt['refHi']} {fmt['refLo']}) b)"
        res_bits = f"((_ extract {fmt['refHi']} {fmt['refLo']}) res)"
        res_fp = f"((_ to_fp {eb} {sb}) {res_bits})"
    else:
        a_ref, b_ref, res_bits = "a", "b", "res"
        res_fp = f"((_ to_fp {eb} {sb}) res)"

    _, local = split_version(version)
    ver = int(local[1:])
    if ver == 1:
        ref_def = (
            f"(define-fun ref () (_ FloatingPoint {eb} {sb}) "
            "(fp.div RTZ fa fb))"
        )
    else:
        ref_def = f"""(define-fun rne () (_ FloatingPoint {eb} {sb}) (fp.div RNE fa fb))
(define-fun rtz () (_ FloatingPoint {eb} {sb}) (fp.div RTZ fa fb))
(define-fun rup () (_ FloatingPoint {eb} {sb}) (fp.div RTP fa fb))
(define-fun rdn () (_ FloatingPoint {eb} {sb}) (fp.div RTN fa fb))
(define-fun rna () (_ FloatingPoint {eb} {sb}) (fp.div RNA fa fb))
(define-fun ref () (_ FloatingPoint {eb} {sb})
  (ite (= rm #b000) rne
    (ite (= rm #b001) rtz
      (ite (= rm #b010) rup
        (ite (= rm #b011) rdn rna)))))"""

    q = f"""(set-logic ALL)
(set-option :timeout {timeout_ms})
{body}
(declare-const st |{module}_s|)
(define-fun a () (_ BitVec {w}) (|{module}_n io_a| st))
(define-fun b () (_ BitVec {w}) (|{module}_n io_b| st))
(define-fun rm () (_ BitVec 3) (|{module}_n io_roundingMode| st))
(define-fun res () (_ BitVec {w}) (|{module}_n io_res| st))
(assert (bvule rm #b100))
(define-fun ea () (_ BitVec {eb}) ((_ extract {hi} {lo}) a))
(define-fun ebv () (_ BitVec {eb}) ((_ extract {hi} {lo}) b))
(define-fun fa () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) {a_ref}))
(define-fun fb () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) {b_ref}))
{ref_def}
(define-fun rf () (_ FloatingPoint {eb} {sb}) {res_fp})
"""
    if "refHi" in fmt:
        pad = fmt["refLo"]
        q += f"(define-fun pad_ok () Bool (= ((_ extract {pad - 1} 0) res) (_ bv0 {pad})))\n"
    else:
        q += "(define-fun pad_ok () Bool true)\n"

    # FDivV1 supports only positive normal operands; V2 also supports
    # negative operands.  Keep rm arbitrary: V1 ignores it and always
    # matches RTZ, while V2 selects one of the five rounding modes.
    if ver == 1:
        q += f"""(assert (= ((_ extract {w - 1} {w - 1}) a) #b0))
(assert (= ((_ extract {w - 1} {w - 1}) b) #b0))
"""
    if ver <= 3 or domain == "normal-band":
        q += f"""(assert (fp.isNormal fa))
(assert (fp.isNormal fb))
(assert (fp.isNormal ref))
"""
    elif domain == "normal-operands":
        q += """(assert (fp.isNormal fa))
(assert (fp.isNormal fb))
"""
    if ver in (1, 2):
        # fp.isNormal ref is not sufficient to exclude overflow under RTZ:
        # an overflowing quotient rounds to the largest finite normal
        # number.  Restrict the exact quotient Q = (Ma / Mb) * 2^(Ea - Eb)
        # to [2^eMin, 2^(eMax + 1)), where eMin = 1 - bias and
        # eMax = 2^eBits - 2 - bias.
        bias = (1 << (eb - 1)) - 1
        dw = eb + 2
        mask = (1 << dw) - 1
        frac_bits = sb - 1
        ma = f"(concat #b1 ((_ extract {frac_bits - 1} 0) {a_ref}))"
        mb = f"(concat #b1 ((_ extract {frac_bits - 1} 0) {b_ref}))"
        e_min = (1 - bias) & mask
        overflow_exp = ((1 << eb) - 1 - bias) & mask
        q += f"""(define-fun d () (_ BitVec {dw})
  (bvsub ((_ zero_extend 2) ea) ((_ zero_extend 2) ebv)))
(define-fun ma () (_ BitVec {sb}) {ma})
(define-fun mb () (_ BitVec {sb}) {mb})
(assert (and
  (or (bvsgt d (_ bv{e_min} {dw}))
      (and (= d (_ bv{e_min} {dw})) (bvuge ma mb)))
  (or (bvslt d (_ bv{overflow_exp} {dw}))
      (and (= d (_ bv{overflow_exp} {dw})) (bvult ma mb)))))
"""
    if domain == "normal-band":
        bias = (1 << (eb - 1)) - 1
        band_lo, band_hi = bias - 4, bias + 4
        q += f"""(assert (and (bvuge ea (_ bv{band_lo} {eb})) (bvule ea (_ bv{band_hi} {eb}))))
(assert (and (bvuge ebv (_ bv{band_lo} {eb})) (bvule ebv (_ bv{band_hi} {eb}))))
"""
    if ver >= 4:
        # Full input/result domain.  V4 canonicalizes NaN, so compare
        # NaN-ness instead of payload and sign.
        if fp_eq:
            q += """(assert
  (not
    (and pad_ok
      (or
        (and (fp.isNaN ref) (fp.isNaN rf))
        (and (not (fp.isNaN ref)) (= rf ref))))))
"""
        else:
            q += f"""(assert
  (not
    (and pad_ok
      (or
        (and (fp.isNaN ref) (fp.isNaN rf))
        (and (not (fp.isNaN ref)) (= {res_bits} (fp.to_ieee_bv ref)))))))
"""
    elif fp_eq:
        q += "(assert (not (and pad_ok (= rf ref))))\n"
    else:
        q += f"(assert (not (and pad_ok (= {res_bits} (fp.to_ieee_bv ref)))))\n"
    q += "(check-sat)\n"
    if not fp_eq:
        q += "(get-info :reason-unknown)\n"
    return q


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    all_versions = sorted(
        {v for v in discover_versions()
         if split_version(v)[1].startswith("v")},
        key=version_key,
    )
    ap.add_argument("--version", default="all",
                    help="version name, e.g. fmul.v1, fadd.v1, fmuladd.v1, "
                         "or fdiv.v1 (default: all)")
    ap.add_argument("--format", choices=list(FORMATS), default="bf16")
    ap.add_argument("--timeout", type=int, default=120, help="Z3 timeout in seconds")
    ap.add_argument("--solver", choices=["z3", "bitwuzla"], default="z3")
    ap.add_argument(
        "--sat-solver",
        default="kissat",
        choices=["cadical", "kissat", "gimsatul", "cms"],
        help="Bitwuzla SAT backend (default: kissat)",
    )
    ap.add_argument(
        "--domain",
        choices=["auto", "normal-band", "normal-operands"],
        default="auto",
    )
    ap.add_argument(
        "--cases", "--fma-cases",
        dest="cases",
        action="store_true",
        help="prove full-domain versions by splitting all input classes",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(12, os.cpu_count() or 1),
        help="parallel queries for --cases (default: up to 12)",
    )
    ap.add_argument("--yosys", default="yosys")
    ap.add_argument("--z3", default="z3")
    ap.add_argument("--bitwuzla", default="bitwuzla")
    args = ap.parse_args()

    if args.solver == "bitwuzla" and args.format == "bf16":
        raise SystemExit("this Bitwuzla build does not enable the experimental bf16 format")
    fp_eq = args.solver == "bitwuzla"
    if args.version == "all":
        versions = all_versions
    else:
        if "." not in args.version:
            ap.error("--version must be canonical, e.g. fmul.v1 or fadd.v1")
        if args.version not in all_versions:
            ap.error(f"unknown version: {args.version}")
        versions = [args.version]
    if args.cases:
        if args.domain != "auto":
            ap.error("--cases cannot be combined with --domain")
        for v in versions:
            family, local = split_version(v)
            if family == "fmuladd":
                continue
            if (
                family in ("fmul", "fadd", "fdiv")
                and int(local[1:]) >= 4
            ):
                continue
            ap.error(
                "--cases supports fmuladd and fmul/fadd/fdiv v4+ "
                f"(unsupported: {v})"
            )
    fmt_name = args.format
    failures = 0
    for version in versions:
        smt2, module, fmt = build_smt2(version, fmt_name, args.yosys)
        family, local = split_version(version)
        if args.cases:
            verdict, details = run_cases(
                version, fmt_name, smt2, module, fmt, args, fp_eq
            )
            print(
                f"[formal {version} {fmt_name} full-cases "
                f"{args.solver}] {verdict}"
            )
            for line in details:
                print(f"    {line}")
            if verdict in ("SAT", "ERROR"):
                failures += 1
            continue
        if args.domain == "normal-operands" and (
            (family == "fmul" and int(local[1:]) < 4)
            or (family == "fadd" and int(local[1:]) < 4)
        ):
            raise SystemExit(
                f"{version}: --domain normal-operands requires {family}.v4+"
            )
        query_domain = (
            "normal-band" if args.domain == "auto" and family == "fadd"
            else args.domain
        )
        if family == "fadd":
            q = make_add_query(version, fmt_name, smt2, module, fmt,
                               args.timeout * 1000, fp_eq, query_domain)
        elif family == "fmuladd":
            q = make_fma_query(version, fmt_name, smt2, module, fmt,
                               args.timeout * 1000, fp_eq, query_domain)
        elif family == "fdiv":
            q = make_div_query(version, fmt_name, smt2, module, fmt,
                               args.timeout * 1000, fp_eq, query_domain)
        else:
            q = make_query(version, fmt_name, smt2, module, fmt,
                           args.timeout * 1000, fp_eq, query_domain)
        if args.solver == "z3":
            q = q.replace(
                "(set-logic ALL)\n",
                "(set-logic ALL)\n(set-option :model_validate true)\n",
                1,
            )
        qpath = OUT / f"query_{module}_{fmt_name}.smt2"
        qpath.write_text(q)
        if args.domain != "auto":
            scope = args.domain
        elif family == "fadd":
            if int(local[1:]) >= 4:
                scope = "full"
            elif int(local[1:]) == 3:
                scope = "supported-domain"
            else:
                scope = "positive-normal-band"
        elif family == "fmuladd":
            scope = "full"
        elif family == "fdiv":
            scope = "supported-domain"
        elif int(local[1:]) >= 4:
            scope = "full"
        elif local == "v3":
            scope = "supported-domain"
        else:
            scope = "conditional-band"
        try:
            if args.solver == "bitwuzla":
                cp = run(
                    [args.bitwuzla, "--lang", "smt2",
                     "--sat-solver", args.sat_solver, qpath],
                    timeout=args.timeout + 30,
                )
            else:
                cp = run([args.z3, "-smt2", qpath], timeout=args.timeout + 30)
        except subprocess.TimeoutExpired:
            print(f"[formal {version} {fmt_name} {scope} {args.solver}] TIMEOUT")
            continue
        first = (cp.stdout.strip().splitlines() or ["<empty>"])[0]
        invalid_model = "an invalid model was generated" in (
            cp.stdout + cp.stderr
        )
        if first == "sat" and invalid_model:
            print(
                f"[formal {version} {fmt_name} {scope} {args.solver}] "
                "SAT (invalid model)"
            )
            print(
                "    Z3 model validation failed; result is inconclusive. "
                "Try --solver bitwuzla."
            )
            print("    counterexample query:", qpath)
            continue
        verdict = "PROVEN" if first == "unsat" else first.upper()
        print(f"[formal {version} {fmt_name} {scope} {args.solver}] {verdict}")
        if first == "unknown":
            for line in cp.stdout.splitlines()[1:3]:
                print(f"    {line}")
        if first == "sat":
            print("    counterexample query:", qpath)
            failures += 1
        if first not in ("unsat", "unknown"):
            failures += 1

    print(f"\nqueries: {OUT.relative_to(ROOT)}")
    if failures:
        print("FAIL: some formal checks failed")
        return 1
    # A timeout/unknown is not a proof failure, but it is not a proof either.
    print("Done (unknown/timeout/invalid-model results are not proofs)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
