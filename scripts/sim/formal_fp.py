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

Examples:
  python3 scripts/sim/formal_fp.py
  python3 scripts/sim/formal_fp.py --format bf16 --version fmul.v4
  python3 scripts/sim/formal_fp.py --version fmul.v1 --format fp16 --timeout 300
  python3 scripts/sim/formal_fp.py --version fmuladd.v1 --format bf16
  python3 scripts/sim/formal_fp.py --version fmul.v9 --format fp16 \
      --solver bitwuzla --jobs 24 --timeout 30
  python3 scripts/sim/formal_fp.py --version fmuladd.v1 --format fp16 \
      --solver bitwuzla --jobs 24 --timeout 30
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


def _run_case_query(name, query, workdir, args, timeout):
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
            timeout=timeout,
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


def _run_batch(tasks, base, workdir, args, timeout):
    """Run (parent, query_name, constraints, mode) queries in parallel."""
    if not tasks:
        return []
    futures_map = {}
    results = []
    with concurrent.futures.ThreadPoolExecutor(
        max_workers=args.jobs
    ) as pool:
        for task in tasks:
            parent, query_name, constraints, mode = task
            fut = pool.submit(
                _run_case_query, query_name,
                _case_query(base, constraints), workdir, args, timeout,
            )
            futures_map[fut] = task
        for fut in concurrent.futures.as_completed(futures_map):
            parent, query_name, constraints, mode = futures_map[fut]
            verdict, path = fut.result()
            results.append((parent, constraints, mode, verdict, path))
    return results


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


def cases_eligible(version):
    family, local = split_version(version)
    if family == "fmuladd":
        return True
    return family in ("fmul", "fadd", "fdiv") and int(local[1:]) >= 4


def run_cases(version, fmt_name, smt2, module, fmt, args, fp_eq):
    """Prove a full-domain implementation by splitting all input classes.

    Any NaN, no-NaN-with-infinity, and all finite normal/subnormal/zero
    patterns are checked as separate queries.  Patterns containing subnormal
    operands that do not finish directly are split by the leading-one
    position of every subnormal mantissa; any remaining query is split by
    rounding mode.  Returns (verdict, detail_lines), where verdict is
    PROVEN, SAT, ERROR, or UNKNOWN.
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
    class_of = {"".join(classes): classes for classes in finite_classes}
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
    # Direct pattern queries are only a fast path; give up earlier than the
    # full solver timeout so hard patterns move to the split stages quickly.
    direct_timeout = min(args.timeout, 60)
    direct_results = _run_batch(
        [
            (name, f"direct_{name}", constraints, "direct")
            for name, constraints in direct_cases
        ],
        base, workdir, args, direct_timeout,
    )
    final = {}
    info = {}
    unresolved = {}
    for name, constraints, mode, verdict, path in direct_results:
        if verdict == "unsat":
            final[name] = "unsat"
        elif verdict in ("sat", "error"):
            final[name] = verdict
            info[name] = (mode, path)
        else:
            info[name] = (mode, path)
            unresolved[name] = [(constraints, mode)]

    split_tasks = []
    m_bits = fmt["sBits"] - 1
    for name, items in list(unresolved.items()):
        classes = class_of.get(name)
        if classes is None or "S" not in classes:
            continue
        constraints = items[0][0]
        sub_indices = [i for i, cls in enumerate(classes) if cls == "S"]
        n_split = m_bits ** len(sub_indices)
        del unresolved[name]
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
            split_tasks.append(
                (name, f"split_{name}_{pos_tag}", extra, f"split {n_split}")
            )

    if split_tasks:
        print(
            f"    {len(split_tasks)} leading-bit split queries",
            flush=True,
        )
        by_parent = {}
        for name, constraints, mode, verdict, path in _run_batch(
            split_tasks, base, workdir, args, args.timeout
        ):
            by_parent.setdefault(name, []).append(
                (constraints, mode, verdict, path)
            )
        for name, items in by_parent.items():
            sat_paths = [path for _, _, v, path in items if v == "sat"]
            err_paths = [path for _, _, v, path in items if v == "error"]
            if sat_paths:
                final[name] = "sat"
                info[name] = (items[0][1], sat_paths[0])
            elif err_paths:
                final[name] = "error"
                info[name] = (items[0][1], err_paths[0])
            elif all(v == "unsat" for _, _, v, _ in items):
                final[name] = "unsat"
            else:
                unresolved[name] = [
                    (constraints, mode)
                    for constraints, mode, verdict, _ in items
                    if verdict != "unsat"
                ]
                info[name] = (
                    items[0][1],
                    next(path for _, _, v, path in items if v != "unsat"),
                )

    rm_tasks = []
    for name, items in unresolved.items():
        if final.get(name) in ("sat", "error"):
            continue
        for idx, (constraints, _) in enumerate(items):
            for rm in range(5):
                extra = constraints + f"(assert (= rm #b{rm:03b}))\n"
                rm_tasks.append(
                    (name, f"rmsplit_{name}_{idx}_{rm}", extra, "rm split")
                )
    if rm_tasks:
        print(
            f"    {len(rm_tasks)} rounding-mode split queries",
            flush=True,
        )
        by_parent = {}
        for name, _, _, verdict, path in _run_batch(
            rm_tasks, base, workdir, args, args.timeout
        ):
            by_parent.setdefault(name, []).append((verdict, path))
        for name, items in by_parent.items():
            sat_paths = [path for v, path in items if v == "sat"]
            err_paths = [path for v, path in items if v == "error"]
            if sat_paths:
                final[name] = "sat"
                info[name] = ("rm split", sat_paths[0])
            elif err_paths:
                final[name] = "error"
                info[name] = ("rm split", err_paths[0])
            elif all(v == "unsat" for v, _ in items):
                final[name] = "unsat"
            else:
                bad = [(v, path) for v, path in items if v != "unsat"]
                verdict, path = max(
                    bad, key=lambda item: _verdict_priority(item[0])
                )
                final[name] = verdict
                info[name] = ("rm split", path)

    verdicts = [final.get(name, "unknown") for name, _ in direct_cases]
    if all(verdict == "unsat" for verdict in verdicts):
        return "PROVEN", []
    if any(verdict == "sat" for verdict in verdicts):
        overall = "SAT"
    elif any(verdict == "error" for verdict in verdicts):
        overall = "ERROR"
    else:
        overall = "UNKNOWN"
    details = []
    for name, _ in direct_cases:
        verdict = final.get(name, "unknown")
        if verdict == "unsat":
            continue
        mode, path = info.get(name, ("direct", None))
        details.append(f"{name}: {verdict} ({mode}) query: {path}")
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
         if split_version(v)[1].startswith("v")
         and split_version(v)[0] != "fdiv.multicycle"},
        key=version_key,
    )
    ap.add_argument("--version", default="all",
                    help="version name, e.g. fmul.v1, fadd.v1, fmuladd.v1, "
                         "or fdiv.v1 (default: all)")
    ap.add_argument("--format", choices=list(FORMATS), default="bf16")
    ap.add_argument(
        "--timeout",
        type=int,
        default=120,
        help="solver timeout in seconds (direct case queries cap at 60s)",
    )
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
    cases_group = ap.add_mutually_exclusive_group()
    cases_group.add_argument(
        "--cases",
        dest="cases",
        action="store_true",
        default=None,
        help="prove full-domain versions by splitting all input classes "
             "(default under Bitwuzla when --domain is not set)",
    )
    cases_group.add_argument(
        "--no-cases",
        dest="cases",
        action="store_false",
        help="use one full-domain query instead of case splitting",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(24, os.cpu_count() or 1),
        help="parallel queries for case splitting (default: up to 24)",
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
    if args.cases is True:
        if args.domain != "auto":
            ap.error("--cases cannot be combined with --domain")
        for v in versions:
            if not cases_eligible(v):
                ap.error(
                    "--cases supports fmuladd and fmul/fadd/fdiv v4+ "
                    f"(unsupported: {v})"
                )
    fmt_name = args.format
    failures = 0
    for version in versions:
        smt2, module, fmt = build_smt2(version, fmt_name, args.yosys)
        family, local = split_version(version)
        use_cases = args.cases is True or (
            args.cases is None
            and args.solver == "bitwuzla"
            and args.domain == "auto"
            and cases_eligible(version)
        )
        if use_cases:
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
            scope = (
                "full" if int(local[1:]) >= 4 else "supported-domain"
            )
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
