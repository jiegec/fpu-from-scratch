#!/usr/bin/env python3
"""Formal checks for discovered FMul/FAdd versions.

For every selected version/format:
  1. Yosys lowers the generated SystemVerilog to SMT-LIB bit-vectors.
  2. A query is appended that compares io_res with `fp.mul` (FMul) or
     `fp.add RTZ` (FAddV1) from SMT-LIB's FloatingPoint theory.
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

Notes:
  * bf16 is tractable with Z3 4.13; the full V4/V5 bf16 proof succeeds.
  * fp16/fp32 full proofs are typically `unknown`/timeout with Z3's FP theory;
    use decomposition or a stronger FP solver for those.
  * These are conditional proofs: v1/v2/v3 have explicit domain assumptions.

Examples:
  python3 scripts/sim/formal_fp.py
  python3 scripts/sim/formal_fp.py --format bf16 --version fmul.v4
  python3 scripts/sim/formal_fp.py --version fmul.v1 --format fp16 --timeout 300
"""

import argparse
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUT = ROOT / "out" / "formal"

sys.path.insert(0, str(HERE.parent))
from versions import discover_versions, split_version, version_key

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
    if family == "fadd":
        module = f"FAddV{local[1:]}"
        build_cmd = "mill -i fpu.runMain fpu.FAdd"
    else:
        module = f"FMulV{local[1:]}"
        build_cmd = "mill -i fpu.runMain fpu.FMul"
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


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    all_versions = sorted(
        {v for v in discover_versions()
         if split_version(v)[1].startswith("v")},
        key=version_key,
    )
    ap.add_argument("--version", default="all",
                    help="version name, e.g. fmul.v1 or fadd.v1 (default: all)")
    ap.add_argument("--format", choices=list(FORMATS), default="bf16")
    ap.add_argument("--timeout", type=int, default=120, help="Z3 timeout in seconds")
    ap.add_argument("--solver", choices=["z3", "bitwuzla"], default="z3")
    ap.add_argument("--domain", choices=["auto", "normal-band"], default="auto")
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
    fmt_name = args.format
    failures = 0
    for version in versions:
        smt2, module, fmt = build_smt2(version, fmt_name, args.yosys)
        family, local = split_version(version)
        query_domain = (("normal-band" if args.domain == "auto"
                         else args.domain) if family == "fadd"
                        else args.domain)
        if family == "fadd":
            q = make_add_query(version, fmt_name, smt2, module, fmt,
                               args.timeout * 1000, fp_eq, query_domain)
        else:
            q = make_query(version, fmt_name, smt2, module, fmt,
                           args.timeout * 1000, fp_eq, query_domain)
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
        elif int(local[1:]) >= 4:
            scope = "full"
        elif local == "v3":
            scope = "supported-domain"
        else:
            scope = "conditional-band"
        try:
            if args.solver == "bitwuzla":
                cp = run([args.bitwuzla, "--lang", "smt2", qpath], timeout=args.timeout + 30)
            else:
                cp = run([args.z3, "-smt2", qpath], timeout=args.timeout + 30)
        except subprocess.TimeoutExpired:
            print(f"[formal {version} {fmt_name} {scope} {args.solver}] TIMEOUT")
            continue
        first = (cp.stdout.strip().splitlines() or ["<empty>"])[0]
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
    print("Done (unknown/timeout results are not proofs)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
