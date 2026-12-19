"""Exact IEEE-754 reference model for the floating-point test scripts.

The model works on integer mantissas and exponents (no floating-point
arithmetic), so it is exact for all formats.  It supports:

  * all five rounding modes (RNE, RTZ, RUP, RDN)
  * normal and subnormal inputs
  * normal, subnormal and zero results
  * overflow (reported as a separate category)

Categories returned by ieee_ref() are:
  "nan", "inf", "zero", "normal", "subnormal", "overflow"
"""

import math

# ---------------------------------------------------------------------------
# Formats
# ---------------------------------------------------------------------------
FMTS = {
    "fp32": dict(width=32, eBits=8, mBits=23),
    "tf32": dict(width=32, eBits=8, mBits=10),
    "fp16": dict(width=16, eBits=5, mBits=10),
    "bf16": dict(width=16, eBits=8, mBits=7),
    "fp64": dict(width=64, eBits=11, mBits=52),
}
for _f in FMTS.values():
    _f["bias"] = (1 << (_f["eBits"] - 1)) - 1
    _f["pad"] = _f["width"] - 1 - _f["eBits"] - _f["mBits"]

# ChiselEnum RoundingMode order: RNE=0, RTZ=1, RUP=2, RDN=3.
MODES = [(0, "rne"), (1, "rz"), (2, "ru"), (3, "rd"), (4, "rna")]


# ---------------------------------------------------------------------------
# Raw bit-field helpers
# ---------------------------------------------------------------------------
def fields(raw, f):
    maxe = (1 << f["eBits"]) - 1
    sign = (raw >> (f["width"] - 1)) & 1
    exp = (raw >> (f["mBits"] + f["pad"])) & maxe
    man = (raw >> f["pad"]) & ((1 << f["mBits"]) - 1)
    return sign, exp, man


def encode(sign, exp, man, f):
    return (
        (sign << (f["width"] - 1))
        | (exp << (f["mBits"] + f["pad"]))
        | (man << f["pad"])
    )


def classify(raw, f):
    maxe = (1 << f["eBits"]) - 1
    sign, exp, man = fields(raw, f)
    if exp == 0:
        kind = "zero" if man == 0 else "subnormal"
    elif exp == maxe:
        kind = "inf" if man == 0 else "nan"
    else:
        kind = "normal"
    return kind, sign, exp, man


def is_nan(raw, f):
    return classify(raw, f)[0] == "nan"


def nan_bits(f):
    return encode(0, (1 << f["eBits"]) - 1, 1 << (f["mBits"] - 1), f)


def inf_bits(sign, f):
    return encode(sign, (1 << f["eBits"]) - 1, 0, f)


def zero_bits(sign, f):
    return encode(sign, 0, 0, f)


def raw_to_float(raw, f):
    kind, sign, exp, man = classify(raw, f)
    if kind == "nan":
        return float("nan")
    if kind == "inf":
        return -math.inf if sign else math.inf
    if kind == "zero":
        return -0.0 if sign else 0.0
    if kind == "normal":
        m = (1 << f["mBits"]) | man
        e = exp - f["bias"] - f["mBits"]
    else:
        m = man
        e = 1 - f["bias"] - f["mBits"]
    v = math.ldexp(float(m), e)
    return -v if sign else v


# ---------------------------------------------------------------------------
# Exact rounding of a magnitude M * 2**E (M > 0) into the target format
# ---------------------------------------------------------------------------
def should_inc(mode, sign, rem, half, q):
    if rem == 0:
        return False
    if mode == "rz":
        return False
    if mode == "ru":
        return sign == 0
    if mode == "rd":
        return sign == 1
    if mode == "rna":
        # Round to nearest, ties away from zero.
        return rem >= half
    # RNE: round to nearest, ties to even
    return rem > half or (rem == half and (q & 1) == 1)


def round_mag(M, E, f, mode, sign):
    """Return (status, magnitude_bits), status in {"ok", "overflow"}."""
    mBits, eBits, bias = f["mBits"], f["eBits"], f["bias"]
    eMin = 1 - bias
    eMax = (1 << eBits) - 2 - bias
    max_finite = (((1 << eBits) - 2) << mBits) | ((1 << mBits) - 1)

    def overflow_bits():
        if (
            mode in ("rne", "rna")
            or (mode == "ru" and sign == 0)
            or (mode == "rd" and sign == 1)
        ):
            return "overflow", (((1 << eBits) - 1) << mBits)
        return "overflow", max_finite

    if M == 0:
        return "ok", 0

    L = M.bit_length()
    k = E + L - 1  # floor(log2(value))

    if k > eMax:
        return overflow_bits()

    if k >= eMin:
        p = mBits + 1
        shift = L - p
        if shift > 0:
            q = M >> shift
            rem = M & ((1 << shift) - 1)
            half = 1 << (shift - 1)
        else:
            q = M << (-shift) if shift < 0 else M
            rem = 0
            half = 0
        if should_inc(mode, sign, rem, half, q):
            q += 1
            if q == (1 << p):
                q >>= 1
                k += 1
                if k > eMax:
                    return overflow_bits()
        return "ok", ((k + bias) << mBits) | (q - (1 << mBits))

    # subnormal result: q = value / 2**(eMin - mBits)
    E2 = E - eMin + mBits
    if E2 >= 0:
        q = M << E2
        rem = 0
        half = 0
        shift = 0
    else:
        shift = -E2
        q = M >> shift
        rem = M & ((1 << shift) - 1)
        half = 1 << (shift - 1)
    if should_inc(mode, sign, rem, half, q):
        q += 1
    if q >= (1 << mBits):
        # rounded up to the smallest normal
        return "ok", (1 << mBits)
    if q == 0:
        return "ok", 0
    return "ok", q


# ---------------------------------------------------------------------------
# Full IEEE reference for one (a, b) pair
# ---------------------------------------------------------------------------


def _cat_from_mag(mag, f):
    if mag == 0:
        return "zero"
    if (mag >> f["mBits"]) == 0:
        return "subnormal"
    return "normal"


def ieee_ref_modes(ra, rb, f, modes):
    """Return [(category, bits), ...] for several rounding modes.

    Classifies the operands and computes the exact product only once; this is
    the hot path for check_ref.py.
    """
    ca = classify(ra, f)
    cb = classify(rb, f)
    kind_a, sign_a = ca[0], ca[1]
    kind_b, sign_b = cb[0], cb[1]

    if kind_a == "nan" or kind_b == "nan":
        out = ("nan", nan_bits(f))
        return [out for _ in modes]
    if kind_a == "inf" and kind_b == "inf":
        out = ("inf", inf_bits(sign_a ^ sign_b, f))
        return [out for _ in modes]
    if kind_a == "inf":
        if kind_b == "zero":
            out = ("nan", nan_bits(f))
        else:
            out = ("inf", inf_bits(sign_a ^ sign_b, f))
        return [out for _ in modes]
    if kind_b == "inf":
        if kind_a == "zero":
            out = ("nan", nan_bits(f))
        else:
            out = ("inf", inf_bits(sign_a ^ sign_b, f))
        return [out for _ in modes]
    if kind_a == "zero" or kind_b == "zero":
        out = ("zero", zero_bits(sign_a ^ sign_b, f))
        return [out for _ in modes]

    sign = sign_a ^ sign_b
    m = f["mBits"]
    bias = f["bias"]
    if kind_a == "normal":
        Ma = (1 << m) | ca[3]
        Ea = ca[2] - bias - m
    else:
        Ma = ca[3]
        Ea = 1 - bias - m
    if kind_b == "normal":
        Mb = (1 << m) | cb[3]
        Eb = cb[2] - bias - m
    else:
        Mb = cb[3]
        Eb = 1 - bias - m

    M = Ma * Mb
    E = Ea + Eb
    sign_bit = sign << (f["width"] - 1)
    out = []
    for mode in modes:
        status, mag = round_mag(M, E, f, mode, sign)
        bits = sign_bit | (mag << f["pad"])
        if status == "overflow":
            out.append(("overflow", bits))
        else:
            out.append((_cat_from_mag(mag, f), bits))
    return out

def ieee_ref(ra, rb, f, mode):
    ca = classify(ra, f)
    cb = classify(rb, f)

    if ca[0] == "nan" or cb[0] == "nan":
        return "nan", nan_bits(f)
    if ca[0] == "inf" and cb[0] == "inf":
        return "inf", inf_bits(ca[1] ^ cb[1], f)
    if ca[0] == "inf":
        if cb[0] == "zero":
            return "nan", nan_bits(f)
        return "inf", inf_bits(ca[1] ^ cb[1], f)
    if cb[0] == "inf":
        if ca[0] == "zero":
            return "nan", nan_bits(f)
        return "inf", inf_bits(ca[1] ^ cb[1], f)
    if ca[0] == "zero" or cb[0] == "zero":
        return "zero", zero_bits(ca[1] ^ cb[1], f)

    sign = ca[1] ^ cb[1]
    if ca[0] == "normal":
        Ma = (1 << f["mBits"]) | ca[3]
        Ea = ca[2] - f["bias"] - f["mBits"]
    else:
        Ma = ca[3]
        Ea = 1 - f["bias"] - f["mBits"]
    if cb[0] == "normal":
        Mb = (1 << f["mBits"]) | cb[3]
        Eb = cb[2] - f["bias"] - f["mBits"]
    else:
        Mb = cb[3]
        Eb = 1 - f["bias"] - f["mBits"]

    status, mag = round_mag(Ma * Mb, Ea + Eb, f, mode, sign)
    bits = (sign << (f["width"] - 1)) | (mag << f["pad"])
    if status == "overflow":
        return "overflow", bits
    return classify(bits, f)[0], bits


# ---------------------------------------------------------------------------
# Helpers used by the vector generators
# ---------------------------------------------------------------------------
def finite_me(raw, f):
    """(mantissa, exponent) for a finite non-zero value, else None."""
    kind, sign, exp, man = classify(raw, f)
    m, bias = f["mBits"], f["bias"]
    if kind == "normal":
        return (1 << m) | man, exp - bias - m
    if kind == "subnormal":
        return man, 1 - bias - m
    return None


def product_exponent(ra, rb, f):
    """Exponent of the exact product, or None for special inputs."""
    va = finite_me(ra, f)
    vb = finite_me(rb, f)
    if va is None or vb is None:
        return None
    M = va[0] * vb[0]
    if M == 0:
        return None
    return va[1] + vb[1] + M.bit_length() - 1




def _finite_me_signed(raw, f):
    """Return (sign, mantissa, exponent) for a finite non-zero value."""
    kind, sign, exp, man = classify(raw, f)
    if kind in ("zero", "inf", "nan"):
        return None
    m, bias = f["mBits"], f["bias"]
    if kind == "normal":
        return sign, (1 << m) | man, exp - bias - m
    return sign, man, 1 - bias - m



def is_snan(raw, f):
    """Return True for a signaling NaN."""
    kind, sign, exp, man = classify(raw, f)
    if kind != "nan" or man == 0:
        return False
    return ((man >> (f["mBits"] - 1)) & 1) == 0


def _same_rounded_mag(M, E, mag, f):
    """Check whether exact M*2**E equals the rounded magnitude field."""
    if mag == 0:
        return M == 0
    m = f["mBits"]
    field = mag >> m
    if field == 0:
        full = mag
        e = 1 - f["bias"] - m
    else:
        full = (1 << m) | (mag & ((1 << m) - 1))
        e = field - f["bias"] - m
    if E == e:
        return M == full
    if E > e:
        return (M << (E - e)) == full
    return M == (full << (e - E))


def _round_unbounded(M, E, f, mode, sign):
    """Round M*2**E to mBits+1 significant bits with an unbounded exponent.

    Returns (rounded mantissa, floor(log2(rounded value))).
    """
    assert M > 0
    p = f["mBits"] + 1
    k = E + M.bit_length() - 1
    shift = M.bit_length() - p
    if shift > 0:
        q = M >> shift
        rem = M & ((1 << shift) - 1)
        half = 1 << (shift - 1)
    elif shift < 0:
        q = M << -shift
        rem = 0
        half = 0
    else:
        q = M
        rem = 0
        half = 0
    if should_inc(mode, sign, rem, half, q):
        q += 1
    if q == (1 << p):
        q >>= 1
        k += 1
    return q, k


def _ratio_round_exponent(num, den, E, f, mode, sign):
    """Exponent of the quotient rounded to p bits with an unbounded exponent."""
    p = f["mBits"] + 1
    k = E + _floor_log2_ratio(num, den)
    shift = E + p - 1 - k
    if shift >= 0:
        q, rem = divmod(num << shift, den)
        denom = den
    else:
        denom = den << -shift
        q, rem = divmod(num, denom)
    if _ratio_should_inc(mode, sign, q, rem, denom):
        q += 1
    if q == (1 << p):
        k += 1
    return k


def _overflow_mag(mode, sign, f):
    """Magnitude of the overflow result for a rounding mode."""
    if (
        mode in ("rne", "rna")
        or (mode == "ru" and sign == 0)
        or (mode == "rd" and sign == 1)
    ):
        return ((1 << f["eBits"]) - 1) << f["mBits"]
    return (
        (((1 << f["eBits"]) - 2) << f["mBits"])
        | ((1 << f["mBits"]) - 1)
    )


def _floor_log2_ratio(num, den):
    """Return floor(log2(num / den)) for positive integers."""
    diff = num.bit_length() - den.bit_length()
    if diff >= 0:
        if num >= (den << diff):
            return diff
    elif (num << -diff) >= den:
        return diff
    return diff - 1


def quotient_exponent(ra, rb, f):
    """Exponent of the exact quotient, or None for special inputs."""
    va = finite_me(ra, f)
    vb = finite_me(rb, f)
    if va is None or vb is None:
        return None
    Ma, Ea = va
    Mb, Eb = vb
    return Ea - Eb + _floor_log2_ratio(Ma, Mb)


def _ratio_should_inc(mode, sign, q, rem, den):
    """Rounding decision for an exact quotient q + rem/den."""
    if rem == 0:
        return False
    if mode == "rz":
        return False
    if mode == "ru":
        return sign == 0
    if mode == "rd":
        return sign == 1
    twice = rem << 1
    if mode == "rna":
        return twice >= den
    return twice > den or (twice == den and (q & 1) == 1)


def round_ratio(num, den, E, f, mode, sign):
    """Round the exact value (num / den) * 2**E into format f.

    Returns (status, magnitude_bits, inexact, tiny_before, tiny_after), where
    status is "ok" or "overflow".
    """
    assert num > 0 and den > 0
    mBits, bias = f["mBits"], f["bias"]
    eMin = 1 - bias
    eMax = (1 << f["eBits"]) - 2 - bias
    k = E + _floor_log2_ratio(num, den)

    if k > eMax:
        return "overflow", _overflow_mag(mode, sign, f), True, False, False

    if k >= eMin:
        p = mBits + 1
        shift = E + p - 1 - k
        if shift >= 0:
            q, rem = divmod(num << shift, den)
            denom = den
        else:
            denom = den << -shift
            q, rem = divmod(num, denom)
        if _ratio_should_inc(mode, sign, q, rem, denom):
            q += 1
        if q == (1 << p):
            q >>= 1
            k += 1
            if k > eMax:
                return (
                    "overflow", _overflow_mag(mode, sign, f), True,
                    False, False,
                )
        mag = ((k + bias) << mBits) | (q - (1 << mBits))
        return "ok", mag, rem != 0, False, False

    # Subnormal result: round onto the fixed quantum 2**(eMin - mBits).
    shift = E - eMin + mBits
    if shift >= 0:
        q, rem = divmod(num << shift, den)
        denom = den
    else:
        denom = den << -shift
        q, rem = divmod(num, denom)
    if _ratio_should_inc(mode, sign, q, rem, denom):
        q += 1
    tiny_after = _ratio_round_exponent(num, den, E, f, mode, sign) < eMin
    return "ok", q, rem != 0, True, tiny_after


def add_flags(ra, rb, f, mode, tininess="after"):
    """Return (invalid, overflow, underflow, inexact) for one FP add."""
    kind_a, sign_a = classify(ra, f)[:2]
    kind_b, sign_b = classify(rb, f)[:2]

    invalid = is_snan(ra, f) or is_snan(rb, f)
    if kind_a == "nan" or kind_b == "nan":
        return (invalid, False, False, False)
    if kind_a == "inf" and kind_b == "inf":
        if sign_a != sign_b:
            return (True, False, False, False)
        return (False, False, False, False)
    if kind_a == "inf" or kind_b == "inf":
        return (False, False, False, False)
    if kind_a == "zero" and kind_b == "zero":
        return (False, False, False, False)
    if kind_a == "zero" or kind_b == "zero":
        return (False, False, False, False)

    va = _finite_me_signed(ra, f)
    vb = _finite_me_signed(rb, f)
    sign_a, Ma, Ea = va
    sign_b, Mb, Eb = vb
    E = min(Ea, Eb)
    A = Ma << (Ea - E)
    B = Mb << (Eb - E)
    if sign_a == sign_b:
        sign, M = sign_a, A + B
    elif A > B:
        sign, M = sign_a, A - B
    elif B > A:
        sign, M = sign_b, B - A
    else:
        return (False, False, False, False)

    status, mag = round_mag(M, E, f, mode, sign)
    overflow = status == "overflow"
    inexact = overflow or not _same_rounded_mag(M, E, mag, f)
    if overflow:
        return (False, True, False, True)

    eMin = 1 - f["bias"]
    L = M.bit_length()
    k = E + L - 1
    tiny_before = (k < eMin) or (
        k == eMin and M < (1 << (eMin - E))
    )
    tiny_after = _round_unbounded(M, E, f, mode, sign)[1] < eMin
    tiny = tiny_after if tininess == "after" else tiny_before
    underflow = tiny and inexact
    return (False, False, underflow, inexact)


def _fma_core(ra, rb, rc, f, mode, tininess="after"):
    """Exact FMA result and flags for one rounding mode."""
    ca = classify(ra, f)
    cb = classify(rb, f)
    cc = classify(rc, f)
    kind_a, sign_a = ca[0], ca[1]
    kind_b, sign_b = cb[0], cb[1]
    kind_c, sign_c = cc[0], cc[1]
    any_nan = kind_a == "nan" or kind_b == "nan" or kind_c == "nan"
    any_snan = is_snan(ra, f) or is_snan(rb, f) or is_snan(rc, f)
    invalid_mul = (kind_a == "inf" and kind_b == "zero") or (
        kind_a == "zero" and kind_b == "inf"
    )
    res_sign = sign_a ^ sign_b

    if any_nan:
        flags = (any_snan or invalid_mul, False, False, False)
        return "nan", nan_bits(f), flags
    if invalid_mul:
        return "nan", nan_bits(f), (True, False, False, False)

    if kind_a == "inf" or kind_b == "inf":
        if kind_c == "inf":
            if res_sign == sign_c:
                return "inf", inf_bits(res_sign, f), (False, False, False, False)
            return "nan", nan_bits(f), (True, False, False, False)
        return "inf", inf_bits(res_sign, f), (False, False, False, False)
    if kind_c == "inf":
        return "inf", inf_bits(sign_c, f), (False, False, False, False)

    product_zero = kind_a == "zero" or kind_b == "zero"
    if product_zero:
        if kind_c == "zero":
            if res_sign == sign_c:
                out_sign = res_sign
            else:
                out_sign = 1 if mode == "rd" else 0
            return (
                "zero", zero_bits(out_sign, f),
                (False, False, False, False),
            )
        return kind_c, rc, (False, False, False, False)

    Ma, Ea = finite_me(ra, f)
    Mb, Eb = finite_me(rb, f)
    Mp, Ep = Ma * Mb, Ea + Eb
    if kind_c == "zero":
        sign, M, E = res_sign, Mp, Ep
    else:
        Mc, Ec = finite_me(rc, f)
        common = min(Ep, Ec)
        product_term = Mp << (Ep - common)
        addend_term = Mc << (Ec - common)
        if res_sign == 0:
            exact = product_term
        else:
            exact = -product_term
        if sign_c == 0:
            exact += addend_term
        else:
            exact -= addend_term
        if exact == 0:
            out_sign = 1 if mode == "rd" else 0
            return (
                "zero", zero_bits(out_sign, f),
                (False, False, False, False),
            )
        sign = 1 if exact < 0 else 0
        M, E = abs(exact), common

    status, mag = round_mag(M, E, f, mode, sign)
    bits = (sign << (f["width"] - 1)) | (mag << f["pad"])
    if status == "overflow":
        return (
            "overflow", bits, (False, True, False, True)
        )

    inexact = not _same_rounded_mag(M, E, mag, f)
    eMin = 1 - f["bias"]
    tiny_before = (E + M.bit_length() - 1) < eMin
    tiny_after = _round_unbounded(M, E, f, mode, sign)[1] < eMin
    tiny = tiny_after if tininess == "after" else tiny_before
    underflow = tiny and inexact
    return (
        _cat_from_mag(mag, f), bits,
        (False, False, underflow, inexact),
    )


def ieee_fma_modes(ra, rb, rc, f, modes):
    """Exact IEEE-754 fused multiply-add for all rounding modes."""
    return [
        (cat, bits)
        for cat, bits, _ in (
            _fma_core(ra, rb, rc, f, mode) for mode in modes
        )
    ]


def fma_flags(ra, rb, rc, f, mode, tininess="after"):
    """Return (invalid, overflow, underflow, inexact) for one FMA."""
    return _fma_core(ra, rb, rc, f, mode, tininess)[2]


def _div_core(ra, rb, f, mode, tininess="after"):
    """Exact division result and flags for one rounding mode."""
    ca = classify(ra, f)
    cb = classify(rb, f)
    kind_a, sign_a = ca[0], ca[1]
    kind_b, sign_b = cb[0], cb[1]
    sign = sign_a ^ sign_b
    any_nan = kind_a == "nan" or kind_b == "nan"
    any_snan = is_snan(ra, f) or is_snan(rb, f)

    if any_nan:
        return (
            "nan", nan_bits(f),
            (any_snan, False, False, False, False),
        )
    if (kind_a == "inf" and kind_b == "inf") or (
        kind_a == "zero" and kind_b == "zero"
    ):
        return (
            "nan", nan_bits(f),
            (True, False, False, False, False),
        )
    if kind_a == "inf":
        return (
            "inf", inf_bits(sign, f),
            (False, False, False, False, False),
        )
    if kind_b == "inf":
        return (
            "zero", zero_bits(sign, f),
            (False, False, False, False, False),
        )
    if kind_b == "zero":
        return (
            "inf", inf_bits(sign, f),
            (False, True, False, False, False),
        )
    if kind_a == "zero":
        return (
            "zero", zero_bits(sign, f),
            (False, False, False, False, False),
        )

    Ma, Ea = finite_me(ra, f)
    Mb, Eb = finite_me(rb, f)
    status, mag, inexact, tiny_before, tiny_after = round_ratio(
        Ma, Mb, Ea - Eb, f, mode, sign
    )
    bits = (sign << (f["width"] - 1)) | (mag << f["pad"])
    if status == "overflow":
        return (
            "overflow", bits,
            (False, False, True, False, True),
        )
    tiny = tiny_after if tininess == "after" else tiny_before
    underflow = tiny and inexact
    return (
        _cat_from_mag(mag, f), bits,
        (False, False, False, underflow, inexact),
    )


def ieee_div_modes(ra, rb, f, modes):
    """Exact IEEE-754 division for all rounding modes."""
    return [
        (cat, bits)
        for cat, bits, _ in (
            _div_core(ra, rb, f, mode) for mode in modes
        )
    ]


def div_flags(ra, rb, f, mode, tininess="after"):
    """Return (invalid, divideByZero, overflow, underflow, inexact)."""
    return _div_core(ra, rb, f, mode, tininess)[2]


def ieee_add_modes(ra, rb, f, modes):
    """Exact IEEE-754 addition for all input classes and rounding modes."""
    ca = classify(ra, f)
    cb = classify(rb, f)
    kind_a, sign_a = ca[0], ca[1]
    kind_b, sign_b = cb[0], cb[1]

    if kind_a == "nan" or kind_b == "nan":
        return [("nan", nan_bits(f)) for _ in modes]

    if kind_a == "inf" and kind_b == "inf":
        if sign_a != sign_b:
            return [("nan", nan_bits(f)) for _ in modes]
        return [("inf", inf_bits(sign_a, f)) for _ in modes]
    if kind_a == "inf":
        return [("inf", inf_bits(sign_a, f)) for _ in modes]
    if kind_b == "inf":
        return [("inf", inf_bits(sign_b, f)) for _ in modes]

    if kind_a == "zero" and kind_b == "zero":
        sign = sign_a if sign_a == sign_b else 0
        out = []
        for mode in modes:
            zsign = 1 if (sign_a != sign_b and mode == "rd") else sign
            out.append(("zero", zero_bits(zsign, f)))
        return out
    if kind_a == "zero":
        return [("zero", rb) if kind_b == "zero" else
                (classify(rb, f)[0], rb) for _ in modes]
    if kind_b == "zero":
        return [(classify(ra, f)[0], ra) for _ in modes]

    va = _finite_me_signed(ra, f)
    vb = _finite_me_signed(rb, f)
    sign_a, Ma, Ea = va
    sign_b, Mb, Eb = vb
    E = min(Ea, Eb)
    A = Ma << (Ea - E)
    B = Mb << (Eb - E)
    if sign_a == sign_b:
        sign, M = sign_a, A + B
    elif A > B:
        sign, M = sign_a, A - B
    elif B > A:
        sign, M = sign_b, B - A
    else:
        # Exact cancellation: IEEE gives +0 except roundTowardNegative.
        out = []
        for mode in modes:
            out.append(("zero", zero_bits(1 if mode == "rd" else 0, f)))
        return out

    out = []
    for mode in modes:
        status, mag = round_mag(M, E, f, mode, sign)
        bits = (sign << (f["width"] - 1)) | (mag << f["pad"])
        if status == "overflow":
            out.append(("overflow", bits))
        else:
            out.append((_cat_from_mag(mag, f), bits))
    return out


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------
def model_selftest():
    fp32 = FMTS["fp32"]
    fp16 = FMTS["fp16"]
    m, bias = fp32["mBits"], fp32["bias"]
    one = encode(0, bias, 0, fp32)
    assert ieee_ref(one, one, fp32, "rz")[1] == one

    # 1.5 * 1.5 = 2.25
    a = encode(0, bias, 1 << (m - 1), fp32)
    assert ieee_ref(a, a, fp32, "rz")[1] == encode(0, bias + 1, 1 << (m - 3), fp32)

    # min normal * 0.5 -> fp32 subnormal 0x00400000
    assert (
        ieee_ref(encode(0, 1, 0, fp32), encode(0, bias - 1, 0, fp32), fp32, "rz")[1]
        == 0x00400000
    )

    # exact tie: 1.5 * (1 + 3*2^-23); RNE -> even (0x3fc00004), RUP -> 0x3fc00005
    tie_a = encode(0, bias, 0x400000, fp32)
    tie_b = encode(0, bias, 3, fp32)
    assert ieee_ref(tie_a, tie_b, fp32, "rne")[1] == 0x3FC00004
    assert ieee_ref(tie_a, tie_b, fp32, "ru")[1] == 0x3FC00005

    # fp16 smallest subnormal * 1.0
    one16 = encode(0, fp16["bias"], 0, fp16)
    assert ieee_ref(encode(0, 0, 1, fp16), one16, fp16, "rz")[1] == 0x0001

    # fp64: 1.0 * 1.0 and the qNaN mantissa MSB (1 << 51).
    fp64 = FMTS["fp64"]
    one64 = encode(0, fp64["bias"], 0, fp64)
    assert ieee_ref(one64, one64, fp64, "rne")[1] == one64
    assert nan_bits(fp64) == 0x7FF8000000000000
    return True
