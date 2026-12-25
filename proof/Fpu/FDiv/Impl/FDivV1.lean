import Fpu.Format

/-!
# FDivV1 algorithm model

This is a bit-accurate Lean transcription of `fpu/src/fpu/FDivV1.scala`.
FDivV1 handles positive normal operands and positive normal results, uses
round-toward-zero, ignores the rounding-mode and tininess-mode ports, and
leaves all exception flags clear.

The restoring-division loop is written as a natural-number recurrence.  The
proof file relates this recurrence to the bit-level shifts, comparisons, and
subtractions in the Chisel source: the remainder always stays below the
divisor, so truncating it to `mBits + 1` bits never loses information.
-/

namespace Fpu

/-- The restored significand `2^mBits + mantissa`. -/
def FDivV1.significand (f : Format) (x : BitVec f.width) : Nat :=
  2 ^ f.mBits + (f.manField x).toNat

/-- One restoring-division step on a natural-number remainder `r` and divisor
`b`.  The first component is the new remainder and the second is the quotient
bit `q = (2 * r >= b)`. -/
def FDivV1.divStep (b r : Nat) : Nat × Bool :=
  if b ≤ 2 * r then (2 * r - b, true) else (2 * r, false)

/-- `n` restoring-division iterations.  The accumulator `q` is the quotient
word produced so far; each step appends one quotient bit. -/
def FDivV1.divLoop (b : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, r, q => (r, q)
  | n + 1, r, q =>
      let s := FDivV1.divStep b r
      FDivV1.divLoop b n s.1 (2 * q + if s.2 then 1 else 0)

/-- The `(mBits + 2)`-bit quotient word `q0..q(mBits + 1)`, interpreted as a
natural number.  The first bit `q0` is the integer bit `(A >= B)`, and the
loop appends `mBits + 1` fractional quotient bits. -/
def FDivV1.quotient (f : Format) (a b : BitVec f.width) : Nat :=
  let A := FDivV1.significand f a
  let B := FDivV1.significand f b
  let first := if B ≤ A then (A - B, true) else (A, false)
  (FDivV1.divLoop B (f.mBits + 1) first.1
    (if first.2 then 1 else 0)).2

/-- The high bit `q0` of the quotient word, i.e. the normalized MSB used by
the hardware. -/
def FDivV1.msb (f : Format) (a b : BitVec f.width) : Bool :=
  (BitVec.ofNat (f.mBits + 2) (FDivV1.quotient f a b)).getLsbD (f.mBits + 1)

/-- The normalized mantissa field: `q1..q(mBits)` when `q0 = 1`, and
`q2..q(mBits + 1)` otherwise. -/
def FDivV1.resManOf (f : Format) (a b : BitVec f.width) : BitVec f.mBits :=
  let q := BitVec.ofNat (f.mBits + 2) (FDivV1.quotient f a b)
  if q.getLsbD (f.mBits + 1)
    then q.extractLsb' 1 f.mBits
    else q.extractLsb' 0 f.mBits

/-- The difference of the unbiased exponents, in the `eBits`-wide modular
representation used by the hardware. -/
def FDivV1.expDiffOf (f : Format) (a b : BitVec f.width) : BitVec f.eBits :=
  f.expActual (f.expField a) - f.expActual (f.expField b)

/-- The adjusted unbiased exponent, after the optional normalization shift. -/
def FDivV1.expAdjOf (f : Format) (a b : BitVec f.width) : BitVec f.eBits :=
  if FDivV1.msb f a b then
    FDivV1.expDiffOf f a b
  else
    FDivV1.expDiffOf f a b - BitVec.ofNat f.eBits 1

/-- The biased exponent field of the result. -/
def FDivV1.resExpOf (f : Format) (a b : BitVec f.width) : BitVec f.eBits :=
  FDivV1.expAdjOf f a b + BitVec.ofNat f.eBits f.bias

/-- Bit-accurate model of FDivV1.  The result is always positive, rounding is
toward zero, and all exception flags are clear. -/
def FDivV1 (f : Format) (a b : BitVec f.width)
    (_rm : RoundingMode) (_tm : TininessMode) : BitVec f.width × Flags :=
  let resSign := BitVec.ofNat 1 0
  (f.pack resSign (FDivV1.resExpOf f a b) (FDivV1.resManOf f a b), Flags.zero)

end Fpu
