import Fpu.FDiv.Spec.FDivV2Spec
import Fpu.FDiv.Impl.FDivV3

/-!
# FDivV3 specification

FDivV3 normalizes normal and subnormal operands to a common significand
representation `A, B in [2^mBits, 2^(mBits+1))` with unbiased exponents, then
rounds the exact quotient `(A / B) * 2^(eA - eB)` to the destination format.

For a normalized quotient exponent `e >= eMin`, the result is normal and the
normalized significand is rounded at `mBits` fractional bits.  For `e < eMin`,
the significand is aligned to the smallest subnormal quantum `2^(eMin-mBits)`;
the exact remainder over the denominator `B * 2^(eMin-e)` decides rounding,
and a rounding carry promotes the result to the smallest normal.

The domain excludes only overflow (`specExp <= 2^eBits - 2`); subnormal and
zero results are supported.
-/

namespace Fpu

/-- Whether the exponent and mantissa normalization of the RTL fits its
`SInt(eBits+1)` intermediate exponent width. -/
def FDivV3.formatFits (f : Format) : Prop :=
  f.mBits ≤ 2 ^ (f.eBits - 1) + 2

/-- The normalized significand of the truncated quotient. -/
def FDivV3.specQ (f : Format) (a b : BitVec f.width) : Nat :=
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  if B ≤ A then
    A * 2 ^ f.mBits / B
  else
    A * 2 ^ (f.mBits + 1) / B

/-- The remainder of the exact quotient significand below `specQ`. -/
def FDivV3.specRem (f : Format) (a b : BitVec f.width) : Nat :=
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  if B ≤ A then
    A * 2 ^ f.mBits % B
  else
    A * 2 ^ (f.mBits + 1) % B

/-- The unbiased exponent of the normalized truncated quotient. -/
def FDivV3.specExpAdj (f : Format) (a b : BitVec f.width) : Int :=
  let diff := FDivV3.expActual f a - FDivV3.expActual f b
  if FDivV3.manActual f b ≤ FDivV3.manActual f a then diff else diff - 1

/-- The quotient lies below the normal range. -/
def FDivV3.specSubnormal (f : Format) (a b : BitVec f.width) : Bool :=
  decide (FDivV3.specExpAdj f a b < (f.eMin : Int))

/-- Right shift aligning a subnormal result. -/
def FDivV3.specShift (f : Format) (a b : BitVec f.width) : Nat :=
  if FDivV3.specSubnormal f a b then
    ((f.eMin : Int) - FDivV3.specExpAdj f a b).toNat
  else
    0

/-- Truncated subnormal mantissa (integer in `[0, 2^mBits)`). -/
def FDivV3.specSubMan (f : Format) (a b : BitVec f.width) : Nat :=
  FDivV3.specQ f a b / 2 ^ FDivV3.specShift f a b

/-- Subnormal rounding remainder over the scaled denominator
`B * 2^shift`. -/
def FDivV3.specSubRem (f : Format) (a b : BitVec f.width) : Nat :=
  (FDivV3.specQ f a b % 2 ^ FDivV3.specShift f a b)
      * FDivV3.manActual f b
    + FDivV3.specRem f a b

/-- Subnormal rounding denominator `B * 2^shift`. -/
def FDivV3.specSubDen (f : Format) (a b : BitVec f.width) : Nat :=
  FDivV3.manActual f b * 2 ^ FDivV3.specShift f a b

/-- Quotient sign (XOR of operand signs). -/
def FDivV3.specSignOf (f : Format) (a b : BitVec f.width) : Bool :=
  (f.signField a).getLsbD 0 != (f.signField b).getLsbD 0

/-- Rounding increment for a normal result. -/
def FDivV3.normalIncrement (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  FDivV2.roundIncrement rm (FDivV3.specSignOf f a b)
    (FDivV3.manActual f b) (FDivV3.specQ f a b)
    (FDivV3.specRem f a b)

/-- Rounding increment for a subnormal or zero result. -/
def FDivV3.subnormalIncrement (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  FDivV2.roundIncrement rm (FDivV3.specSignOf f a b)
    (FDivV3.specSubDen f a b)
    (FDivV3.specSubMan f a b)
    (FDivV3.specSubRem f a b)

/-- The rounded mantissa field. -/
def FDivV3.specMantNat (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  if FDivV3.specSubnormal f a b then
    let m' := FDivV3.specSubMan f a b
      + FDivV3.subnormalIncrement f a b rm
    if m' = 2 ^ f.mBits then 0 else m'
  else
    let q' := FDivV3.specQ f a b
      + FDivV3.normalIncrement f a b rm
    if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits

/-- The rounded biased exponent field. -/
def FDivV3.specExp (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  if FDivV3.specSubnormal f a b then
    let m' := FDivV3.specSubMan f a b
      + FDivV3.subnormalIncrement f a b rm
    if m' = 2 ^ f.mBits then 1 else 0
  else
    let q' := FDivV3.specQ f a b
      + FDivV3.normalIncrement f a b rm
    let carry := if q' = 2 ^ (f.mBits + 1) then 1 else 0
    (FDivV3.specExpAdj f a b + (carry : Int)
      + (f.bias : Int)).toNat

/-- The mathematical specification on raw input encodings. -/
def FDivV3.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  f.pack (BitVec.ofBool (FDivV3.specSignOf f a b))
    (BitVec.ofNat f.eBits (FDivV3.specExp f a b rm))
    (BitVec.ofNat f.mBits (FDivV3.specMantNat f a b rm))

/-- The correctness statement of FDivV3, separated from its proof. -/
def FDivV3_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivV3.formatFits f →
    f.isFiniteNonzero a →
    f.isFiniteNonzero b →
    FDivV3.specExp f a b rm ≤ 2 ^ f.eBits - 2 →
    FDivV3 f a b rm tm = (FDivV3.spec f a b rm, Flags.zero)

end Fpu
