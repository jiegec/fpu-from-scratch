import Fpu.Format
import Fpu.FMul.Spec.FMulV1Spec
import Fpu.FAdd.Spec.FAddV3Spec
import Fpu.FMul.Impl.FMulV2

/-!
# FMulV2 specification

FMulV2 computes the exact product of two normal operands, normalizes the
restored-significand product, and rounds it according to the selected
rounding mode.  Operands of either sign are supported; the result sign is
the exclusive-or of the operand signs.  Only normal results are specified,
and overflow/underflow detection and exception flags are not implemented.

The pre-rounding significand is identical to FMulV1: if the exact product
significand is `M`, then `Q = M / 2^u` with `u = log2 M - mBits` is the
normalized `(mBits + 1)`-bit significand and `R = M % 2^u` is the discarded
remainder.  Rounding adds `roundIncrement` to `Q`; a carry out of the
`(mBits + 1)`-bit significand increments the exponent by one and clears the
mantissa field.
-/

namespace Fpu

/-- Leading-bit position of the exact product relative to the result's
least-significant mantissa bit. -/
def FMulV2.specUXY (f : Format) (ma mb : BitVec f.mBits) : Nat :=
  Nat.log2 (FMulV1.exactProdXY f ma mb) - f.mBits

/-- The normalized pre-rounding `(mBits + 1)`-bit significand. -/
def FMulV2.specQXY (f : Format) (ma mb : BitVec f.mBits) : Nat :=
  FMulV1.exactProdXY f ma mb / 2 ^ FMulV2.specUXY f ma mb

/-- The discarded remainder below `specQXY`. -/
def FMulV2.specRXY (f : Format) (ma mb : BitVec f.mBits) : Nat :=
  FMulV1.exactProdXY f ma mb % 2 ^ FMulV2.specUXY f ma mb

/-- The rounded significand including the implicit leading one, before
its possible normalization carry. -/
def FMulV2.specQAfterXY (f : Format) (sign : Bool) (ma mb : BitVec f.mBits)
    (rm : RoundingMode) : Nat :=
  let q := FMulV2.specQXY f ma mb
  let r := FMulV2.specRXY f ma mb
  let u := FMulV2.specUXY f ma mb
  q + FAddV3.roundIncrement rm sign q r u

/-- The result mantissa field after rounding, without the implicit leading
one.  A carry out of the rounded significand clears the field. -/
def FMulV2.specMantXY (f : Format) (sign : Bool) (ma mb : BitVec f.mBits)
    (rm : RoundingMode) : Nat :=
  let q' := FMulV2.specQAfterXY f sign ma mb rm
  if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits

/-- The rounded biased exponent field of the product, as an integer.  The
unrounded exponent field is `ea + eb - bias + (log2 M - 2*mBits)`; rounding
adds one when the significand carries out. -/
def FMulV2.specExpXY (f : Format) (sign : Bool)
    (ea eb : BitVec f.eBits) (ma mb : BitVec f.mBits)
    (rm : RoundingMode) : Int :=
  let m := FMulV1.exactProdXY f ma mb
  let q' := FMulV2.specQAfterXY f sign ma mb rm
  ((ea.toNat : Int) + (eb.toNat : Int) - (f.bias : Int)
      + ((Nat.log2 m - 2 * f.mBits : Nat) : Int))
    + (if q' = 2 ^ (f.mBits + 1) then 1 else 0)

/-- The sign of the result is the exclusive-or of the operand signs. -/
def FMulV2.specSign (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV1.specSign f a b

/-- The rounded biased exponent field for raw encodings. -/
def FMulV2.specExp (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Int :=
  FMulV2.specExpXY f (FMulV2.specSign f a b)
    (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm

/-- The result mantissa field for raw encodings. -/
def FMulV2.specMant (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  FMulV2.specMantXY f (FMulV2.specSign f a b)
    (f.manField a) (f.manField b) rm

/-- The mathematical specification: round the exact product to the selected
rounding mode and pack a normal result. -/
def FMulV2.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  f.pack (BitVec.ofBool (FMulV2.specSign f a b))
    (BitVec.ofNat f.eBits (FMulV2.specExp f a b rm).toNat)
    (BitVec.ofNat f.mBits (FMulV2.specMant f a b rm))

/-- The correctness statement of FMulV2, separated from its proof. -/
def FMulV2_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    f.isNormal a →
    f.isNormal b →
    1 ≤ FMulV2.specExp f a b rm →
    FMulV2.specExp f a b rm ≤ ((2 ^ f.eBits - 2 : Nat) : Int) →
    FMulV2 f a b rm tm = (FMulV2.spec f a b rm, Flags.zero)

end Fpu
