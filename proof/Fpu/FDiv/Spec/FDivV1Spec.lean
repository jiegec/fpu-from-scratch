import Fpu.Format
import Fpu.FDiv.Impl.FDivV1

/-!
# FDivV1 specification

FDivV1 divides positive normal operands and returns the positive normal
quotient truncated toward zero.  The exact quotient is

`(A / B) * 2^(expA - expB)`,

where `A = 2^mBits + manA` and `B = 2^mBits + manB` are the restored
significands.  The exponent difference `d = expA - expB` is an unbiased
difference because the biases cancel.

The hypothesis `inNormalDomain` says precisely that the exact quotient lies in
`[2^eMin, 2^(eMax + 1))`, so the truncated result is a positive normal number
and neither underflow nor overflow occurs.  This is the domain in which the
hardware is documented to be correct.
-/

namespace Fpu

/-- The exact quotient is in the normal result range: if `A >= B` its exponent
is `d`, otherwise its exponent is `d - 1`, and both must lie in
`[eMin, eMax]`. -/
def FDivV1.inNormalDomain (f : Format) (a b : BitVec f.width) : Prop :=
  let A := FDivV1.significand f a
  let B := FDivV1.significand f b
  let d : Int :=
    ((f.expField a).toNat : Int) - ((f.expField b).toNat : Int)
  (((f.eMin : Int) < d ∨ (d = (f.eMin : Int) ∧ B ≤ A)) ∧
    (d < (f.eMax : Int) + 1
      ∨ (d = (f.eMax : Int) + 1 ∧ A < B)))

/-- The unbiased exponent of the truncated normal quotient. -/
def FDivV1.specUnbiasedExp (f : Format) (a b : BitVec f.width) : Int :=
  let d : Int :=
    ((f.expField a).toNat : Int) - ((f.expField b).toNat : Int)
  if FDivV1.significand f b ≤ FDivV1.significand f a then d else d - 1

/-- The significand field obtained by truncating the exact quotient toward
zero. -/
def FDivV1.specManNat (f : Format) (a b : BitVec f.width) : Nat :=
  let A := FDivV1.significand f a
  let B := FDivV1.significand f b
  if B ≤ A then
    A * 2 ^ f.mBits / B - 2 ^ f.mBits
  else
    A * 2 ^ (f.mBits + 1) / B - 2 ^ f.mBits

/-- The mathematical specification on raw input encodings. -/
def FDivV1.spec (f : Format) (a b : BitVec f.width) : BitVec f.width :=
  let expField :=
    (FDivV1.specUnbiasedExp f a b + (f.bias : Int)).toNat
  f.pack (BitVec.ofNat 1 0)
    (BitVec.ofNat f.eBits expField)
    (BitVec.ofNat f.mBits (FDivV1.specManNat f a b))

/-- The correctness statement of FDivV1, separated from its proof. -/
def FDivV1_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    f.isPosNormal a →
    f.isPosNormal b →
    FDivV1.inNormalDomain f a b →
    FDivV1 f a b rm tm = (FDivV1.spec f a b, Flags.zero)

end Fpu
