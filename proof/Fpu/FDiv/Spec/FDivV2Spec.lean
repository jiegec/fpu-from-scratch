import Fpu.FDiv.Spec.FDivV1Spec
import Fpu.FDiv.Impl.FDivV2

/-!
# FDivV2 specification

FDivV2 divides two finite normal operands of either sign and rounds the normal
quotient according to the selected rounding mode.  The exact quotient is

`(A / B) * 2^(expA - expB)`

with restored significands `A = 2^mBits + manA` and `B = 2^mBits + manB`.
The truncation position is the leading-bit position of the quotient, so the
normalized significand in `[2^mBits, 2^(mBits + 1))` and its remainder over
`B` determine all five rounding decisions.

The domain `inDomain` requires the exact quotient to be in the normal result
range and the rounded result to remain a normal number.  This excludes both
underflow and overflow.
-/

namespace Fpu

/-- A finite normal operand of either sign: exponent field in `[1, 2^eBits-2]`. -/
def FDivV2.isNormalOperand (f : Format) (x : BitVec f.width) : Prop :=
  1 ≤ (f.expField x).toNat ∧ (f.expField x).toNat ≤ 2 ^ f.eBits - 2

/-- Normalized significand of the exact quotient (truncated), an integer in
`[2^mBits, 2^(mBits+1))`. -/
def FDivV2.specQ (f : Format) (a b : BitVec f.width) : Nat :=
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  if B ≤ A then
    A * 2 ^ f.mBits / B
  else
    A * 2 ^ (f.mBits + 1) / B

/-- Remainder of the exact significand after truncating to `specQ`. -/
def FDivV2.specRem (f : Format) (a b : BitVec f.width) : Nat :=
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  if B ≤ A then
    A * 2 ^ f.mBits % B
  else
    A * 2 ^ (f.mBits + 1) % B

/-- Mathematical rounding decision from the exact remainder `rem / B` and the
truncated significand LSB.  The operand sign selects the directed modes. -/
def FDivV2.roundIncrementBool (rm : RoundingMode) (sign : Bool)
    (B q rem : Nat) : Bool :=
  let twice := 2 * rem
  match rm with
  | .RNE =>
      if twice < B then false
      else if twice = B then decide (q % 2 = 1)
      else true
  | .RNA => decide (B ≤ twice)
  | .RTZ => false
  | .RUP => if sign then false else decide (0 < rem)
  | .RDN => if sign then decide (0 < rem) else false

/-- The rounding increment as a natural number 0 or 1. -/
def FDivV2.roundIncrement (rm : RoundingMode) (sign : Bool)
    (B q rem : Nat) : Nat :=
  if FDivV2.roundIncrementBool rm sign B q rem then 1 else 0

/-- Sign of the quotient: XOR of the operand signs. -/
def FDivV2.specSignOf (f : Format) (a b : BitVec f.width) : Bool :=
  (f.signField a).getLsbD 0 != (f.signField b).getLsbD 0

/-- The incremented significand before normalizing a possible carry. -/
def FDivV2.specRoundedQ (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  let B := FDivV2.significand f b
  let q := FDivV2.specQ f a b
  let rem := FDivV2.specRem f a b
  q + FDivV2.roundIncrement rm (FDivV2.specSignOf f a b) B q rem

/-- Mantissa field after rounding and carry normalization. -/
def FDivV2.specMantNat (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  let q' := FDivV2.specRoundedQ f a b rm
  if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits

/-- Biased exponent field of the rounded result. -/
def FDivV2.specExp (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  let q' := FDivV2.specRoundedQ f a b rm
  let carry := if q' = 2 ^ (f.mBits + 1) then 1 else 0
  let e := FDivV1.specUnbiasedExp f a b + (carry : Int)
  (e + (f.bias : Int)).toNat

/-- The mathematical specification on raw input encodings. -/
def FDivV2.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  f.pack (BitVec.ofBool (FDivV2.specSignOf f a b))
    (BitVec.ofNat f.eBits (FDivV2.specExp f a b rm))
    (BitVec.ofNat f.mBits (FDivV2.specMantNat f a b rm))

/-- Supported domain: the exact quotient has a normal exponent position and
the rounded result is a normal number (neither underflow nor overflow). -/
def FDivV2.inDomain (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Prop :=
  FDivV1.inNormalDomain f a b
    ∧ 1 ≤ FDivV2.specExp f a b rm
    ∧ FDivV2.specExp f a b rm ≤ 2 ^ f.eBits - 2

/-- The correctness statement of FDivV2, separated from its proof. -/
def FDivV2_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivV2.isNormalOperand f a →
    FDivV2.isNormalOperand f b →
    FDivV2.inDomain f a b rm →
    FDivV2 f a b rm tm = (FDivV2.spec f a b rm, Flags.zero)

end Fpu
