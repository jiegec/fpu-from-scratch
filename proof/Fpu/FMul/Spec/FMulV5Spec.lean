import Fpu.FMul.Spec.FMulV4Spec
import Fpu.FMul.Spec.FMulV3Spec
import Fpu.FMul.Impl.FMulV5

/-!
# FMulV5 specification

The result is the FMulV4 result.  The exception flags are expressed from the
FMulV3 exact-product specification: the target-quantum remainder gives
inexactness, the rounded exponent gives overflow, and the two tininess
policies select the pre- or post-rounding tiny condition.
-/

namespace Fpu

/-- The unbounded-exponent normalized significand and remainder of the exact
product (used for tininess after rounding). -/
def FMulV5.specNormalQ (f : Format) (a b : BitVec f.width) : Nat :=
  FMulV3.specM f a b / 2 ^ (Nat.log2 (FMulV3.specM f a b) - f.mBits)

def FMulV5.specNormalR (f : Format) (a b : BitVec f.width) : Nat :=
  FMulV3.specM f a b % 2 ^ (Nat.log2 (FMulV3.specM f a b) - f.mBits)

/-- Rounding increment at the unbounded-exponent precision. -/
def FMulV5.specNormalIncrement (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  FAddV3.roundIncrement rm (FMulV3.specSign f a b)
    (FMulV5.specNormalQ f a b) (FMulV5.specNormalR f a b)
    (Nat.log2 (FMulV3.specM f a b) - f.mBits)

/-- Tininess after rounding, expressed from the exact normalized product. -/
def FMulV5.specTinyAfterRound (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let e := FMulV3.specK f a b
  let eMin := (f.eMin : Int)
  if decide (e < eMin - 1) then true
  else if decide (eMin - 1 < e) then false
  else
    if FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1 then
      decide (FMulV5.specNormalIncrement f a b rm = 0)
    else true

/-- V5 exception-flag specification. -/
def FMulV5.specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflowCond := decide (((2 ^ f.eBits - 2 : Nat) : Int) <
    FMulV3.specExpInt f a b rm)
  let overflow := finite && overflowCond
  let inexact := finite && (decide (FMulV3.specR f a b ≠ 0) || overflowCond)
  let tiny :=
    match tm with
    | .before => decide (FMulV3.specK f a b < f.eMin)
    | .after => FMulV5.specTinyAfterRound f a b rm
  let invalid := (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := finite && inexact && tiny
    inexact := inexact }
 
/-- The mathematical specification for FMulV5. -/
def FMulV5.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  (FMulV4.spec f a b rm, FMulV5.specFlags f a b rm tm)

/-- The correctness statement of FMulV5, separated from its proof. -/
def FMulV5_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid) (_hm : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FMulV5 f a b rm tm = FMulV5.spec f a b rm tm

end Fpu
