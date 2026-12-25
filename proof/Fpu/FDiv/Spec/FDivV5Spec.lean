import Fpu.FDiv.Spec.FDivV4Spec
import Fpu.FDiv.Impl.FDivV5

/-!
# FDivV5 specification

The result specification is the V4 specification.  The flag specification is
expressed from the mathematical V3 quantities: the exact quotient exponent,
the nonzero discarded remainder, and the two tininess-detection policies.
-/

namespace Fpu

/-- The remainder discarded after rounding on the finite path: normalized
remainder for normal results, scaled subnormal remainder for subnormal/zero
results. -/
def FDivV5.specRemainder (f : Format) (a b : BitVec f.width) : Nat :=
  if FDivV3.specSubnormal f a b then
    FDivV3.specSubRem f a b
  else
    FDivV3.specRem f a b

/-- Tininess after rounding, expressed from the V3 specification. -/
def FDivV5.specTinyAfterRound (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let e := FDivV3.specExpAdj f a b
  let eMin := (f.eMin : Int)
  if decide (e < eMin - 1) then true
  else if decide (eMin - 1 < e) then false
  else
    if FDivV3.specQ f a b = 2 ^ (f.mBits + 1) - 1 then
      decide (FDivV3.normalIncrement f a b rm = 0)
    else true

/-- V5 exception-flag specification. -/
def FDivV5.specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflowCond := decide (FDivV3.specExp f a b rm > 2 ^ f.eBits - 2)
  let overflow := finite && overflowCond
  let inexact := finite && (decide (FDivV5.specRemainder f a b ≠ 0)
    || overflowCond)
  let tiny :=
    match tm with
    | .before => FDivV3.specSubnormal f a b
    | .after => FDivV5.specTinyAfterRound f a b rm
  let invalid := (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isZero b) || (f.isInf a && f.isInf b)
  let divideByZero := f.isFiniteNonzeroB a && f.isZero b
  { invalid := invalid
    divideByZero := divideByZero
    overflow := overflow
    underflow := finite && inexact && tiny
    inexact := inexact }

/-- Result specification for V5. -/
def FDivV5.specResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FDivV4.spec f a b rm

/-- The mathematical V5 specification: V4 result plus V5 flags. -/
def FDivV5.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  (FDivV5.specResult f a b rm, FDivV5.specFlags f a b rm tm)

/-- The correctness statement of FDivV5, separated from its proof. -/
def FDivV5_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivV5 f a b rm tm = FDivV5.spec f a b rm tm

end Fpu
