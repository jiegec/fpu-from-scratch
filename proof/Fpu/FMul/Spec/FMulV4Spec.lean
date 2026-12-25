import Fpu.FMul.Spec.FMulV3Spec
import Fpu.FAdd.Impl.FAddV4
import Fpu.FMul.Impl.FMulV4

/-!
# FMulV4 specification

The finite nonzero path uses the FMulV3 exact-product rounding
specification.  When the rounded biased exponent exceeds the largest finite
exponent field, the overflow result is selected from the rounding mode and
result sign.  Canonical special-value behavior follows FMulV4: NaN results
are positive quiet NaNs, zero times infinity is invalid and becomes qNaN,
infinities propagate with the sign XOR, and zeros preserve the sign XOR.
-/

namespace Fpu

/-- Finite-path specification with overflow selection. -/
def FMulV4.finiteSpec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  let e := FMulV3.specExpInt f a b rm
  if ((2 ^ f.eBits - 2 : Nat) : Int) < e then
    FAddV4.overflowResult f (FMulV3.specSign f a b) rm
  else
    FMulV3.spec f a b rm

/-- Select the special-value result, or fall back to the finite path. -/
def FMulV4.selectSpec (f : Format) (a b : BitVec f.width)
    (_rm : RoundingMode) (finite : BitVec f.width) : BitVec f.width :=
  let sign := FMulV3.specSign f a b
  if f.isNaN a || f.isNaN b then FAddV4.qNaN f
  else if (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b) then
    FAddV4.qNaN f
  else if f.isInf a || f.isInf b then FAddV4.inf f sign
  else if f.isZero a || f.isZero b then FAddV4.zero f sign
  else finite

/-- The mathematical specification for FMulV4. -/
def FMulV4.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FMulV4.selectSpec f a b rm (FMulV4.finiteSpec f a b rm)

/-- The correctness statement of FMulV4, separated from its proof. -/
def FMulV4_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid) (_hm : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FMulV4 f a b rm tm = (FMulV4.spec f a b rm, Flags.zero)

end Fpu
