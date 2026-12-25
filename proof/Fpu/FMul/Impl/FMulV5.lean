import Fpu.FMul.Impl.FMulV4
import Fpu.FMul.Spec.FMulV3Spec

/-!
# FMulV5 algorithm model

FMulV5 keeps the FMulV4 result path (including canonical special values and
overflow selection) and adds IEEE-754 exception flags.  The flag logic is
transcribed from `fpu/src/fpu/FMulV5.scala`.
-/

namespace Fpu

/-- Step-3 normalized exponent of the finite nonzero datapath. -/
def FMulV5.step3ExpMulAdjOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  FMulV3.expMulAdjOf f
    ((FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b))).getLsbD
      (2 * f.mBits + 1))
    (FMulV3.expMulOf f
      (FMulV3.expActualOf f (f.expField a) (f.manField a))
      (FMulV3.expActualOf f (f.expField b) (f.manField b)))

/-- Step-3 truncated mantissa. -/
def FMulV5.step3ManOf (f : Format) (a b : BitVec f.width) : BitVec f.mBits :=
  FMulV2.resManOf f
    (FMulV3.mulOf f
      (FMulV3.manActualOf f (f.expField a) (f.manField a))
      (FMulV3.manActualOf f (f.expField b) (f.manField b)))

/-- Step-3 round bit. -/
def FMulV5.step3RoundBitOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV2.roundBitOf f
    (FMulV3.mulOf f
      (FMulV3.manActualOf f (f.expField a) (f.manField a))
      (FMulV3.manActualOf f (f.expField b) (f.manField b)))

/-- Step-3 sticky bit. -/
def FMulV5.step3StickyBitOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV2.stickyBitOf f
    (FMulV3.mulOf f
      (FMulV3.manActualOf f (f.expField a) (f.manField a))
      (FMulV3.manActualOf f (f.expField b) (f.manField b)))

/-- Whether the exact product is below twice the smallest normal. -/
def FMulV5.outputSubnormalOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV3.outputSubnormalOf f (FMulV5.step3ExpMulAdjOf f a b)

/-- Round bit after the subnormal right shift when the product is below
the normal range; otherwise the step-3 round bit. -/
def FMulV5.roundAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  if FMulV5.outputSubnormalOf f a b then
    FMulV3.roundBitAfterShiftOf f (FMulV5.step3ExpMulAdjOf f a b)
      (FMulV5.step3ManOf f a b)
  else
    FMulV5.step3RoundBitOf f a b

/-- Sticky bit after the subnormal right shift, or the step-3 sticky bit. -/
def FMulV5.stickyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  if FMulV5.outputSubnormalOf f a b then
    FMulV3.stickyBitAfterShiftOf f (FMulV5.step3RoundBitOf f a b)
      (FMulV5.step3StickyBitOf f a b) (FMulV5.step3ExpMulAdjOf f a b)
      (FMulV5.step3ManOf f a b)
  else
    FMulV5.step3StickyBitOf f a b

/-- Hardware tininess-after-rounding signal, computed from step 3. -/
def FMulV5.tinyAfterRoundOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let e := (FMulV5.step3ExpMulAdjOf f a b).toInt
  let eMin := (f.eMin : Int)
  if decide (e < eMin - 1) then true
  else if decide (eMin - 1 < e) then false
  else
    if (FMulV5.step3ManOf f a b).toNat = 2 ^ f.mBits - 1 then
      ! FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          (FMulV5.step3RoundBitOf f a b) (FMulV5.step3StickyBitOf f a b)
          ((FMulV5.step3ManOf f a b).getLsbD 0)
    else true

/-- Whether the rounded finite-path exponent overflows. -/
def FMulV5.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide (f.eMax <
    (FMulV4.finiteOf f (FMulV3.specSign f a b)
      (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt)

/-- Exception flags raised by FMulV5. -/
def FMulV5.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FMulV5.overflowOf f a b rm
  let discard := FMulV5.roundAfterShiftOf f a b || FMulV5.stickyAfterShiftOf f a b
  let inexact := finite && (discard || FMulV5.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FMulV5.outputSubnormalOf f a b
    | .after => FMulV5.tinyAfterRoundOf f a b rm
  let underflow := finite && inexact && tiny
  let invalid := (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := underflow
    inexact := inexact }
 
/-- Bit-accurate model of FMulV5: the FMulV4 result plus V5 flags. -/
def FMulV5 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  ((FMulV4 f a b rm tm).1, FMulV5.flags f a b rm tm)

end Fpu
