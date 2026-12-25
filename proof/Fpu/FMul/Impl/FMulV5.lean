import Fpu.FMul.Impl.FMulV4
import Fpu.FMul.Spec.FMulV3Spec

/-!
# FMulV5 algorithm model

FMulV5 keeps the FMulV4 result path (including canonical special values and
overflow selection) and adds IEEE-754 exception flags.  The flag logic is
transcribed from `fpu/src/fpu/FMulV5.scala`.

## Step map (Chisel -> Lean)

- `step1`/`step2`: shared with `FMulV4` (`manActual`, `expActual`, `mul`,
  `expMul`).
- `step3`: `step3ExpMulAdjOf`, `step3ResManOf`, `step3RoundBitOf`,
  `step3StickyBitOf`.
- `step4`: `outputSubnormalOf`, `roundBitAfterShiftOf`, `stickyBitAfterShiftOf`
  (the exponent/mantissa results themselves come from `FMulV4`).
- `step5`: `FAddV2.roundingLogic` (shared with `FMulV4`).
- `step6`: `tinyAfterRoundOf`, `overflowOf`, `flags`, result from `FMulV4`.
-/

namespace Fpu

/-! ## step 3: normalize the product and extract RS bits -/

/-- Step-3 normalized exponent `expMulAdj`. -/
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

/-- Step-3 `resMan`. -/
def FMulV5.step3ResManOf (f : Format) (a b : BitVec f.width) : BitVec f.mBits :=
  FMulV2.resManOf f
    (FMulV3.mulOf f
      (FMulV3.manActualOf f (f.expField a) (f.manField a))
      (FMulV3.manActualOf f (f.expField b) (f.manField b)))

/-- Step-3 `roundBit`. -/
def FMulV5.step3RoundBitOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV2.roundBitOf f
    (FMulV3.mulOf f
      (FMulV3.manActualOf f (f.expField a) (f.manField a))
      (FMulV3.manActualOf f (f.expField b) (f.manField b)))

/-- Step-3 `stickyBit`. -/
def FMulV5.step3StickyBitOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV2.stickyBitOf f
    (FMulV3.mulOf f
      (FMulV3.manActualOf f (f.expField a) (f.manField a))
      (FMulV3.manActualOf f (f.expField b) (f.manField b)))

/-! ## step 4: subnormal right shift -/

/-- Step-4 `outputSubnormal`. -/
def FMulV5.outputSubnormalOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV3.outputSubnormalOf f (FMulV5.step3ExpMulAdjOf f a b)

/-- Step-4 `roundBitAfterShift` when the product is below
the normal range; otherwise the step-3 round bit. -/
def FMulV5.roundBitAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  if FMulV5.outputSubnormalOf f a b then
    FMulV3.roundBitAfterShiftOf f (FMulV5.step3ExpMulAdjOf f a b)
      (FMulV5.step3ResManOf f a b)
  else
    FMulV5.step3RoundBitOf f a b

/-- Step-4 `stickyBitAfterShift`. -/
def FMulV5.stickyBitAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  if FMulV5.outputSubnormalOf f a b then
    FMulV3.stickyBitAfterShiftOf f (FMulV5.step3RoundBitOf f a b)
      (FMulV5.step3StickyBitOf f a b) (FMulV5.step3ExpMulAdjOf f a b)
      (FMulV5.step3ResManOf f a b)
  else
    FMulV5.step3StickyBitOf f a b

/-! ## step 5: rounding decision -/

-- The increment is `FAddV2.roundingLogic` in `FMulV4.finiteOf`.

/-! ## step 6: overflow, exception flags, and final selection -/

/-- Hardware `tinyAfterRound`. -/
def FMulV5.tinyAfterRoundOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let e := (FMulV5.step3ExpMulAdjOf f a b).toInt
  let eMin := (f.eMin : Int)
  if decide (e < eMin - 1) then true
  else if decide (eMin - 1 < e) then false
  else
    if (FMulV5.step3ResManOf f a b).toNat = 2 ^ f.mBits - 1 then
      ! FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          (FMulV5.step3RoundBitOf f a b) (FMulV5.step3StickyBitOf f a b)
          ((FMulV5.step3ResManOf f a b).getLsbD 0)
    else true

/-- Step-6 RTL overflow comparison. -/
def FMulV5.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide (f.eMax <
    (FMulV4.finiteOf f (FMulV3.specSign f a b)
      (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt)

/-- Chisel step-6 `io.flags`. -/
def FMulV5.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FMulV5.overflowOf f a b rm
  let discard := FMulV5.roundBitAfterShiftOf f a b || FMulV5.stickyBitAfterShiftOf f a b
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
 
/-- Bit-accurate model of FMulV5: the FMulV4 result plus the V5 flags. -/
def FMulV5 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  ((FMulV4 f a b rm tm).1, FMulV5.flags f a b rm tm)

end Fpu
