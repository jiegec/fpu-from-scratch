import Fpu.FMul.Impl.FMulV4
import Fpu.FMul.Spec.FMulV3Spec

/-!
# FMulV6 algorithm model

FMulV6 keeps the result and flag interface of FMulV5 but changes the finite
datapath: subnormal mantissas are left unnormalized, the product is shifted
left once by the leading-zero count of a subnormal operand, and the product
exponent is corrected by the same amount.  The result selector and overflow
selection are shared with FMulV4/V5; the exception flags are transcribed from
`fpu/src/fpu/FMulV5.scala` with the V6 step-3/step-4 signals.
-/

namespace Fpu

/-- Step-3 state of the V6 finite datapath. -/
structure FMulV6.Step3 (f : Format) where
  expMulAdj : BitVec (f.eBits + 2)
  resMan : BitVec f.mBits
  roundBit : Bool
  stickyBit : Bool
  deriving Repr

/-- Whether a mantissa field is a nonzero subnormal. -/
def FMulV6.isSubnormalA (f : Format) (a : BitVec f.width) : Bool :=
  FMulV3.isSubnormalField f (f.expField a) (f.manField a)

def FMulV6.isSubnormalB (f : Format) (b : BitVec f.width) : Bool :=
  FMulV3.isSubnormalField f (f.expField b) (f.manField b)

/-- The operand mantissas handed to the multiplier (hidden one for normals). -/
def FMulV6.manAActualOf (f : Format) (a : BitVec f.width) :
    BitVec (f.mBits + 1) :=
  if FMulV6.isSubnormalA f a then
    BitVec.zeroExtend (f.mBits + 1) (f.manField a)
  else
    BitVec.zeroExtend (f.mBits + 1) (f.manField a)
      + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

def FMulV6.manBActualOf (f : Format) (b : BitVec f.width) :
    BitVec (f.mBits + 1) :=
  if FMulV6.isSubnormalB f b then
    BitVec.zeroExtend (f.mBits + 1) (f.manField b)
  else
    BitVec.zeroExtend (f.mBits + 1) (f.manField b)
      + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

/-- The single subnormal left shift selected by the V6 datapath. -/
def FMulV6.manLeftShiftOf (f : Format) (a b : BitVec f.width) : Nat :=
  if FMulV6.isSubnormalA f a then
    FMulV3.manLeftShiftOf f (f.manField a)
  else
    FMulV3.manLeftShiftOf f (f.manField b)

/-- Step-2 significand product at width `2*mBits + 2`. -/
def FMulV6.mulOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  FMulV3.mulOf f (FMulV6.manAActualOf f a) (FMulV6.manBActualOf f b)

/-- Step-2 exponent sum at width `eBits + 1`. -/
def FMulV6.expMulOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 1) :=
  BitVec.signExtend (f.eBits + 1)
      (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a))
    + BitVec.signExtend (f.eBits + 1)
      (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b))

/-- The product after the optional left shift for a subnormal operand. -/
def FMulV6.mulAdjustedOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  let mul := FMulV6.mulOf f a b
  let shift := FMulV6.manLeftShiftOf f a b
  if FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b then
    BitVec.shiftLeft mul shift
  else mul

/-- The exponent after the optional subnormal correction, at width `eBits + 2`. -/
def FMulV6.expAdjustedOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  let shift := FMulV6.manLeftShiftOf f a b
  if FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b then
    BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)
      - BitVec.ofNat (f.eBits + 2) shift
  else
    BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)

/-- Step 3: left-shift the product for a subnormal operand and normalize it
from `[1, 4)` to `[1, 2)`. -/
def FMulV6.step3Of (f : Format) (a b : BitVec f.width) :
    FMulV6.Step3 f :=
  let mulLeftShifted := FMulV6.mulAdjustedOf f a b
  let expAfter := FMulV6.expAdjustedOf f a b
  let carry := mulLeftShifted.getLsbD (2 * f.mBits + 1)
  let resMan := FMulV2.resManOf f mulLeftShifted
  let roundBit := FMulV2.roundBitOf f mulLeftShifted
  let stickyBit := FMulV2.stickyBitOf f mulLeftShifted
  let expMulAdj :=
    if carry then expAfter + BitVec.ofNat (f.eBits + 2) 1 else expAfter
  { expMulAdj := expMulAdj, resMan := resMan,
    roundBit := roundBit, stickyBit := stickyBit }

/-- Whether the V6 step-3 product exponent is below `eMin`. -/
def FMulV6.outputSubnormalOf (f : Format) (a b : BitVec f.width) : Bool :=
  decide ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin)

/-- Step-4 mantissa after the optional subnormal right shift. -/
def FMulV6.resManAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  let s := FMulV6.step3Of f a b
  if FMulV6.outputSubnormalOf f a b then
    FMulV3.resManAfterShiftOf f s.expMulAdj s.resMan
  else s.resMan

/-- Step-4 round bit. -/
def FMulV6.roundAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let s := FMulV6.step3Of f a b
  if FMulV6.outputSubnormalOf f a b then
    FMulV3.roundBitAfterShiftOf f s.expMulAdj s.resMan
  else s.roundBit

/-- Step-4 sticky bit. -/
def FMulV6.stickyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let s := FMulV6.step3Of f a b
  if FMulV6.outputSubnormalOf f a b then
    FMulV3.stickyBitAfterShiftOf f s.roundBit s.stickyBit s.expMulAdj s.resMan
  else s.stickyBit

/-- Step-4 exponent. -/
def FMulV6.expAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 1) :=
  let s := FMulV6.step3Of f a b
  FMulV3.expAfterShiftOf f (FMulV6.outputSubnormalOf f a b) s.expMulAdj

/-- Hardware tininess-before-rounding candidate. -/
def FMulV6.tinyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV6.outputSubnormalOf f a b

/-- Hardware tininess-after-rounding signal, computed from step 3. -/
def FMulV6.tinyAfterRoundOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let s := FMulV6.step3Of f a b
  let e := s.expMulAdj.toInt
  let eMin := (f.eMin : Int)
  if decide (e < eMin - 1) then true
  else if decide (eMin - 1 < e) then false
  else
    if s.resMan.toNat = 2 ^ f.mBits - 1 then
      ! FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          s.roundBit s.stickyBit (s.resMan.getLsbD 0)
    else true

/-- Step-6 finite state, shared with the V4 finite-result shape. -/
def FMulV6.finiteOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : FMulV4.Finite f :=
  let sign := FMulV3.specSign f a b
  let resMan4 := FMulV6.resManAfterShiftOf f a b
  let round4 := FMulV6.roundAfterShiftOf f a b
  let sticky4 := FMulV6.stickyAfterShiftOf f a b
  let expAfterShift := FMulV6.expAfterShiftOf f a b
  let increment := FAddV2.roundingLogic rm sign round4 sticky4
    (resMan4.getLsbD 0)
  let resManAfterPlus := FMulV2.mantAfterPlus f resMan4 increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expAfterPlus :=
    FMulV3.expAfterCarryOf f expAfterShift carryAfterPlus
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  { expAfterPlus := expAfterPlus, resManFinal := resManFinal }

/-- Whether the rounded finite-path exponent overflows. -/
def FMulV6.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide (f.eMax < (FMulV6.finiteOf f a b rm).expAfterPlus.toInt)

/-- Finite V6 result, including overflow selection. -/
def FMulV6.finiteResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  let u := FMulV6.finiteOf f a b rm
  let sign := FMulV3.specSign f a b
  if FMulV6.overflowOf f a b rm then
    FAddV4.overflowResult f sign rm
  else
    f.pack (BitVec.ofBool sign)
      ((u.expAfterPlus + BitVec.ofNat (f.eBits + 1) f.bias).extractLsb' 0
        f.eBits)
      u.resManFinal

/-- Exception flags raised by FMulV6. -/
def FMulV6.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FMulV6.overflowOf f a b rm
  let discard := FMulV6.roundAfterShiftOf f a b || FMulV6.stickyAfterShiftOf f a b
  let inexact := finite && (discard || FMulV6.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FMulV6.tinyAfterShiftOf f a b
    | .after => FMulV6.tinyAfterRoundOf f a b rm
  let underflow := finite && inexact && tiny
  let invalid := (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := underflow
    inexact := inexact }

/-- Bit-accurate model of FMulV6. -/
def FMulV6 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  ((FMulV4.select f a b (FMulV3.specSign f a b) rm
      (FMulV6.finiteResult f a b rm)), FMulV6.flags f a b rm tm)

end Fpu
