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

## Step map (Chisel -> Lean)

- `step1`: `isSubnormalA/B`, `manAActual`, `manBActual`, `manLeftShift`,
  `expAUnbiased`, `expBUnbiased` (`FMulV6.isSubnormalA` ...,
  `FMulV6.manAActualOf`, `FMulV6.manBActualOf`, `FMulV6.manLeftShiftOf`,
  `FMulV3.expUnbiasedOf`).
- `step2`: `mul`, `expMul` (`FMulV6.mulOf`, `FMulV6.expMulOf`).
- `step3`: `mulLeftShifted`, `expMulAfterLeftShift`, `carry`, `resMan`,
  `roundBit`, `stickyBit`, `expMulAdj` (`FMulV6.mulLeftShiftedOf`,
  `FMulV6.expMulAfterLeftShiftOf`, `FMulV6.Step3`, `FMulV6.step3Of`).
- `step4`: `outputSubnormal`, `resManAfterShift`, `roundBitAfterShift`,
  `stickyBitAfterShift`, `expMulAdjAfterShift`, `tinyAfterShift`
  (`FMulV6.outputSubnormalOf` ... `FMulV6.tinyAfterShiftOf`).
- `step5`: rounding increment (`FAddV2.roundingLogic` in `FMulV6.finiteOf`).
- `step6`: `tinyAfterRound`, `resManAfterPlus`, `carryAfterPlus`,
  `expMulAdjAfterPlus`, `resManFinal`, `overflowOf`, special selection,
  `io.res`, `io.flags` (`FMulV6.tinyAfterRoundOf`, `FMulV6.finiteOf`,
  `FMulV6.overflowOf`, `FMulV6.finiteResult`, `FMulV6.flags`, `FMulV6`).
-/

namespace Fpu


/-! ## step 1: classify and prepare operands -/

/-- Chisel `step1.isSubnormalA`. -/
def FMulV6.isSubnormalA (f : Format) (a : BitVec f.width) : Bool :=
  FMulV3.isSubnormalField f (f.expField a) (f.manField a)

def FMulV6.isSubnormalB (f : Format) (b : BitVec f.width) : Bool :=
  FMulV3.isSubnormalField f (f.expField b) (f.manField b)

/-- Chisel `step1.manAActual`. -/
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

/-! ## step 2: multiply significands and add exponents -/

/-- Chisel `step2.mul`. -/
def FMulV6.mulOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  FMulV3.mulOf f (FMulV6.manAActualOf f a) (FMulV6.manBActualOf f b)

/-- Chisel `step2.expMul`. -/
def FMulV6.expMulOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 1) :=
  BitVec.signExtend (f.eBits + 1)
      (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a))
    + BitVec.signExtend (f.eBits + 1)
      (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b))

/-! ## step 3: left-shift, normalize, and extract RS bits -/

/-- Chisel `step3.mulLeftShifted`. -/
def FMulV6.mulLeftShiftedOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  let mul := FMulV6.mulOf f a b
  let shift := FMulV6.manLeftShiftOf f a b
  if FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b then
    BitVec.shiftLeft mul shift
  else mul

/-- Chisel `step3.expMulAfterLeftShift`. -/
def FMulV6.expMulAfterLeftShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  let shift := FMulV6.manLeftShiftOf f a b
  if FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b then
    BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)
      - BitVec.ofNat (f.eBits + 2) shift
  else
    BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)

/-- Step-3 state of the V6 finite datapath. -/
structure FMulV6.Step3 (f : Format) where
  expMulAdj : BitVec (f.eBits + 2)
  resMan : BitVec f.mBits
  roundBit : Bool
  stickyBit : Bool
  deriving Repr

/-- Chisel `step3.expMulAdj`. -/
def FMulV6.step3Of (f : Format) (a b : BitVec f.width) :
    FMulV6.Step3 f :=
  let mulLeftShifted := FMulV6.mulLeftShiftedOf f a b
  let expMulAfterLeftShift := FMulV6.expMulAfterLeftShiftOf f a b
  let carry := mulLeftShifted.getLsbD (2 * f.mBits + 1)
  let resMan := FMulV2.resManOf f mulLeftShifted
  let roundBit := FMulV2.roundBitOf f mulLeftShifted
  let stickyBit := FMulV2.stickyBitOf f mulLeftShifted
  let expMulAdj :=
    if carry then expMulAfterLeftShift + BitVec.ofNat (f.eBits + 2) 1 else expMulAfterLeftShift
  { expMulAdj := expMulAdj, resMan := resMan,
    roundBit := roundBit, stickyBit := stickyBit }

/-! ## step 4: subnormal right shift -/

/-- Chisel `step4.outputSubnormal`. -/
def FMulV6.outputSubnormalOf (f : Format) (a b : BitVec f.width) : Bool :=
  decide ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin)

/-- Chisel `step4.resManAfterShift`. -/
def FMulV6.resManAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  let step3 := FMulV6.step3Of f a b
  if FMulV6.outputSubnormalOf f a b then
    FMulV3.resManAfterShiftOf f step3.expMulAdj step3.resMan
  else step3.resMan

/-- Chisel `step4.roundBitAfterShift`. -/
def FMulV6.roundBitAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let step3 := FMulV6.step3Of f a b
  if FMulV6.outputSubnormalOf f a b then
    FMulV3.roundBitAfterShiftOf f step3.expMulAdj step3.resMan
  else step3.roundBit

/-- Chisel `step4.stickyBitAfterShift`. -/
def FMulV6.stickyBitAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let step3 := FMulV6.step3Of f a b
  if FMulV6.outputSubnormalOf f a b then
    FMulV3.stickyBitAfterShiftOf f step3.roundBit step3.stickyBit step3.expMulAdj step3.resMan
  else step3.stickyBit

/-- Chisel `step4.expMulAdjAfterShift`. -/
def FMulV6.expMulAdjAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 1) :=
  let step3 := FMulV6.step3Of f a b
  FMulV3.expMulAdjAfterShiftOf f (FMulV6.outputSubnormalOf f a b) step3.expMulAdj

/-! ## step 5: rounding decision -/

-- The increment is `FAddV2.roundingLogic`, used directly in `FMulV6.finiteOf`.

/-! ## step 6: tininess, overflow selection, flags, and final result -/

/-- Hardware `tinyAfterShift` candidate. -/
def FMulV6.tinyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV6.outputSubnormalOf f a b

/-- Chisel `tinyAfterRound`. -/
def FMulV6.tinyAfterRoundOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let step3 := FMulV6.step3Of f a b
  let e := step3.expMulAdj.toInt
  let eMin := (f.eMin : Int)
  if decide (e < eMin - 1) then true
  else if decide (eMin - 1 < e) then false
  else
    if step3.resMan.toNat = 2 ^ f.mBits - 1 then
      ! FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          step3.roundBit step3.stickyBit (step3.resMan.getLsbD 0)
    else true

/-- Chisel step-6 finite state through `expMulAdjAfterPlus`/`resManFinal`. -/
def FMulV6.finiteOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : FMulV4.Finite f :=
  let sign := FMulV3.specSign f a b
  let resManAfterShift := FMulV6.resManAfterShiftOf f a b
  let roundBitAfterShift := FMulV6.roundBitAfterShiftOf f a b
  let stickyBitAfterShift := FMulV6.stickyBitAfterShiftOf f a b
  let expMulAdjAfterShift := FMulV6.expMulAdjAfterShiftOf f a b
  let increment := FAddV2.roundingLogic rm sign roundBitAfterShift stickyBitAfterShift
    (resManAfterShift.getLsbD 0)
  let resManAfterPlus := FMulV2.mantAfterPlus f resManAfterShift increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expMulAdjAfterPlus :=
    FMulV3.expMulAdjAfterPlusOf f expMulAdjAfterShift carryAfterPlus
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  { expAfterPlus := expMulAdjAfterPlus, resManFinal := resManFinal }

/-- Chisel `overflow`. -/
def FMulV6.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide (f.eMax < (FMulV6.finiteOf f a b rm).expAfterPlus.toInt)

/-- Chisel step-6 finite result, including overflow selection. -/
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

/-- Chisel `io.flags`. -/
def FMulV6.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FMulV6.overflowOf f a b rm
  let discard := FMulV6.roundBitAfterShiftOf f a b || FMulV6.stickyBitAfterShiftOf f a b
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
