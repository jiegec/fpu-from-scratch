import Fpu.FMul.Impl.FMulV6

/-!
# FMulV7 algorithm model

FMulV7 has the same datapath as FMulV6, but computes the subnormal-result
decision and the number of right shifts in step 3, in parallel with product
normalization, instead of recomputing them in step 4.  The extra step-3
signals are transcribed from `fpu/src/fpu/FMulV7.scala`; the remaining
datapath and the result/flag interface agree with FMulV6.

## Step map (Chisel -> Lean)

Steps 1-2 reuse the `FMulV6` helpers.  The V7 changes are in steps 3-4:

- `step3`: `mulLeftShifted`, `expMulAfterLeftShift`, `carry`, `resMan`,
  `roundBit`, `stickyBit`, `expMulAdj`, `outputSubnormal`, `rightShift`
  (`FMulV7.mulLeftShiftedOf`, `FMulV7.expMulAfterLeftShiftOf`,
  `FMulV7.Step3`, `FMulV7.step3Of`).
- `step4`: `resManWithLeadingOne`, `resManAfterShift`, `roundBitAfterShift`,
  `stickyBitAfterShift`, `expMulAdjAfterShift`, `tinyAfterShift`
  (`FMulV7.manWithLeadingOneOf` ... `FMulV7.tinyAfterShiftOf`).
- `step5`: rounding increment (`FAddV2.roundingLogic` in `FMulV7.finiteOf`).
- `step6`: `tinyAfterRound`, `resManAfterPlus`, `carryAfterPlus`,
  `expMulAdjAfterPlus`, `resManFinal`, overflow, special selection, flags
  (`FMulV7.tinyAfterRoundOf`, `FMulV7.finiteOf`, `FMulV7.overflowOf`,
  `FMulV7.finiteResult`, `FMulV7.flags`).
-/

namespace Fpu


-- Steps 1-2 are shared with `FMulV6`.

/-! ## step 3: shift, normalize, and compute subnormal/right-shift in parallel -/

/-- Chisel `step3.mulLeftShifted`. -/
def FMulV7.mulLeftShiftedOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  let mul := FMulV6.mulOf f a b
  let hasSub := FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b
  if hasSub then
    BitVec.shiftLeft mul (FMulV6.manLeftShiftOf f a b)
  else
    mul

/-- Chisel `step3.expMulAfterLeftShift`. -/
def FMulV7.expMulAfterLeftShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  let expMul := BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)
  let hasSub := FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b
  if hasSub then
    expMul - BitVec.ofNat (f.eBits + 2) (FMulV6.manLeftShiftOf f a b)
  else
    expMul

/-- Step-3 state of the V7 finite datapath.  The last two fields are the V7
additions: the provisional subnormal-output decision and the right-shift
amount computed alongside product normalization. -/
structure FMulV7.Step3 (f : Format) where
  expMulAdj : BitVec (f.eBits + 2)
  resMan : BitVec f.mBits
  roundBit : Bool
  stickyBit : Bool
  outputSubnormal : Bool
  rightShift : BitVec f.eBits
  deriving Repr

/-- Chisel `step3.expMulAdj`, `outputSubnormal`, `rightShift`. -/
def FMulV7.step3Of (f : Format) (a b : BitVec f.width) :
    FMulV7.Step3 f :=
  let mulLeftShifted := FMulV7.mulLeftShiftedOf f a b
  let expMulAfterLeftShift := FMulV7.expMulAfterLeftShiftOf f a b
  let carry := mulLeftShifted.getLsbD (2 * f.mBits + 1)
  let resMan := FMulV2.resManOf f mulLeftShifted
  let roundBit := FMulV2.roundBitOf f mulLeftShifted
  let stickyBit := FMulV2.stickyBitOf f mulLeftShifted
  let expMulAdj :=
    if carry then expMulAfterLeftShift + BitVec.ofNat (f.eBits + 2) 1 else expMulAfterLeftShift
  -- `outputSubnormal` and `rightShift` are computed from the pre-carry
  -- exponent `expMulAfterLeftShift`, exactly as in the Scala step-3 block:
  --   carry:    outputSubnormal := expMulAfterLeftShift < -bias,
  --             rightShift      := (-bias) - expMulAfterLeftShift
  --   no carry: outputSubnormal := expMulAfterLeftShift < 1 - bias,
  --             rightShift      := (1 - bias) - expMulAfterLeftShift
  -- and then truncated to the `eBits`-wide `rightShift` wire.
  let outputSubnormal :=
    if carry then decide (expMulAfterLeftShift.toInt < -(f.bias : Int))
    else decide (expMulAfterLeftShift.toInt < 1 - (f.bias : Int))
  let rightShift :=
    if carry then
      BitVec.ofInt f.eBits (-(f.bias : Int) - expMulAfterLeftShift.toInt)
    else
      BitVec.ofInt f.eBits (1 - (f.bias : Int) - expMulAfterLeftShift.toInt)
  { expMulAdj := expMulAdj, resMan := resMan,
    roundBit := roundBit, stickyBit := stickyBit,
    outputSubnormal := outputSubnormal, rightShift := rightShift }

/-! ## step 4: subnormal right shift -/

/-- Chisel `resManWithLeadingOne`. -/
def FMulV7.manWithLeadingOneOf (f : Format) (resMan : BitVec f.mBits) :
    BitVec (f.mBits + 1) :=
  BitVec.zeroExtend (f.mBits + 1) resMan
    + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

/-- Chisel `step4.resManAfterShift`. -/
def FMulV7.resManAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  let step3 := FMulV7.step3Of f a b
  if step3.outputSubnormal then
    BitVec.setWidth f.mBits
      (FMulV7.manWithLeadingOneOf f step3.resMan >>> step3.rightShift)
  else step3.resMan

/-- Chisel `step4.roundBitAfterShift`. -/
def FMulV7.roundBitAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let step3 := FMulV7.step3Of f a b
  if step3.outputSubnormal then
    let rightShift := step3.rightShift.toNat
    let resManWithLeadingOne := FMulV7.manWithLeadingOneOf f step3.resMan
    if rightShift = 0 then false
    else if rightShift ≤ f.mBits + 1 then resManWithLeadingOne.getLsbD (rightShift - 1)
    else false
  else step3.roundBit

/-- Chisel `step4.stickyBitAfterShift`. -/
def FMulV7.stickyBitAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let step3 := FMulV7.step3Of f a b
  if step3.outputSubnormal then
    let rightShift := step3.rightShift.toNat
    let resManWithLeadingOne := FMulV7.manWithLeadingOneOf f step3.resMan
    step3.stickyBit || step3.roundBit
      || decide (resManWithLeadingOne.toNat % 2 ^ Nat.min (f.mBits + 1) (rightShift - 1) ≠ 0)
  else step3.stickyBit

/-- Chisel `step4.expMulAdjAfterShift`. -/
def FMulV7.expMulAdjAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 1) :=
  let step3 := FMulV7.step3Of f a b
  if step3.outputSubnormal then
    BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))
  else
    BitVec.setWidth (f.eBits + 1) step3.expMulAdj

/-! ## step 5: rounding decision -/

-- The increment is `FAddV2.roundingLogic` in `FMulV7.finiteOf`.

/-! ## step 6: tininess, overflow selection, flags, and final result -/

/-- Hardware `tinyAfterShift`. -/
def FMulV7.tinyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  (FMulV7.step3Of f a b).outputSubnormal

/-- Chisel `tinyAfterRound`. -/
def FMulV7.tinyAfterRoundOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let step3 := FMulV7.step3Of f a b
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
def FMulV7.finiteOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : FMulV4.Finite f :=
  let sign := FMulV3.specSign f a b
  let resManAfterShift := FMulV7.resManAfterShiftOf f a b
  let roundBitAfterShift := FMulV7.roundBitAfterShiftOf f a b
  let stickyBitAfterShift := FMulV7.stickyBitAfterShiftOf f a b
  let expMulAdjAfterShift := FMulV7.expMulAdjAfterShiftOf f a b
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
def FMulV7.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide (f.eMax < (FMulV7.finiteOf f a b rm).expAfterPlus.toInt)

/-- Chisel step-6 finite result, including overflow selection. -/
def FMulV7.finiteResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  let u := FMulV7.finiteOf f a b rm
  let sign := FMulV3.specSign f a b
  if FMulV7.overflowOf f a b rm then
    FAddV4.overflowResult f sign rm
  else
    f.pack (BitVec.ofBool sign)
      ((u.expAfterPlus + BitVec.ofNat (f.eBits + 1) f.bias).extractLsb' 0
        f.eBits)
      u.resManFinal

/-- Chisel `io.flags`. -/
def FMulV7.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FMulV7.overflowOf f a b rm
  let discard := FMulV7.roundBitAfterShiftOf f a b || FMulV7.stickyBitAfterShiftOf f a b
  let inexact := finite && (discard || FMulV7.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FMulV7.tinyAfterShiftOf f a b
    | .after => FMulV7.tinyAfterRoundOf f a b rm
  let underflow := finite && inexact && tiny
  let invalid := (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := underflow
    inexact := inexact }

/-- Bit-accurate model of FMulV7. -/
def FMulV7 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  ((FMulV4.select f a b (FMulV3.specSign f a b) rm
      (FMulV7.finiteResult f a b rm)), FMulV7.flags f a b rm tm)

end Fpu
