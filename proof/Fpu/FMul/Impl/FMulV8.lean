import Fpu.FMul.Impl.FMulV4
import Fpu.FMul.Spec.FMulV3Spec

/-!
# FMulV8 algorithm model

FMulV8 keeps the FMulV6 algorithm for subnormal operands but carries the
product exponent in biased form.  An operand's biased exponent is its exponent
field, except that a zero exponent field (zero or subnormal) is treated as
biased `1` (`eMin`), and the product exponent is
`expABiased + expBBiased - bias`.  The subnormal-output test is therefore
against biased `1`, the right shift is `1 - expMulAdj`, a subnormal result
uses biased exponent `0`, and the final exponent needs no re-biasing.  This is
a direct transcription of `fpu/src/fpu/FMulV8.scala`.

## Step map (Chisel -> Lean)

- `step1`: `isSubnormalA/B`, `manAActual`, `manBActual`, `expABiased`,
  `expBBiased`, `manLeftShift` (`FMulV8.isSubnormalA` ...,
  `FMulV8.manAActualOf`, `FMulV8.expABiasedOf`, `FMulV8.manLeftShiftOf`).
- `step2`: `mul`, `expMul` (`FMulV8.mulOf`, `FMulV8.expMulOf`).
- `step3`: `mulLeftShifted`, `expMulAfterLeftShift`, `carry`, `resMan`,
  `roundBit`, `stickyBit`, `expMulAdj`, `outputSubnormal`, `rightShift`
  (`FMulV8.mulLeftShiftedOf`, `FMulV8.expMulAfterLeftShiftOf`,
  `FMulV8.Step3`, `FMulV8.step3Of`).
- `step4`: `resManAfterShift`, `roundBitAfterShift`, `stickyBitAfterShift`,
  `expMulAdjAfterShift`, `tinyAfterShift` (`FMulV8.resManAfterShiftOf` ...).
- `step5`: rounding increment (`FAddV2.roundingLogic` in `FMulV8.finiteOf`).
- `step6`: `tinyAfterRound`, `resManAfterPlus`, `carryAfterPlus`,
  `expMulAdjAfterPlus`, `resManFinal`, overflow, special selection, flags,
  final result (`FMulV8.tinyAfterRoundOf`, `FMulV8.Finite`,
  `FMulV8.finiteOf`, `FMulV8.overflowOf`, `FMulV8.finiteResult`,
  `FMulV8.select`, `FMulV8.flags`, `FMulV8`).
-/

namespace Fpu

/-! ## step 1: classify and prepare operands -/

/-- Chisel `step1.isSubnormalA`. -/
def FMulV8.isSubnormalA (f : Format) (a : BitVec f.width) : Bool :=
  FMulV3.isSubnormalField f (f.expField a) (f.manField a)

def FMulV8.isSubnormalB (f : Format) (b : BitVec f.width) : Bool :=
  FMulV3.isSubnormalField f (f.expField b) (f.manField b)

/-- The operand mantissas handed to the multiplier: the hidden one is present
exactly when the exponent field is nonzero (`Cat(!isSubnormalOrZero, man)`). -/
def FMulV8.manAActualOf (f : Format) (a : BitVec f.width) :
    BitVec (f.mBits + 1) :=
  if (f.expField a).toNat = 0 then
    BitVec.zeroExtend (f.mBits + 1) (f.manField a)
  else
    BitVec.zeroExtend (f.mBits + 1) (f.manField a)
      + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

def FMulV8.manBActualOf (f : Format) (b : BitVec f.width) :
    BitVec (f.mBits + 1) :=
  if (f.expField b).toNat = 0 then
    BitVec.zeroExtend (f.mBits + 1) (f.manField b)
  else
    BitVec.zeroExtend (f.mBits + 1) (f.manField b)
      + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

/-- The operand's biased exponent: its exponent field, except that a zero
field (zero or subnormal) uses the biased `eMin` value `1`. -/
def FMulV8.expABiasedOf (f : Format) (a : BitVec f.width) : BitVec f.eBits :=
  if (f.expField a).toNat = 0 then
    BitVec.ofNat f.eBits 1
  else
    f.expField a

def FMulV8.expBBiasedOf (f : Format) (b : BitVec f.width) : BitVec f.eBits :=
  if (f.expField b).toNat = 0 then
    BitVec.ofNat f.eBits 1
  else
    f.expField b

/-- The single subnormal left shift selected by the datapath. -/
def FMulV8.manLeftShiftOf (f : Format) (a b : BitVec f.width) : Nat :=
  if FMulV8.isSubnormalA f a then
    FMulV3.manLeftShiftOf f (f.manField a)
  else
    FMulV3.manLeftShiftOf f (f.manField b)

/-! ## step 2: multiply significands and add exponents -/

/-- Chisel `step2.mul`. -/
def FMulV8.mulOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  BitVec.zeroExtend (2 * f.mBits + 2) (FMulV8.manAActualOf f a)
    * BitVec.zeroExtend (2 * f.mBits + 2) (FMulV8.manBActualOf f b)

/-- Chisel `step2.expMul`. -/
def FMulV8.expMulOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  (BitVec.zeroExtend (f.eBits + 2) (FMulV8.expABiasedOf f a)
    + BitVec.zeroExtend (f.eBits + 2) (FMulV8.expBBiasedOf f b))
  - BitVec.ofNat (f.eBits + 2) f.bias

/-! ## step 3: left-shift, normalize, and compute subnormal/right-shift in parallel -/

/-- Chisel `step3.mulLeftShifted`. -/
def FMulV8.mulLeftShiftedOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  let mul := FMulV8.mulOf f a b
  let shift := FMulV8.manLeftShiftOf f a b
  if FMulV8.isSubnormalA f a || FMulV8.isSubnormalB f b then
    BitVec.shiftLeft mul shift
  else mul

/-- Chisel `step3.expMulAfterLeftShift`. -/
def FMulV8.expMulAfterLeftShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  let shift := FMulV8.manLeftShiftOf f a b
  if FMulV8.isSubnormalA f a || FMulV8.isSubnormalB f b then
    FMulV8.expMulOf f a b - BitVec.ofNat (f.eBits + 2) shift
  else
    FMulV8.expMulOf f a b

/-- Chisel step-3 state (`expMulAdj`, `resMan`, `roundBit`, `stickyBit`,
`outputSubnormal`, `rightShift`). -/
structure FMulV8.Step3 (f : Format) where
  expMulAdj : BitVec (f.eBits + 2)
  resMan : BitVec f.mBits
  roundBit : Bool
  stickyBit : Bool
  outputSubnormal : Bool
  rightShift : BitVec f.eBits
  deriving Repr


/-- Chisel `step3.expMulAdj` and parallel subnormal/right-shift signals. -/
def FMulV8.step3Of (f : Format) (a b : BitVec f.width) : FMulV8.Step3 f :=
  let mulLeftShifted := FMulV8.mulLeftShiftedOf f a b
  let expMulAfterLeftShift := FMulV8.expMulAfterLeftShiftOf f a b
  let carry := mulLeftShifted.getLsbD (2 * f.mBits + 1)
  let resMan :=
    if carry then mulLeftShifted.extractLsb' (f.mBits + 1) f.mBits
    else mulLeftShifted.extractLsb' f.mBits f.mBits
  let roundBit := mulLeftShifted.getLsbD (if carry then f.mBits else f.mBits - 1)
  let stickyBit :=
    decide (mulLeftShifted.toNat % 2 ^ (if carry then f.mBits else f.mBits - 1) ≠ 0)
  let expMulAdj :=
    if carry then expMulAfterLeftShift + BitVec.ofNat (f.eBits + 2) 1 else expMulAfterLeftShift
  let outputSubnormal :=
    if carry then decide (expMulAfterLeftShift.toInt < 0)
    else decide (expMulAfterLeftShift.toInt < 1)
  let rightShift :=
    if carry then
      BitVec.setWidth f.eBits
        (BitVec.ofNat (f.eBits + 2) 0 - expMulAfterLeftShift)
    else
      BitVec.setWidth f.eBits
        (BitVec.ofNat (f.eBits + 2) 1 - expMulAfterLeftShift)
  { expMulAdj := expMulAdj, resMan := resMan,
    roundBit := roundBit, stickyBit := stickyBit,
    outputSubnormal := outputSubnormal, rightShift := rightShift }

/-! ## step 4: subnormal right shift -/

/-- Chisel `step4.outputSubnormal`. -/
def FMulV8.outputSubnormalOf (f : Format) (a b : BitVec f.width) : Bool :=
  (FMulV8.step3Of f a b).outputSubnormal

/-- Chisel `step4.resManAfterShift`. -/
def FMulV8.resManAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  let step3 := FMulV8.step3Of f a b
  if step3.outputSubnormal then
    BitVec.setWidth f.mBits
      (FMulV3.manWithLeadingOneOf f step3.resMan >>> step3.rightShift)
  else step3.resMan

/-- Chisel `step4.roundBitAfterShift`. -/
def FMulV8.roundBitAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let step3 := FMulV8.step3Of f a b
  if step3.outputSubnormal then
    let resManWithLeadingOne := FMulV3.manWithLeadingOneOf f step3.resMan
    let rightShift := step3.rightShift.toNat
    if rightShift = 0 then false
    else if rightShift ≤ f.mBits + 1 then resManWithLeadingOne.getLsbD (rightShift - 1)
    else false
  else step3.roundBit

/-- Chisel `step4.stickyBitAfterShift`. -/
def FMulV8.stickyBitAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let step3 := FMulV8.step3Of f a b
  if step3.outputSubnormal then
    let resManWithLeadingOne := FMulV3.manWithLeadingOneOf f step3.resMan
    let rightShift := step3.rightShift.toNat
    step3.stickyBit || step3.roundBit
      || decide (resManWithLeadingOne.toNat % 2 ^ Nat.min (f.mBits + 1) (rightShift - 1) ≠ 0)
  else step3.stickyBit

/-- Chisel `step4.expMulAdjAfterShift`. -/
def FMulV8.expMulAdjAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  let step3 := FMulV8.step3Of f a b
  if step3.outputSubnormal then
    BitVec.ofNat (f.eBits + 2) 0
  else step3.expMulAdj

/-! ## step 5: rounding decision -/

-- The increment is `FAddV2.roundingLogic` in `FMulV8.finiteOf`.

/-! ## step 6: tininess, overflow selection, flags, and final result -/

/-- Hardware `tinyAfterShift`. -/
def FMulV8.tinyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV8.outputSubnormalOf f a b

/-- Chisel `tinyAfterRound`. -/
def FMulV8.tinyAfterRoundOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let step3 := FMulV8.step3Of f a b
  let e := step3.expMulAdj.toInt
  if decide (e < 0) then true
  else if decide (0 < e) then false
  else
    if step3.resMan.toNat = 2 ^ f.mBits - 1 then
      ! FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          step3.roundBit step3.stickyBit (step3.resMan.getLsbD 0)
    else true

/-- The finite-path state before overflow/packing.  V8 keeps the rounded
exponent biased at width `eBits + 2`. -/
structure FMulV8.Finite (f : Format) where
  expAfterPlus : BitVec (f.eBits + 2)
  resManFinal : BitVec f.mBits
  deriving Repr

/-- Chisel step-6 finite state and `expMulAdjAfterPlus`. -/
def FMulV8.finiteOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : FMulV8.Finite f :=
  let sign := FMulV3.specSign f a b
  let resManAfterShift := FMulV8.resManAfterShiftOf f a b
  let roundBitAfterShift := FMulV8.roundBitAfterShiftOf f a b
  let stickyBitAfterShift := FMulV8.stickyBitAfterShiftOf f a b
  let expMulAdjAfterShift := FMulV8.expMulAdjAfterShiftOf f a b
  let increment := FAddV2.roundingLogic rm sign roundBitAfterShift stickyBitAfterShift
    (resManAfterShift.getLsbD 0)
  let resManAfterPlus := FMulV2.mantAfterPlus f resManAfterShift increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expMulAdjAfterPlus :=
    if carryAfterPlus then
      expMulAdjAfterShift + BitVec.ofNat (f.eBits + 2) 1
    else expMulAdjAfterShift
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  { expAfterPlus := expMulAdjAfterPlus, resManFinal := resManFinal }

/-- Chisel `overflow`. -/
def FMulV8.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide ((f.eMax + (f.bias : Int)) <
    (FMulV8.finiteOf f a b rm).expAfterPlus.toInt)

/-- Chisel step-6 finite result, including overflow selection. -/
def FMulV8.finiteResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  let u := FMulV8.finiteOf f a b rm
  let sign := FMulV3.specSign f a b
  if FMulV8.overflowOf f a b rm then
    FAddV4.overflowResult f sign rm
  else
    f.pack (BitVec.ofBool sign)
      (BitVec.setWidth f.eBits u.expAfterPlus)
      u.resManFinal

/-- Chisel step-6 special-value selector, in branch order. -/
def FMulV8.select (f : Format) (a b : BitVec f.width)
    (sign : Bool) (finite : BitVec f.width) : BitVec f.width :=
  if f.isZero a then
    if f.isInf b || f.isNaN b then FAddV4.qNaN f
    else FAddV4.zero f sign
  else if f.isInf a then
    if f.isZero b || f.isNaN b then FAddV4.qNaN f
    else FAddV4.inf f sign
  else if f.isNaN a then
    FAddV4.qNaN f
  else if f.isZero b then
    FAddV4.zero f sign
  else if f.isInf b then
    FAddV4.inf f sign
  else if f.isNaN b then
    FAddV4.qNaN f
  else finite

/-- Chisel `io.flags`. -/
def FMulV8.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FMulV8.overflowOf f a b rm
  let discard :=
    FMulV8.roundBitAfterShiftOf f a b || FMulV8.stickyBitAfterShiftOf f a b
  let inexact := finite && (discard || FMulV8.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FMulV8.tinyAfterShiftOf f a b
    | .after => FMulV8.tinyAfterRoundOf f a b rm
  let underflow := finite && inexact && tiny
  let invalid := (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := underflow
    inexact := inexact }

/-- Bit-accurate model of FMulV8. -/
def FMulV8 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  let sign := FMulV3.specSign f a b
  ((FMulV8.select f a b sign (FMulV8.finiteResult f a b rm)),
    FMulV8.flags f a b rm tm)

end Fpu
