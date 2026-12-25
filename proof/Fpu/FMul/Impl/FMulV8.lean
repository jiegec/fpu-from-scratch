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
-/

namespace Fpu

/-- Whether a mantissa field is a nonzero subnormal. -/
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

/-- Step-2 significand product at width `2*mBits + 2`. -/
def FMulV8.mulOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  BitVec.zeroExtend (2 * f.mBits + 2) (FMulV8.manAActualOf f a)
    * BitVec.zeroExtend (2 * f.mBits + 2) (FMulV8.manBActualOf f b)

/-- Step-2 biased product exponent at width `eBits + 2`. -/
def FMulV8.expMulOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  (BitVec.zeroExtend (f.eBits + 2) (FMulV8.expABiasedOf f a)
    + BitVec.zeroExtend (f.eBits + 2) (FMulV8.expBBiasedOf f b))
  - BitVec.ofNat (f.eBits + 2) f.bias

/-- The product after the optional left shift for a subnormal operand. -/
def FMulV8.mulAdjustedOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  let mul := FMulV8.mulOf f a b
  let shift := FMulV8.manLeftShiftOf f a b
  if FMulV8.isSubnormalA f a || FMulV8.isSubnormalB f b then
    BitVec.shiftLeft mul shift
  else mul

/-- The biased product exponent after the optional subnormal correction. -/
def FMulV8.expAdjustedOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  let shift := FMulV8.manLeftShiftOf f a b
  if FMulV8.isSubnormalA f a || FMulV8.isSubnormalB f b then
    FMulV8.expMulOf f a b - BitVec.ofNat (f.eBits + 2) shift
  else
    FMulV8.expMulOf f a b

/-- Step-3 state of the V8 finite datapath. -/
structure FMulV8.Step3 (f : Format) where
  expMulAdj : BitVec (f.eBits + 2)
  resMan : BitVec f.mBits
  roundBit : Bool
  stickyBit : Bool
  outputSubnormal : Bool
  rightShift : BitVec f.eBits
  deriving Repr

/-- The finite-path state before overflow/packing.  V8 keeps the rounded
exponent biased at width `eBits + 2`. -/
structure FMulV8.Finite (f : Format) where
  expAfterPlus : BitVec (f.eBits + 2)
  resManFinal : BitVec f.mBits
  deriving Repr

/-- Step 3: left-shift the product for a subnormal operand, normalize it from
`[1, 4)` to `[1, 2)`, and compute the biased subnormal decision and right
shift in parallel. -/
def FMulV8.step3Of (f : Format) (a b : BitVec f.width) : FMulV8.Step3 f :=
  let mulLeftShifted := FMulV8.mulAdjustedOf f a b
  let expAfter := FMulV8.expAdjustedOf f a b
  let carry := mulLeftShifted.getLsbD (2 * f.mBits + 1)
  let resMan :=
    if carry then mulLeftShifted.extractLsb' (f.mBits + 1) f.mBits
    else mulLeftShifted.extractLsb' f.mBits f.mBits
  let roundBit := mulLeftShifted.getLsbD (if carry then f.mBits else f.mBits - 1)
  let stickyBit :=
    decide (mulLeftShifted.toNat % 2 ^ (if carry then f.mBits else f.mBits - 1) ≠ 0)
  let expMulAdj :=
    if carry then expAfter + BitVec.ofNat (f.eBits + 2) 1 else expAfter
  let outputSubnormal :=
    if carry then decide (expAfter.toInt < 0)
    else decide (expAfter.toInt < 1)
  let rightShift :=
    if carry then
      BitVec.setWidth f.eBits
        (BitVec.ofNat (f.eBits + 2) 0 - expAfter)
    else
      BitVec.setWidth f.eBits
        (BitVec.ofNat (f.eBits + 2) 1 - expAfter)
  { expMulAdj := expMulAdj, resMan := resMan,
    roundBit := roundBit, stickyBit := stickyBit,
    outputSubnormal := outputSubnormal, rightShift := rightShift }

/-- Whether the biased step-3 product exponent is below biased `1`. -/
def FMulV8.outputSubnormalOf (f : Format) (a b : BitVec f.width) : Bool :=
  (FMulV8.step3Of f a b).outputSubnormal

/-- Step-4 mantissa after the optional subnormal right shift. -/
def FMulV8.resManAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  let s := FMulV8.step3Of f a b
  if s.outputSubnormal then
    BitVec.setWidth f.mBits
      (FMulV3.manWithLeadingOneOf f s.resMan >>> s.rightShift)
  else s.resMan

/-- Step-4 round bit after the optional subnormal right shift. -/
def FMulV8.roundAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let s := FMulV8.step3Of f a b
  if s.outputSubnormal then
    let w := FMulV3.manWithLeadingOneOf f s.resMan
    let d := s.rightShift.toNat
    if d = 0 then false
    else if d ≤ f.mBits + 1 then w.getLsbD (d - 1)
    else false
  else s.roundBit

/-- Step-4 sticky bit after the optional subnormal right shift. -/
def FMulV8.stickyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let s := FMulV8.step3Of f a b
  if s.outputSubnormal then
    let w := FMulV3.manWithLeadingOneOf f s.resMan
    let d := s.rightShift.toNat
    s.stickyBit || s.roundBit
      || decide (w.toNat % 2 ^ Nat.min (f.mBits + 1) (d - 1) ≠ 0)
  else s.stickyBit

/-- Step-4 biased exponent after the optional subnormal adjustment. -/
def FMulV8.expAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  let s := FMulV8.step3Of f a b
  if s.outputSubnormal then
    BitVec.ofNat (f.eBits + 2) 0
  else s.expMulAdj

/-- Hardware tininess-before-rounding candidate. -/
def FMulV8.tinyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV8.outputSubnormalOf f a b

/-- Hardware tininess-after-rounding signal, computed from biased step 3. -/
def FMulV8.tinyAfterRoundOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let s := FMulV8.step3Of f a b
  let e := s.expMulAdj.toInt
  if decide (e < 0) then true
  else if decide (0 < e) then false
  else
    if s.resMan.toNat = 2 ^ f.mBits - 1 then
      ! FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          s.roundBit s.stickyBit (s.resMan.getLsbD 0)
    else true

/-- Step-6 finite state. -/
def FMulV8.finiteOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : FMulV8.Finite f :=
  let sign := FMulV3.specSign f a b
  let resMan4 := FMulV8.resManAfterShiftOf f a b
  let round4 := FMulV8.roundAfterShiftOf f a b
  let sticky4 := FMulV8.stickyAfterShiftOf f a b
  let expAfterShift := FMulV8.expAfterShiftOf f a b
  let increment := FAddV2.roundingLogic rm sign round4 sticky4
    (resMan4.getLsbD 0)
  let resManAfterPlus := FMulV2.mantAfterPlus f resMan4 increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expAfterPlus :=
    if carryAfterPlus then
      expAfterShift + BitVec.ofNat (f.eBits + 2) 1
    else expAfterShift
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  { expAfterPlus := expAfterPlus, resManFinal := resManFinal }

/-- Whether the rounded biased finite-path exponent overflows. -/
def FMulV8.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide ((f.eMax + (f.bias : Int)) <
    (FMulV8.finiteOf f a b rm).expAfterPlus.toInt)

/-- Finite V8 result, including overflow selection. -/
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

/-- V8 special-value selector, in the branch order of the Chisel step 6. -/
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

/-- Exception flags raised by FMulV8. -/
def FMulV8.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FMulV8.overflowOf f a b rm
  let discard :=
    FMulV8.roundAfterShiftOf f a b || FMulV8.stickyAfterShiftOf f a b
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
