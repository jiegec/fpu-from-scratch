import Fpu.FMul.Impl.FMulV6

/-!
# FMulV7 algorithm model

FMulV7 has the same datapath as FMulV6, but computes the subnormal-result
decision and the number of right shifts in step 3, in parallel with product
normalization, instead of recomputing them in step 4.  The extra step-3
signals are transcribed from `fpu/src/fpu/FMulV7.scala`; the remaining
datapath and the result/flag interface agree with FMulV6.
-/

namespace Fpu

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

/-- Step-3 significand product, left-shifted for a subnormal operand. -/
def FMulV7.mulLeftShiftedOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  let mul := FMulV6.mulOf f a b
  let hasSub := FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b
  if hasSub then
    BitVec.shiftLeft mul (FMulV6.manLeftShiftOf f a b)
  else
    mul

/-- Step-3 product exponent after undoing the subnormal left shift. -/
def FMulV7.expAfterOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  let expMul := BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)
  let hasSub := FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b
  if hasSub then
    expMul - BitVec.ofNat (f.eBits + 2) (FMulV6.manLeftShiftOf f a b)
  else
    expMul

/-- Step 3: normalize the product and, in parallel, decide whether the result
is subnormal and by how much it must be right-shifted. -/
def FMulV7.step3Of (f : Format) (a b : BitVec f.width) :
    FMulV7.Step3 f :=
  let mulLeftShifted := FMulV7.mulLeftShiftedOf f a b
  let expAfter := FMulV7.expAfterOf f a b
  let carry := mulLeftShifted.getLsbD (2 * f.mBits + 1)
  let resMan := FMulV2.resManOf f mulLeftShifted
  let roundBit := FMulV2.roundBitOf f mulLeftShifted
  let stickyBit := FMulV2.stickyBitOf f mulLeftShifted
  let expMulAdj :=
    if carry then expAfter + BitVec.ofNat (f.eBits + 2) 1 else expAfter
  -- `outputSubnormal` and `rightShift` are computed from the pre-carry
  -- exponent `expAfter`, exactly as in the Scala step-3 block:
  --   carry:    outputSubnormal := expAfter < -bias,
  --             rightShift      := (-bias) - expAfter
  --   no carry: outputSubnormal := expAfter < 1 - bias,
  --             rightShift      := (1 - bias) - expAfter
  -- and then truncated to the `eBits`-wide `rightShift` wire.
  let outputSubnormal :=
    if carry then decide (expAfter.toInt < -(f.bias : Int))
    else decide (expAfter.toInt < 1 - (f.bias : Int))
  let rightShift :=
    if carry then
      BitVec.ofInt f.eBits (-(f.bias : Int) - expAfter.toInt)
    else
      BitVec.ofInt f.eBits (1 - (f.bias : Int) - expAfter.toInt)
  { expMulAdj := expMulAdj, resMan := resMan,
    roundBit := roundBit, stickyBit := stickyBit,
    outputSubnormal := outputSubnormal, rightShift := rightShift }

/-- The significand with its implicit leading one restored. -/
def FMulV7.manWithLeadingOneOf (f : Format) (resMan : BitVec f.mBits) :
    BitVec (f.mBits + 1) :=
  BitVec.zeroExtend (f.mBits + 1) resMan
    + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

/-- Step-4 mantissa after the V7 subnormal right shift. -/
def FMulV7.resManAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  let s := FMulV7.step3Of f a b
  if s.outputSubnormal then
    BitVec.setWidth f.mBits
      (FMulV7.manWithLeadingOneOf f s.resMan >>> s.rightShift)
  else s.resMan

/-- Step-4 round bit after the V7 subnormal right shift. -/
def FMulV7.roundAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let s := FMulV7.step3Of f a b
  if s.outputSubnormal then
    let d := s.rightShift.toNat
    let w := FMulV7.manWithLeadingOneOf f s.resMan
    if d = 0 then false
    else if d ≤ f.mBits + 1 then w.getLsbD (d - 1)
    else false
  else s.roundBit

/-- Step-4 sticky bit after the V7 subnormal right shift. -/
def FMulV7.stickyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let s := FMulV7.step3Of f a b
  if s.outputSubnormal then
    let d := s.rightShift.toNat
    let w := FMulV7.manWithLeadingOneOf f s.resMan
    s.stickyBit || s.roundBit
      || decide (w.toNat % 2 ^ Nat.min (f.mBits + 1) (d - 1) ≠ 0)
  else s.stickyBit

/-- Step-4 exponent after the V7 subnormal adjustment. -/
def FMulV7.expAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 1) :=
  let s := FMulV7.step3Of f a b
  if s.outputSubnormal then
    BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))
  else
    BitVec.setWidth (f.eBits + 1) s.expMulAdj

/-- Hardware tininess-before-rounding candidate. -/
def FMulV7.tinyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  (FMulV7.step3Of f a b).outputSubnormal

/-- Hardware tininess-after-rounding signal, computed from V7 step 3. -/
def FMulV7.tinyAfterRoundOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let s := FMulV7.step3Of f a b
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
def FMulV7.finiteOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : FMulV4.Finite f :=
  let sign := FMulV3.specSign f a b
  let resMan4 := FMulV7.resManAfterShiftOf f a b
  let round4 := FMulV7.roundAfterShiftOf f a b
  let sticky4 := FMulV7.stickyAfterShiftOf f a b
  let expAfterShift := FMulV7.expAfterShiftOf f a b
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
def FMulV7.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide (f.eMax < (FMulV7.finiteOf f a b rm).expAfterPlus.toInt)

/-- Finite V7 result, including overflow selection. -/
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

/-- Exception flags raised by FMulV7. -/
def FMulV7.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FMulV7.overflowOf f a b rm
  let discard := FMulV7.roundAfterShiftOf f a b || FMulV7.stickyAfterShiftOf f a b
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
