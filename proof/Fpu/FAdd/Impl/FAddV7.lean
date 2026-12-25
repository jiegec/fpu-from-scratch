import Fpu.FAdd.Impl.FAddV4

/-!
# FAddV7 algorithm model

FAddV7 follows V6's far/close decomposition and adds the two timing
optimizations of `fpu/src/fpu/FAddV7.scala`: exponent-only subnormal-or-zero
detection in step 1, and the expDiff LSB check in the close path.  The
definitions below follow the Chisel source wire-by-wire.
-/

namespace Fpu

/-- V7's exponent-only subnormal-or-zero test, matching `exp === 0.U`. -/
def FAddV7.isSubnormalOrZeroField (f : Format) (e : BitVec f.eBits) : Bool :=
  decide (e.toNat = 0)

/-- V7 actual exponent: zero/subnormal exponents clamp to `eMin`. -/
def FAddV7.expActualOf (f : Format) (e : BitVec f.eBits) : BitVec f.eBits :=
  if FAddV7.isSubnormalOrZeroField f e then
    BitVec.ofInt f.eBits f.eMin
  else
    e - BitVec.ofNat f.eBits f.bias

/-- V7 actual significand: zero/subnormal inputs have no implicit leading one. -/
def FAddV7.manActualOf (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : BitVec (f.mBits + 1) :=
  if FAddV7.isSubnormalOrZeroField f e then
    BitVec.zeroExtend (f.mBits + 1) m
  else
    BitVec.zeroExtend (f.mBits + 1) m +
      BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

/-- State produced by step 1 of FAddV7: unpacked fields, classifications,
actual exponents and significands, and the sorted operands. -/
structure FAddV7.Step1 (f : Format) where
  signA : Bool
  signB : Bool
  expA : BitVec f.eBits
  expB : BitVec f.eBits
  manA : BitVec f.mBits
  manB : BitVec f.mBits
  isZeroA : Bool
  isSubnormalA : Bool
  isInfA : Bool
  isNaNA : Bool
  isSNaNA : Bool
  isZeroB : Bool
  isSubnormalB : Bool
  isSubnormalOrZeroA : Bool
  isSubnormalOrZeroB : Bool
  isInfB : Bool
  isNaNB : Bool
  isSNaNB : Bool
  expAActual : BitVec f.eBits
  expBActual : BitVec f.eBits
  manAActual : BitVec (f.mBits + 1)
  manBActual : BitVec (f.mBits + 1)
  signX : Bool
  expXActual : BitVec f.eBits
  expYActual : BitVec f.eBits
  manXActual : BitVec (f.mBits + 1)
  manYActual : BitVec (f.mBits + 1)
  expDiff : BitVec f.eBits
  subtract : Bool

/-- Step 1 of FAddV7. -/
def FAddV7.step1 (f : Format) (a b : BitVec f.width) : FAddV7.Step1 f :=
  let signA := (f.signField a).getLsbD 0
  let signB := (f.signField b).getLsbD 0
  let expA := f.expField a
  let expB := f.expField b
  let manA := f.manField a
  let manB := f.manField b
  let isZeroA := f.isZero a
  let isSubnormalA := FAddV3.isSubnormalField f expA manA
  let isInfA := f.isInf a
  let isNaNA := f.isNaN a
  let isSNaNA := f.isSNaN a
  let isZeroB := f.isZero b
  let isSubnormalB := FAddV3.isSubnormalField f expB manB
  let isSubnormalOrZeroA := FAddV7.isSubnormalOrZeroField f expA
  let isSubnormalOrZeroB := FAddV7.isSubnormalOrZeroField f expB
  let isInfB := f.isInf b
  let isNaNB := f.isNaN b
  let isSNaNB := f.isSNaN b
  let expAActual := FAddV7.expActualOf f expA
  let expBActual := FAddV7.expActualOf f expB
  let manAActual := FAddV7.manActualOf f expA manA
  let manBActual := FAddV7.manActualOf f expB manB
  let bLarger := expA < expB
  let signX := if bLarger then signB else signA
  let expXActual := if bLarger then expBActual else expAActual
  let expYActual := if bLarger then expAActual else expBActual
  let manXActual := if bLarger then manBActual else manAActual
  let manYActual := if bLarger then manAActual else manBActual
  let expDiff := expXActual - expYActual
  let subtract := signA != signB
  { signA := signA, signB := signB, expA := expA, expB := expB,
    manA := manA, manB := manB,
    isZeroA := isZeroA, isSubnormalA := isSubnormalA, isInfA := isInfA,
    isNaNA := isNaNA, isSNaNA := isSNaNA,
    isZeroB := isZeroB, isSubnormalB := isSubnormalB,
    isSubnormalOrZeroA := isSubnormalOrZeroA,
    isSubnormalOrZeroB := isSubnormalOrZeroB, isInfB := isInfB,
    isNaNB := isNaNB, isSNaNB := isSNaNB,
    expAActual := expAActual, expBActual := expBActual,
    manAActual := manAActual, manBActual := manBActual,
    signX := signX, expXActual := expXActual,
    expYActual := expYActual, manXActual := manXActual,
    manYActual := manYActual, expDiff := expDiff,
    subtract := subtract }

/-- State produced by the far path after its internal rounding step. -/
structure FAddV7.Far (f : Format) where
  resSign : Bool
  resExp : BitVec (f.eBits + 1)
  resMan : BitVec f.mBits
  resManAfterPlus : BitVec (f.mBits + 1)
  carryAfterPlus : Bool
  resManFinal : BitVec f.mBits
  expAdj : BitVec (f.eBits + 2)
  roundBitAfterShift : Bool
  stickyBitAfterShift : Bool

/-- Far path: signed X addend, widened to the far sum width. -/
def FAddV7.farManXSigned (f : Format) (s : FAddV7.Step1 f) : BitVec (f.mBits + 2) :=
  BitVec.zeroExtend (f.mBits + 2) s.manXActual

/-- Far path: signed Y addend, negated for subtraction. -/
def FAddV7.farManYSigned (f : Format) (s : FAddV7.Step1 f) : BitVec (f.mBits + 2) :=
  FAddV3.manYSigned f s.manYActual s.subtract

/-- Far path: arithmetic right shift of the signed Y addend by `expDiff`. -/
def FAddV7.farManYAfterShift (f : Format) (s : FAddV7.Step1 f) : BitVec (f.mBits + 2) :=
  FAddV3.manYAfterShift f s.manYActual s.subtract s.expDiff.toNat

/-- Far path: guard bit. -/
def FAddV7.farGuardBit (f : Format) (s : FAddV7.Step1 f) : Bool :=
  FAddV3.farGuardBit f (FAddV7.farManYSigned f s) s.expDiff.toNat

/-- Far path: round bit. -/
def FAddV7.farRoundBit (f : Format) (s : FAddV7.Step1 f) : Bool :=
  FAddV3.farRoundBit f (FAddV7.farManYSigned f s) s.expDiff.toNat

/-- Far path: sticky bit. -/
def FAddV7.farStickyBit (f : Format) (s : FAddV7.Step1 f) : Bool :=
  FAddV3.farStickyBit f (FAddV7.farManYSigned f s) s.expDiff.toNat

/-- Far path: aligned sum. -/
def FAddV7.farSum (f : Format) (s : FAddV7.Step1 f) : BitVec (f.mBits + 2) :=
  FAddV7.farManXSigned f s + FAddV7.farManYAfterShift f s

/-- Far path: normalized mantissa before rounding. -/
def FAddV7.farNormResMan (f : Format) (s : FAddV7.Step1 f) : BitVec f.mBits :=
  let sum := FAddV7.farSum f s
  if sum.getLsbD (f.mBits + 1) then
    sum.extractLsb' 1 f.mBits
  else if sum.getLsbD f.mBits then
    sum.extractLsb' 0 f.mBits
  else
    BitVec.ofNat f.mBits
      ((sum.toNat % 2 ^ (f.mBits - 1)) * 2 + (if FAddV7.farGuardBit f s then 1 else 0))

/-- Far path: normalized unbiased exponent before rounding. -/
def FAddV7.farNormResExp (f : Format) (s : FAddV7.Step1 f) : BitVec (f.eBits + 1) :=
  let sum := FAddV7.farSum f s
  if sum.getLsbD (f.mBits + 1) then
    BitVec.signExtend (f.eBits + 1) s.expXActual + BitVec.ofNat (f.eBits + 1) 1
  else if sum.getLsbD f.mBits then
    BitVec.signExtend (f.eBits + 1) s.expXActual
  else
    BitVec.signExtend (f.eBits + 1) (s.expXActual - BitVec.ofNat f.eBits 1)

/-- Far path: rounding bit after normalization. -/
def FAddV7.farNormRound (f : Format) (s : FAddV7.Step1 f) : Bool :=
  let sum := FAddV7.farSum f s
  if sum.getLsbD (f.mBits + 1) then sum.getLsbD 0
  else if sum.getLsbD f.mBits then FAddV7.farGuardBit f s
  else FAddV7.farRoundBit f s

/-- Far path: sticky bit after normalization. -/
def FAddV7.farNormSticky (f : Format) (s : FAddV7.Step1 f) : Bool :=
  let sum := FAddV7.farSum f s
  if sum.getLsbD (f.mBits + 1) then
    FAddV7.farStickyBit f s || FAddV7.farRoundBit f s || FAddV7.farGuardBit f s
  else if sum.getLsbD f.mBits then
    FAddV7.farStickyBit f s || FAddV7.farRoundBit f s
  else FAddV7.farStickyBit f s

/-- Far path: both inputs are subnormal. -/
def FAddV7.farBothSubnormal (f : Format) (s : FAddV7.Step1 f) : Bool :=
  s.isSubnormalOrZeroA && s.isSubnormalOrZeroB

/-- Far path: pre-rounding exponent, including the both-subnormal override. -/
def FAddV7.farResExp (f : Format) (s : FAddV7.Step1 f) : BitVec (f.eBits + 1) :=
  let sum := FAddV7.farSum f s
  if FAddV7.farBothSubnormal f s then
    if sum.getLsbD f.mBits then BitVec.ofInt (f.eBits + 1) f.eMin
    else BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))
  else FAddV7.farNormResExp f s

/-- Far path: pre-rounding mantissa, including the both-subnormal override. -/
def FAddV7.farResMan (f : Format) (s : FAddV7.Step1 f) : BitVec f.mBits :=
  if FAddV7.farBothSubnormal f s then
    (FAddV7.farSum f s).extractLsb' 0 f.mBits
  else FAddV7.farNormResMan f s

/-- Far path: pre-rounding round bit. -/
def FAddV7.farRoundBitAfterShift (f : Format) (s : FAddV7.Step1 f) : Bool :=
  if FAddV7.farBothSubnormal f s then false else FAddV7.farNormRound f s

/-- Far path: pre-rounding sticky bit. -/
def FAddV7.farStickyBitAfterShift (f : Format) (s : FAddV7.Step1 f) : Bool :=
  if FAddV7.farBothSubnormal f s then false else FAddV7.farNormSticky f s

/-- Far path: result sign. -/
def FAddV7.farResSign (f : Format) (s : FAddV7.Step1 f) : Bool :=
  s.signX

/-- Far path: rounding increment. -/
def FAddV7.farIncrement (f : Format) (s : FAddV7.Step1 f) (rm : RoundingMode) : Bool :=
  FAddV2.roundingLogic rm (FAddV7.farResSign f s)
    (FAddV7.farRoundBitAfterShift f s) (FAddV7.farStickyBitAfterShift f s)
    ((FAddV7.farResMan f s).getLsbD 0)

/-- Far path: mantissa after adding the rounding increment. -/
def FAddV7.farResManAfterPlus (f : Format) (s : FAddV7.Step1 f)
    (rm : RoundingMode) : BitVec (f.mBits + 1) :=
  BitVec.zeroExtend (f.mBits + 1) (FAddV7.farResMan f s) +
    BitVec.ofNat (f.mBits + 1) (if FAddV7.farIncrement f s rm then 1 else 0)

/-- Far path: carry out of the rounded mantissa. -/
def FAddV7.farCarryAfterPlus (f : Format) (s : FAddV7.Step1 f)
    (rm : RoundingMode) : Bool :=
  (FAddV7.farResManAfterPlus f s rm).getLsbD f.mBits

/-- Far path: final rounded mantissa. -/
def FAddV7.farResManFinal (f : Format) (s : FAddV7.Step1 f)
    (rm : RoundingMode) : BitVec f.mBits :=
  if FAddV7.farCarryAfterPlus f s rm then BitVec.ofNat f.mBits 0
  else (FAddV7.farResManAfterPlus f s rm).extractLsb' 0 f.mBits

/-- Far path: adjusted unbiased exponent after rounding, at the wide width. -/
def FAddV7.farExpAdj (f : Format) (s : FAddV7.Step1 f)
    (rm : RoundingMode) : BitVec (f.eBits + 2) :=
  let base := BitVec.signExtend (f.eBits + 2) (FAddV7.farResExp f s)
  if FAddV7.farCarryAfterPlus f s rm then
    base + BitVec.ofNat (f.eBits + 2) 1
  else base

/-- Far path of FAddV7, including its internal rounding. -/
def FAddV7.step2Far (f : Format) (s : FAddV7.Step1 f)
    (rm : RoundingMode) : FAddV7.Far f :=
  { resSign := FAddV7.farResSign f s,
    resExp := FAddV7.farResExp f s,
    resMan := FAddV7.farResMan f s,
    resManAfterPlus := FAddV7.farResManAfterPlus f s rm,
    carryAfterPlus := FAddV7.farCarryAfterPlus f s rm,
    resManFinal := FAddV7.farResManFinal f s rm,
    expAdj := FAddV7.farExpAdj f s rm,
    roundBitAfterShift := FAddV7.farRoundBitAfterShift f s,
    stickyBitAfterShift := FAddV7.farStickyBitAfterShift f s }

/-- State produced by the close path. -/
structure FAddV7.Close (f : Format) where
  sumNegative : Bool
  sumAbsolute : BitVec (f.mBits + 2)
  sumIsZero : Bool
  leadingZeros : Nat
  expNorm : BitVec (Nat.max f.eBits (log2Ceil (f.mBits + 2) + 1) + 1)
  outputSubnormal : Bool
  resSign : Bool
  resMan : BitVec f.mBits
  resExp : BitVec (f.eBits + 1)
  roundBitAfterShift : Bool
  stickyBitAfterShift : Bool

/-- Close path: left-shifted X significand. -/
def FAddV7.closeShiftedManX (f : Format) (s : FAddV7.Step1 f) : BitVec (f.mBits + 2) :=
  if (s.expDiff.getLsbD 0) = false then
    BitVec.zeroExtend (f.mBits + 2) s.manXActual
  else
    BitVec.ofNat (f.mBits + 2) (s.manXActual.toNat <<< 1)

/-- Close path: widened signed X. -/
def FAddV7.closeManXSigned (f : Format) (s : FAddV7.Step1 f) : BitVec (f.mBits + 4) :=
  BitVec.zeroExtend (f.mBits + 4) (FAddV7.closeShiftedManX f s)

/-- Close path: widened positive Y. -/
def FAddV7.closeManYSigned (f : Format) (s : FAddV7.Step1 f) : BitVec (f.mBits + 4) :=
  BitVec.zeroExtend (f.mBits + 4) s.manYActual

/-- Close path: `X - Y`. -/
def FAddV7.closeSum1 (f : Format) (s : FAddV7.Step1 f) : BitVec (f.mBits + 4) :=
  FAddV7.closeManXSigned f s - FAddV7.closeManYSigned f s

/-- Close path: `Y - X`. -/
def FAddV7.closeSum2 (f : Format) (s : FAddV7.Step1 f) : BitVec (f.mBits + 4) :=
  FAddV7.closeManYSigned f s - FAddV7.closeManXSigned f s

/-- Close path: sign of `X - Y`. -/
def FAddV7.closeSumNegative (f : Format) (s : FAddV7.Step1 f) : Bool :=
  (FAddV7.closeSum1 f s).getLsbD (f.mBits + 3)

/-- Close path: absolute difference, at the close result width. -/
def FAddV7.closeSumAbsolute (f : Format) (s : FAddV7.Step1 f) : BitVec (f.mBits + 2) :=
  if FAddV7.closeSumNegative f s then
    (FAddV7.closeSum2 f s).extractLsb' 0 (f.mBits + 2)
  else
    (FAddV7.closeSum1 f s).extractLsb' 0 (f.mBits + 2)

/-- Close path: absolute difference is zero. -/
def FAddV7.closeSumIsZero (f : Format) (s : FAddV7.Step1 f) : Bool :=
  (FAddV7.closeSumAbsolute f s).toNat = 0

/-- Close path: leading-zero count of the absolute difference. -/
def FAddV7.closeLeadingZeros (f : Format) (s : FAddV7.Step1 f) : Nat :=
  f.mBits - Nat.log2 ((FAddV7.closeSumAbsolute f s).toNat % 2 ^ (f.mBits + 1))

/-- Close path: normalized exponent. -/
def FAddV7.closeExpNorm (f : Format) (s : FAddV7.Step1 f) : BitVec (Nat.max f.eBits (log2Ceil (f.mBits + 2) + 1) + 1) :=
  FAddV3.closeExpNorm f s.expYActual (FAddV7.closeLeadingZeros f s)

/-- Close path: normalized exponent is below the normal range. -/
def FAddV7.closeOutputSubnormal (f : Format) (s : FAddV7.Step1 f) : Bool :=
  FAddV3.closeOutputSubnormal f s.expYActual (FAddV7.closeLeadingZeros f s)

/-- Close path: result sign. -/
def FAddV7.closeResSign (f : Format) (s : FAddV7.Step1 f)
    (rm : RoundingMode) : Bool :=
  if FAddV7.closeSumIsZero f s then
    s.subtract && decide (rm = RoundingMode.RDN)
  else s.signX != FAddV7.closeSumNegative f s

/-- Close path: leading one is at bit `mBits + 1`. -/
def FAddV7.closeTopOne (f : Format) (s : FAddV7.Step1 f) : Bool :=
  (FAddV7.closeSumAbsolute f s).getLsbD (f.mBits + 1)

/-- Close path: result mantissa after the top-one rounding. -/
def FAddV7.closeResMan (f : Format) (s : FAddV7.Step1 f)
    (rm : RoundingMode) : BitVec f.mBits :=
  let sumAbsolute := FAddV7.closeSumAbsolute f s
  if FAddV7.closeSumIsZero f s then BitVec.ofNat f.mBits 0
  else if FAddV7.closeTopOne f s then
    let man := sumAbsolute.extractLsb' 1 f.mBits
    let roundBit := sumAbsolute.getLsbD 0
    let increment := FAddV2.roundingLogic rm (FAddV7.closeResSign f s rm)
      roundBit false (man.getLsbD 0)
    if increment then man + BitVec.ofNat f.mBits 1 else man
  else if FAddV7.closeOutputSubnormal f s then
    FAddV3.closeSubnormalMan f sumAbsolute.toNat
      (FAddV3.closeLeftShift f s.expYActual)
  else
    FAddV3.closeNormalMan f sumAbsolute.toNat (FAddV7.closeLeadingZeros f s)

/-- Close path: round bit after the shift. -/
def FAddV7.closeRoundBitAfterShift (f : Format) (s : FAddV7.Step1 f) : Bool :=
  if FAddV7.closeSumIsZero f s then false
  else if FAddV7.closeTopOne f s then (FAddV7.closeSumAbsolute f s).getLsbD 0
  else false

/-- Close path: result exponent field, before adding the bias in step 4. -/
def FAddV7.closeResExp (f : Format) (s : FAddV7.Step1 f) : BitVec (f.eBits + 1) :=
  if FAddV7.closeSumIsZero f s then BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))
  else if FAddV7.closeTopOne f s then
    BitVec.signExtend (f.eBits + 1) s.expYActual + BitVec.ofNat (f.eBits + 1) 1
  else if FAddV7.closeOutputSubnormal f s then
    BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))
  else
    BitVec.setWidth (f.eBits + 1) (FAddV7.closeExpNorm f s)

/-- Close path of FAddV7: subtraction with exponent difference at most one. -/
def FAddV7.step2Close (f : Format) (s : FAddV7.Step1 f)
    (rm : RoundingMode) : FAddV7.Close f :=
  { sumNegative := FAddV7.closeSumNegative f s,
    sumAbsolute := FAddV7.closeSumAbsolute f s,
    sumIsZero := FAddV7.closeSumIsZero f s,
    leadingZeros := FAddV7.closeLeadingZeros f s,
    expNorm := FAddV7.closeExpNorm f s,
    outputSubnormal := FAddV7.closeOutputSubnormal f s,
    resSign := FAddV7.closeResSign f s rm,
    resMan := FAddV7.closeResMan f s rm,
    resExp := FAddV7.closeResExp f s,
    roundBitAfterShift := FAddV7.closeRoundBitAfterShift f s,
    stickyBitAfterShift := false }

/-- Step 3 of FAddV7: select the far or close path. -/
structure FAddV7.Step3 (f : Format) where
  useFar : Bool
  resSign : Bool
  resManFinal : BitVec f.mBits
  expAdj : BitVec (f.eBits + 2)
  roundBitAfterShift : Bool
  stickyBitAfterShift : Bool

/-- Step 3 of FAddV7. -/
def FAddV7.step3 (f : Format) (s : FAddV7.Step1 f)
    (far : FAddV7.Far f) (close : FAddV7.Close f) : FAddV7.Step3 f :=
  let useFar := decide (2 ≤ s.expDiff.toNat) || !s.subtract
  { useFar := useFar,
    resSign := if useFar then far.resSign else close.resSign,
    resManFinal := if useFar then far.resManFinal else close.resMan,
    expAdj :=
      if useFar then far.expAdj
      else BitVec.signExtend (f.eBits + 2) close.resExp,
    roundBitAfterShift :=
      if useFar then far.roundBitAfterShift else close.roundBitAfterShift,
    stickyBitAfterShift :=
      if useFar then far.stickyBitAfterShift else close.stickyBitAfterShift }

/-! ### Step 4: finite-result helpers -/

/-- Overflow condition of the finite path. -/
def FAddV7.finiteOverflow (f : Format) (st : FAddV7.Step3 f) : Bool :=
  decide (f.eMax < st.expAdj.toInt)

/-- Exponent field selected on overflow. -/
def FAddV7.overflowExp (f : Format) (st : FAddV7.Step3 f)
    (rm : RoundingMode) : BitVec f.eBits :=
  let expInf := BitVec.ofNat f.eBits (2 ^ f.eBits - 1)
  let expMaxFinite := BitVec.ofNat f.eBits (2 ^ f.eBits - 2)
  if rm = RoundingMode.RDN then
    if st.resSign then expInf else expMaxFinite
  else if rm = RoundingMode.RUP then
    if st.resSign then expMaxFinite else expInf
  else if rm = RoundingMode.RTZ then expMaxFinite
  else expInf

/-- Mantissa field selected on overflow. -/
def FAddV7.overflowMan (f : Format) (st : FAddV7.Step3 f)
    (rm : RoundingMode) : BitVec f.mBits :=
  let manInf := BitVec.ofNat f.mBits 0
  let manMaxFinite := BitVec.ofNat f.mBits (2 ^ f.mBits - 1)
  if rm = RoundingMode.RDN then
    if st.resSign then manInf else manMaxFinite
  else if rm = RoundingMode.RUP then
    if st.resSign then manMaxFinite else manInf
  else if rm = RoundingMode.RTZ then manMaxFinite
  else manInf

/-- Finite-path exponent field. -/
def FAddV7.finiteExp (f : Format) (st : FAddV7.Step3 f)
    (rm : RoundingMode) : BitVec f.eBits :=
  if FAddV7.finiteOverflow f st then FAddV7.overflowExp f st rm
  else st.expAdj.extractLsb' 0 f.eBits + BitVec.ofNat f.eBits f.bias

/-- Finite-path mantissa field. -/
def FAddV7.finiteMan (f : Format) (st : FAddV7.Step3 f)
    (rm : RoundingMode) : BitVec f.mBits :=
  if FAddV7.finiteOverflow f st then FAddV7.overflowMan f st rm
  else st.resManFinal

/-- Finite-path flags. -/
def FAddV7.finiteFlags (f : Format) (st : FAddV7.Step3 f) : Flags :=
  let overflow := FAddV7.finiteOverflow f st
  { invalid := false, divideByZero := false, overflow := overflow,
    underflow := false,
    inexact := st.roundBitAfterShift || st.stickyBitAfterShift || overflow }

/-- Finite-path packed result. -/
def FAddV7.finiteRes (f : Format) (st : FAddV7.Step3 f)
    (rm : RoundingMode) : BitVec f.width :=
  f.pack (BitVec.ofBool st.resSign) (FAddV7.finiteExp f st rm)
    (FAddV7.finiteMan f st rm)

/-- Step 4 of FAddV7: overflow selection, special values, and flags. -/
def FAddV7.step4 (f : Format) (s : FAddV7.Step1 f) (st : FAddV7.Step3 f)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  let expInf := BitVec.ofNat f.eBits (2 ^ f.eBits - 1)
  let manInf := BitVec.ofNat f.mBits 0
  let expQNaN := expInf
  let manQNaN := BitVec.ofNat f.mBits (2 ^ (f.mBits - 1))
  let expZero := BitVec.ofNat f.eBits 0
  let manZero := BitVec.ofNat f.mBits 0
  if s.isNaNA || s.isNaNB then
    (f.pack (BitVec.ofBool false) expQNaN manQNaN,
      { invalid := s.isSNaNA || s.isSNaNB, divideByZero := false,
        overflow := false, underflow := false, inexact := false })
  else if s.isInfA && s.isInfB then
    if s.signA = s.signB then
      (f.pack (BitVec.ofBool s.signA) expInf manInf, Flags.zero)
    else
      (f.pack (BitVec.ofBool false) expQNaN manQNaN,
        { invalid := true, divideByZero := false, overflow := false,
          underflow := false, inexact := false })
  else if s.isInfA then
    (f.pack (BitVec.ofBool s.signA) expInf manInf, Flags.zero)
  else if s.isInfB then
    (f.pack (BitVec.ofBool s.signB) expInf manInf, Flags.zero)
  else if s.isZeroA && s.isZeroB then
    if s.signA = s.signB then
      (f.pack (BitVec.ofBool s.signA) expZero manZero, Flags.zero)
    else
      (f.pack (BitVec.ofBool (decide (rm = RoundingMode.RDN))) expZero manZero,
        Flags.zero)
  else if s.isZeroA then
    (f.pack (BitVec.ofBool s.signB) s.expB s.manB, Flags.zero)
  else if s.isZeroB then
    (f.pack (BitVec.ofBool s.signA) s.expA s.manA, Flags.zero)
  else
    (FAddV7.finiteRes f st rm, FAddV7.finiteFlags f st)

/-- Bit-accurate model of FAddV7. -/
def FAddV7 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (_tm : TininessMode) : BitVec f.width × Flags :=
  let s := FAddV7.step1 f a b
  let far := FAddV7.step2Far f s rm
  let close := FAddV7.step2Close f s rm
  let st := FAddV7.step3 f s far close
  FAddV7.step4 f s st rm

end Fpu
