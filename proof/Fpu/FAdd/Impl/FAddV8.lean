import Fpu.FAdd.Impl.FAddV7

/-!
# FAddV8 algorithm model

FAddV8 keeps the V7 step 1 and close path unchanged and replaces the far path
with the unified fixed-point alignment / conditional-negation formulation from
`fpu/src/fpu/FAddV8.scala`.  The far path aligns the unsigned magnitude of Y
with two guard/round positions and an OR-ed sticky bit, optionally negates the
aligned value, then normalizes the sum.  Step 4 selects overflow, special
values, and flags with the same observable behavior as V7.
-/

namespace Fpu

/-- V8 reuses V7's step-1 state verbatim. -/
abbrev FAddV8.Step1 (f : Format) := FAddV7.Step1 f

/-- V8 step 1 (identical to V7 in the Chisel source). -/
def FAddV8.step1 (f : Format) (a b : BitVec f.width) : FAddV8.Step1 f :=
  FAddV7.step1 f a b

/-- V8 reuses V7's close-path state verbatim. -/
abbrev FAddV8.Close (f : Format) := FAddV7.Close f

/-- V8 close path (identical to V7 in the Chisel source). -/
def FAddV8.step2Close (f : Format) (s : FAddV8.Step1 f)
    (rm : RoundingMode) : FAddV8.Close f :=
  FAddV7.step2Close f s rm

/-- Boolean OR reduction, matching Chisel's `orR`. -/
def FAddV8.orR {w : Nat} (x : BitVec w) : Bool :=
  decide (x.toNat ≠ 0)

/-- Far path: padded X magnitude, width `mBits+2`. -/
def FAddV8.farManXPad (f : Format) (s : FAddV8.Step1 f) : BitVec (f.mBits + 2) :=
  BitVec.zeroExtend (f.mBits + 2) s.manXActual

/-- Far path: padded Y magnitude with two low zero bits, width `mBits+4`. -/
def FAddV8.farManYPad (f : Format) (s : FAddV8.Step1 f) : BitVec (f.mBits + 4) :=
  BitVec.ofNat (f.mBits + 4) (s.manYActual.toNat * 4)

/-- Far path: logical right shift of the padded Y magnitude. -/
def FAddV8.farManYAfterShift (f : Format) (s : FAddV8.Step1 f) : BitVec (f.mBits + 4) :=
  BitVec.ushiftRight (FAddV8.farManYPad f s) s.expDiff.toNat

/-- Far path: left-shift amount used to gather Y's discarded sticky bits. -/
def FAddV8.stickyShift (f : Format) (s : FAddV8.Step1 f) : Nat :=
  if f.mBits + 3 < s.expDiff.toNat then 0
  else (f.mBits + 3) - s.expDiff.toNat

/-- Far path: Y shifted left by `stickyShift`, truncated to the Y width. -/
def FAddV8.farManYUpShifted (f : Format) (s : FAddV8.Step1 f) : BitVec (f.mBits + 1) :=
  BitVec.shiftLeft s.manYActual (FAddV8.stickyShift f s)

/-- Far path: OR of the aligned-out low bits of Y. -/
def FAddV8.farStickyBitOrig (f : Format) (s : FAddV8.Step1 f) : Bool :=
  FAddV8.orR (FAddV8.farManYUpShifted f s)

/-- Far path: aligned Y with guard/round/sticky at bits 2/1/0. -/
def FAddV8.farManYCat (f : Format) (s : FAddV8.Step1 f) : BitVec (f.mBits + 5) :=
  @BitVec.append (f.mBits + 4) 1 (FAddV8.farManYAfterShift f s)
    (BitVec.ofBool (FAddV8.farStickyBitOrig f s))

/-- Far path: optional two's-complement negation of the aligned Y. -/
def FAddV8.farManYFinal (f : Format) (s : FAddV8.Step1 f) : BitVec (f.mBits + 5) :=
  let cat := FAddV8.farManYCat f s
  let base := if s.subtract then ~~~cat else cat
  base + BitVec.ofNat (f.mBits + 5) (if s.subtract then 1 else 0)

/-- Far path: guard bit. -/
def FAddV8.farGuardBit (f : Format) (s : FAddV8.Step1 f) : Bool :=
  (FAddV8.farManYFinal f s).getLsbD 2

/-- Far path: round bit. -/
def FAddV8.farRoundBit (f : Format) (s : FAddV8.Step1 f) : Bool :=
  (FAddV8.farManYFinal f s).getLsbD 1

/-- Far path: sticky bit. -/
def FAddV8.farStickyBit (f : Format) (s : FAddV8.Step1 f) : Bool :=
  (FAddV8.farManYFinal f s).getLsbD 0

/-- Far path: high aligned Y bits after dropping guard/round/sticky. -/
def FAddV8.farManYDrop (f : Format) (s : FAddV8.Step1 f) : BitVec (f.mBits + 2) :=
  (FAddV8.farManYFinal f s).extractLsb' 3 (f.mBits + 2)

/-- Far path: aligned sum. -/
def FAddV8.farSum (f : Format) (s : FAddV8.Step1 f) : BitVec (f.mBits + 2) :=
  FAddV8.farManXPad f s + FAddV8.farManYDrop f s

/-- Far path: normalized mantissa before rounding. -/
def FAddV8.farNormResMan (f : Format) (s : FAddV8.Step1 f) : BitVec f.mBits :=
  let sum := FAddV8.farSum f s
  if sum.getLsbD (f.mBits + 1) then
    sum.extractLsb' 1 f.mBits
  else if sum.getLsbD f.mBits then
    sum.extractLsb' 0 f.mBits
  else
    BitVec.ofNat f.mBits
      ((sum.toNat % 2 ^ (f.mBits - 1)) * 2 + (if FAddV8.farGuardBit f s then 1 else 0))

/-- Far path: normalized unbiased exponent before rounding. -/
def FAddV8.farNormResExp (f : Format) (s : FAddV8.Step1 f) : BitVec (f.eBits + 1) :=
  let sum := FAddV8.farSum f s
  if sum.getLsbD (f.mBits + 1) then
    BitVec.signExtend (f.eBits + 1) s.expXActual + BitVec.ofNat (f.eBits + 1) 1
  else if sum.getLsbD f.mBits then
    BitVec.signExtend (f.eBits + 1) s.expXActual
  else
    BitVec.signExtend (f.eBits + 1) (s.expXActual - BitVec.ofNat f.eBits 1)

/-- Far path: round bit after normalization. -/
def FAddV8.farNormRound (f : Format) (s : FAddV8.Step1 f) : Bool :=
  let sum := FAddV8.farSum f s
  if sum.getLsbD (f.mBits + 1) then sum.getLsbD 0
  else if sum.getLsbD f.mBits then FAddV8.farGuardBit f s
  else FAddV8.farRoundBit f s

/-- Far path: sticky bit after normalization. -/
def FAddV8.farNormSticky (f : Format) (s : FAddV8.Step1 f) : Bool :=
  let sum := FAddV8.farSum f s
  if sum.getLsbD (f.mBits + 1) then
    FAddV8.farStickyBit f s || FAddV8.farRoundBit f s || FAddV8.farGuardBit f s
  else if sum.getLsbD f.mBits then
    FAddV8.farStickyBit f s || FAddV8.farRoundBit f s
  else FAddV8.farStickyBit f s

/-- Far path: both inputs are subnormal or zero. -/
def FAddV8.farBothSubnormal (f : Format) (s : FAddV8.Step1 f) : Bool :=
  s.isSubnormalOrZeroA && s.isSubnormalOrZeroB

/-- Far path: pre-rounding exponent. -/
def FAddV8.farResExp (f : Format) (s : FAddV8.Step1 f) : BitVec (f.eBits + 1) :=
  let sum := FAddV8.farSum f s
  if FAddV8.farBothSubnormal f s then
    if sum.getLsbD f.mBits then BitVec.ofInt (f.eBits + 1) f.eMin
    else BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))
  else FAddV8.farNormResExp f s

/-- Far path: pre-rounding mantissa. -/
def FAddV8.farResMan (f : Format) (s : FAddV8.Step1 f) : BitVec f.mBits :=
  if FAddV8.farBothSubnormal f s then
    (FAddV8.farSum f s).extractLsb' 0 f.mBits
  else FAddV8.farNormResMan f s

/-- Far path: pre-rounding round bit. -/
def FAddV8.farRoundBitAfterShift (f : Format) (s : FAddV8.Step1 f) : Bool :=
  if FAddV8.farBothSubnormal f s then false else FAddV8.farNormRound f s

/-- Far path: pre-rounding sticky bit. -/
def FAddV8.farStickyBitAfterShift (f : Format) (s : FAddV8.Step1 f) : Bool :=
  if FAddV8.farBothSubnormal f s then false else FAddV8.farNormSticky f s

/-- Far path: result sign. -/
def FAddV8.farResSign (f : Format) (s : FAddV8.Step1 f) : Bool :=
  s.signX

/-- Far path: rounding increment. -/
def FAddV8.farIncrement (f : Format) (s : FAddV8.Step1 f) (rm : RoundingMode) : Bool :=
  FAddV2.roundingLogic rm (FAddV8.farResSign f s)
    (FAddV8.farRoundBitAfterShift f s) (FAddV8.farStickyBitAfterShift f s)
    ((FAddV8.farResMan f s).getLsbD 0)

/-- Far path: mantissa after adding the rounding increment. -/
def FAddV8.farResManAfterPlus (f : Format) (s : FAddV8.Step1 f)
    (rm : RoundingMode) : BitVec (f.mBits + 1) :=
  BitVec.zeroExtend (f.mBits + 1) (FAddV8.farResMan f s) +
    BitVec.ofNat (f.mBits + 1) (if FAddV8.farIncrement f s rm then 1 else 0)

/-- Far path: carry out of the rounded mantissa. -/
def FAddV8.farCarryAfterPlus (f : Format) (s : FAddV8.Step1 f)
    (rm : RoundingMode) : Bool :=
  (FAddV8.farResManAfterPlus f s rm).getLsbD f.mBits

/-- Far path: final rounded mantissa. -/
def FAddV8.farResManFinal (f : Format) (s : FAddV8.Step1 f)
    (rm : RoundingMode) : BitVec f.mBits :=
  if FAddV8.farCarryAfterPlus f s rm then BitVec.ofNat f.mBits 0
  else (FAddV8.farResManAfterPlus f s rm).extractLsb' 0 f.mBits

/-- Far path: adjusted unbiased exponent. -/
def FAddV8.farExpAdj (f : Format) (s : FAddV8.Step1 f)
    (rm : RoundingMode) : BitVec (f.eBits + 2) :=
  let base := BitVec.signExtend (f.eBits + 2) (FAddV8.farResExp f s)
  if FAddV8.farCarryAfterPlus f s rm then
    base + BitVec.ofNat (f.eBits + 2) 1
  else base

/-- State produced by the far path after its internal rounding. -/
structure FAddV8.Far (f : Format) where
  resSign : Bool
  resExp : BitVec (f.eBits + 1)
  resMan : BitVec f.mBits
  resManAfterPlus : BitVec (f.mBits + 1)
  carryAfterPlus : Bool
  resManFinal : BitVec f.mBits
  expAdj : BitVec (f.eBits + 2)
  roundBitAfterShift : Bool
  stickyBitAfterShift : Bool

/-- Far path of FAddV8. -/
def FAddV8.step2Far (f : Format) (s : FAddV8.Step1 f)
    (rm : RoundingMode) : FAddV8.Far f :=
  { resSign := FAddV8.farResSign f s,
    resExp := FAddV8.farResExp f s,
    resMan := FAddV8.farResMan f s,
    resManAfterPlus := FAddV8.farResManAfterPlus f s rm,
    carryAfterPlus := FAddV8.farCarryAfterPlus f s rm,
    resManFinal := FAddV8.farResManFinal f s rm,
    expAdj := FAddV8.farExpAdj f s rm,
    roundBitAfterShift := FAddV8.farRoundBitAfterShift f s,
    stickyBitAfterShift := FAddV8.farStickyBitAfterShift f s }

/-- Step 3 of FAddV8: select far or close path. -/
structure FAddV8.Step3 (f : Format) where
  useFar : Bool
  resSign : Bool
  resManFinal : BitVec f.mBits
  expAdj : BitVec (f.eBits + 2)
  roundBitAfterShift : Bool
  stickyBitAfterShift : Bool

/-- Step 3 of FAddV8. -/
def FAddV8.step3 (f : Format) (s : FAddV8.Step1 f)
    (far : FAddV8.Far f) (close : FAddV8.Close f) : FAddV8.Step3 f :=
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

/-! ### Step 4: overflow, special values, and flags -/

/-- Signed overflow condition for the widened exponent. -/
def FAddV8.finiteOverflow (f : Format) (st : FAddV8.Step3 f) : Bool :=
  decide (f.eMax < st.expAdj.toInt)

/-- Exponent field selected on overflow. -/
def FAddV8.overflowExp (f : Format) (st : FAddV8.Step3 f)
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
def FAddV8.overflowMan (f : Format) (st : FAddV8.Step3 f)
    (rm : RoundingMode) : BitVec f.mBits :=
  let manInf := BitVec.ofNat f.mBits 0
  let manMaxFinite := BitVec.ofNat f.mBits (2 ^ f.mBits - 1)
  if rm = RoundingMode.RDN then
    if st.resSign then manInf else manMaxFinite
  else if rm = RoundingMode.RUP then
    if st.resSign then manMaxFinite else manInf
  else if rm = RoundingMode.RTZ then manMaxFinite
  else manInf

/-- Finite-path biased exponent, matching V8's wide add then low-bit truncation. -/
def FAddV8.finiteExp (f : Format) (st : FAddV8.Step3 f)
    (rm : RoundingMode) : BitVec f.eBits :=
  if FAddV8.finiteOverflow f st then FAddV8.overflowExp f st rm
  else BitVec.setWidth f.eBits
    (st.expAdj + BitVec.ofInt (f.eBits + 2) (f.bias : Int))

/-- Finite-path mantissa. -/
def FAddV8.finiteMan (f : Format) (st : FAddV8.Step3 f)
    (rm : RoundingMode) : BitVec f.mBits :=
  if FAddV8.finiteOverflow f st then FAddV8.overflowMan f st rm
  else st.resManFinal

/-- Finite-path flags. -/
def FAddV8.finiteFlags (f : Format) (st : FAddV8.Step3 f) : Flags :=
  let overflow := FAddV8.finiteOverflow f st
  { invalid := false, divideByZero := false, overflow := overflow,
    underflow := false,
    inexact := st.roundBitAfterShift || st.stickyBitAfterShift || overflow }

/-- Finite-path packed result. -/
def FAddV8.finiteRes (f : Format) (st : FAddV8.Step3 f)
    (rm : RoundingMode) : BitVec f.width :=
  f.pack (BitVec.ofBool st.resSign) (FAddV8.finiteExp f st rm)
    (FAddV8.finiteMan f st rm)

/-- Step 4 of FAddV8: overflow selection, special values, and flags. -/
def FAddV8.step4 (f : Format) (s : FAddV8.Step1 f) (st : FAddV8.Step3 f)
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
    (FAddV8.finiteRes f st rm, FAddV8.finiteFlags f st)

/-- Bit-accurate model of FAddV8. -/
def FAddV8 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (_tm : TininessMode) : BitVec f.width × Flags :=
  let s := FAddV8.step1 f a b
  let far := FAddV8.step2Far f s rm
  let close := FAddV8.step2Close f s rm
  let st := FAddV8.step3 f s far close
  FAddV8.step4 f s st rm

end Fpu
