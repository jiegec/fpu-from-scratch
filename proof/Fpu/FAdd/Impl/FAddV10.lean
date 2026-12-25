import Fpu.FAdd.Impl.FAddV9

/-!
# FAddV10 algorithm model

FAddV10 keeps biased exponent fields from step 1 through the result.  The far
path places X and Y at fixed bit positions, detects overflow per normalization
case, and selects the final fields with the one-hot case conditions.  The close
path is the V9 close path expressed in biased exponents.

The far-path mantissa datapath and the close-path mantissa datapath are shared
with V9 through a projection of the V10 step-1 state to the V9 step-1 state.
The exponent datapath stays biased and is modeled at the wider `eBits+2` width
used by the surrounding Lean models.
-/

namespace Fpu

/-- V10 step-1 state: biased exponents at every stage. -/
structure FAddV10.Step1 (f : Format) where
  signA : Bool
  signB : Bool
  expA : BitVec f.eBits
  expB : BitVec f.eBits
  manA : BitVec f.mBits
  manB : BitVec f.mBits
  isZeroA : Bool
  isZeroB : Bool
  isInfA : Bool
  isInfB : Bool
  isNaNA : Bool
  isNaNB : Bool
  isSNaNA : Bool
  isSNaNB : Bool
  isSubnormalOrZeroA : Bool
  isSubnormalOrZeroB : Bool
  manAActual : BitVec (f.mBits + 1)
  manBActual : BitVec (f.mBits + 1)
  signX : Bool
  manXActual : BitVec (f.mBits + 1)
  manYActual : BitVec (f.mBits + 1)
  expXBiased : BitVec f.eBits
  expYBiased : BitVec f.eBits
  expDiff : BitVec f.eBits
  subtract : Bool

/-- Map a zero/subnormal exponent field to the biased `eMin` field `1`. -/
def FAddV10.expFieldMapped (f : Format) (e : BitVec f.eBits) : BitVec f.eBits :=
  if FAddV7.isSubnormalOrZeroField f e then BitVec.ofNat f.eBits 1 else e

/-- Step 1 of FAddV10. -/
def FAddV10.step1 (f : Format) (a b : BitVec f.width) : FAddV10.Step1 f :=
  let signA := (f.signField a).getLsbD 0
  let signB := (f.signField b).getLsbD 0
  let expA := f.expField a
  let expB := f.expField b
  let manA := f.manField a
  let manB := f.manField b
  let isZeroA := f.isZero a
  let isZeroB := f.isZero b
  let isInfA := f.isInf a
  let isInfB := f.isInf b
  let isNaNA := f.isNaN a
  let isNaNB := f.isNaN b
  let isSNaNA := f.isSNaN a
  let isSNaNB := f.isSNaN b
  let isSubnormalOrZeroA := FAddV7.isSubnormalOrZeroField f expA
  let isSubnormalOrZeroB := FAddV7.isSubnormalOrZeroField f expB
  let manAActual := FAddV7.manActualOf f expA manA
  let manBActual := FAddV7.manActualOf f expB manB
  let expAField := FAddV10.expFieldMapped f expA
  let expBField := FAddV10.expFieldMapped f expB
  let bLarger := decide (expAField < expBField)
  let signX := if bLarger then signB else signA
  let manXActual := if bLarger then manBActual else manAActual
  let manYActual := if bLarger then manAActual else manBActual
  let expXBiased := if bLarger then expBField else expAField
  let expYBiased := if bLarger then expAField else expBField
  let expDiff :=
    if bLarger then expBField - expAField else expAField - expBField
  let subtract := signA != signB
  { signA := signA, signB := signB, expA := expA, expB := expB,
    manA := manA, manB := manB,
    isZeroA := isZeroA, isZeroB := isZeroB,
    isInfA := isInfA, isInfB := isInfB,
    isNaNA := isNaNA, isNaNB := isNaNB,
    isSNaNA := isSNaNA, isSNaNB := isSNaNB,
    isSubnormalOrZeroA := isSubnormalOrZeroA,
    isSubnormalOrZeroB := isSubnormalOrZeroB,
    manAActual := manAActual, manBActual := manBActual,
    signX := signX, manXActual := manXActual, manYActual := manYActual,
    expXBiased := expXBiased, expYBiased := expYBiased,
    expDiff := expDiff, subtract := subtract }

/-- Projection of a V10 step-1 state to a V9 step-1 state.  The mantissa
datapath is shared with V9; the exponent fields are reinterpreted unbiased. -/
def FAddV10.toV9Step1 (f : Format) (s : FAddV10.Step1 f) : FAddV9.Step1 f :=
  { signA := s.signA, signB := s.signB, expA := s.expA, expB := s.expB,
    manA := s.manA, manB := s.manB,
    isZeroA := s.isZeroA,
    isSubnormalA := FAddV3.isSubnormalField f s.expA s.manA,
    isInfA := s.isInfA, isNaNA := s.isNaNA, isSNaNA := s.isSNaNA,
    isZeroB := s.isZeroB,
    isSubnormalB := FAddV3.isSubnormalField f s.expB s.manB,
    isSubnormalOrZeroA := s.isSubnormalOrZeroA,
    isSubnormalOrZeroB := s.isSubnormalOrZeroB,
    isInfB := s.isInfB, isNaNB := s.isNaNB, isSNaNB := s.isSNaNB,
    expAActual := FAddV7.expActualOf f s.expA,
    expBActual := FAddV7.expActualOf f s.expB,
    manAActual := s.manAActual, manBActual := s.manBActual,
    signX := s.signX,
    expXActual := s.expXBiased - BitVec.ofNat f.eBits f.bias,
    expYActual := s.expYBiased - BitVec.ofNat f.eBits f.bias,
    manXActual := s.manXActual, manYActual := s.manYActual,
    expDiff := s.expDiff, subtract := s.subtract }

/-! ### Far path mantissa datapath (shared with V9) -/

def FAddV10.manYPad (f : Format) (s : FAddV10.Step1 f) : BitVec (f.mBits + 4) :=
  FAddV9.manYPad f (FAddV10.toV9Step1 f s)

def FAddV10.manYAfterShift (f : Format) (s : FAddV10.Step1 f) :
    BitVec (f.mBits + 4) :=
  FAddV9.manYAfterShift f (FAddV10.toV9Step1 f s)

def FAddV10.stickyBitOrig (f : Format) (s : FAddV10.Step1 f) : Bool :=
  FAddV9.stickyBitOrig f (FAddV10.toV9Step1 f s)

def FAddV10.manYCat (f : Format) (s : FAddV10.Step1 f) :
    BitVec (f.mBits + 5) :=
  FAddV9.manYCat f (FAddV10.toV9Step1 f s)

def FAddV10.manYFinal (f : Format) (s : FAddV10.Step1 f) :
    BitVec (f.mBits + 5) :=
  FAddV9.manYFinal f (FAddV10.toV9Step1 f s)

def FAddV10.manXAdder (f : Format) (s : FAddV10.Step1 f) :
    BitVec (f.mBits + 5) :=
  FAddV9.manXAdder f (FAddV10.toV9Step1 f s)

def FAddV10.adderResult (f : Format) (s : FAddV10.Step1 f) :
    BitVec (f.mBits + 5) :=
  FAddV9.adderResult f (FAddV10.toV9Step1 f s)

def FAddV10.case1 (f : Format) (s : FAddV10.Step1 f) : Bool :=
  FAddV9.case1 f (FAddV10.toV9Step1 f s)

def FAddV10.case2 (f : Format) (s : FAddV10.Step1 f) : Bool :=
  FAddV9.case2 f (FAddV10.toV9Step1 f s)

def FAddV10.case3 (f : Format) (s : FAddV10.Step1 f) : Bool :=
  FAddV9.case3 f (FAddV10.toV9Step1 f s)

def FAddV10.case1Man (f : Format) (s : FAddV10.Step1 f) :
    BitVec (f.mBits + 4) :=
  FAddV9.case1Man f (FAddV10.toV9Step1 f s)

def FAddV10.case2Man (f : Format) (s : FAddV10.Step1 f) :
    BitVec (f.mBits + 4) :=
  FAddV9.case2Man f (FAddV10.toV9Step1 f s)

def FAddV10.case3Man (f : Format) (s : FAddV10.Step1 f) :
    BitVec (f.mBits + 4) :=
  FAddV9.case3Man f (FAddV10.toV9Step1 f s)

/-- Biased X exponent at the widened exponent width. -/
def FAddV10.expXWide (f : Format) (s : FAddV10.Step1 f) : BitVec (f.eBits + 2) :=
  BitVec.zeroExtend (f.eBits + 2) s.expXBiased

/-- Biased infinity exponent at the widened exponent width. -/
def FAddV10.infExpWide (f : Format) : BitVec (f.eBits + 2) :=
  BitVec.ofNat (f.eBits + 2) (2 ^ f.eBits - 1)

/-- Biased largest finite exponent at the widened exponent width. -/
def FAddV10.maxFiniteExpWide (f : Format) : BitVec (f.eBits + 2) :=
  BitVec.ofNat (f.eBits + 2) (2 ^ f.eBits - 2)

/-- Round one candidate, returning fraction, exponent, round, sticky, overflow. -/
def FAddV10.roundCase (f : Format) (s : FAddV10.Step1 f) (rm : RoundingMode)
    (man : BitVec (f.mBits + 4)) (baseExp : BitVec (f.eBits + 2)) :
    BitVec f.mBits × BitVec (f.eBits + 2) × Bool × Bool × Bool :=
  let v9s := FAddV10.toV9Step1 f s
  let (rman, rexp, rbit, sbit) := FAddV9.roundCase f v9s rm man baseExp
  let carry := decide (rexp ≠ baseExp)
  let overflow :=
    decide (baseExp = FAddV10.infExpWide f) ||
      (carry && decide (baseExp = FAddV10.maxFiniteExpWide f))
  (rman, rexp, rbit, sbit, overflow)

/-- State produced by the V10 far path. -/
structure FAddV10.Far (f : Format) where
  resSign : Bool
  resManFinal : BitVec f.mBits
  expAdj : BitVec (f.eBits + 2)
  roundBitAfterShift : Bool
  stickyBitAfterShift : Bool
  overflow : Bool

/-- Far path of FAddV10. -/
def FAddV10.step2Far (f : Format) (s : FAddV10.Step1 f)
    (rm : RoundingMode) : FAddV10.Far f :=
  let v9s := FAddV10.toV9Step1 f s
  let a := FAddV9.adderResult f v9s
  let case1 := FAddV10.case1 f s
  let case2 := FAddV10.case2 f s
  let expXWide := FAddV10.expXWide f s
  let one := BitVec.ofNat (f.eBits + 2) 1
  let (c1Man, c1Exp, c1Round, c1Sticky, c1Overflow) :=
    FAddV10.roundCase f s rm (FAddV10.case1Man f s) (expXWide + one)
  let (c2Man, c2Exp, c2Round, c2Sticky, c2Overflow) :=
    FAddV10.roundCase f s rm (FAddV10.case2Man f s) expXWide
  let (c3Man, c3Exp, c3Round, c3Sticky, c3Overflow) :=
    FAddV10.roundCase f s rm (FAddV10.case3Man f s) (expXWide - one)
  let resManSel := if case1 then c1Man else if case2 then c2Man else c3Man
  let expSel := if case1 then c1Exp else if case2 then c2Exp else c3Exp
  let roundSel := if case1 then c1Round else if case2 then c2Round else c3Round
  let stickySel := if case1 then c1Sticky else if case2 then c2Sticky else c3Sticky
  let overflowSel :=
    if case1 then c1Overflow else if case2 then c2Overflow else c3Overflow
  let bothSubnormal := FAddV8.farBothSubnormal f v9s
  let resManFinal :=
    if bothSubnormal then BitVec.extractLsb' 3 f.mBits a else resManSel
  let expFinal :=
    if bothSubnormal then
      (if a.getLsbD (f.mBits + 3) then BitVec.ofNat (f.eBits + 2) 1
       else BitVec.ofNat (f.eBits + 2) 0)
    else expSel
  let roundFinal := if bothSubnormal then false else roundSel
  let stickyFinal := if bothSubnormal then false else stickySel
  let overflowFinal := if bothSubnormal then false else overflowSel
  { resSign := v9s.signX,
    resManFinal := resManFinal,
    expAdj := expFinal,
    roundBitAfterShift := roundFinal,
    stickyBitAfterShift := stickyFinal,
    overflow := overflowFinal }

/-! ### Close path -/

/-- The unbiased V9 close state underlying V10's close path. -/
def FAddV10.closeV9 (f : Format) (s : FAddV10.Step1 f)
    (rm : RoundingMode) : FAddV9.Close f :=
  FAddV9.step2Close f (FAddV10.toV9Step1 f s) rm

/-- State produced by the V10 close path. -/
structure FAddV10.Close (f : Format) where
  resSign : Bool
  resMan : BitVec f.mBits
  resExp : BitVec (f.eBits + 2)
  roundBitAfterShift : Bool
  stickyBitAfterShift : Bool

/-- Biased close-path exponent, mirroring V10's exponent selection. -/
def FAddV10.closeResExp (f : Format) (s : FAddV10.Step1 f)
    (_rm : RoundingMode) : BitVec (f.eBits + 2) :=
  let v9s := FAddV10.toV9Step1 f s
  let expY := BitVec.zeroExtend (f.eBits + 2) s.expYBiased
  if FAddV7.closeSumIsZero f v9s then BitVec.ofNat (f.eBits + 2) 0
  else if FAddV7.closeTopOne f v9s then
    expY + BitVec.ofNat (f.eBits + 2) 1
  else if FAddV7.closeOutputSubnormal f v9s then BitVec.ofNat (f.eBits + 2) 0
  else
    expY - BitVec.ofNat (f.eBits + 2) (FAddV7.closeLeadingZeros f v9s)

/-- Close path of FAddV10. -/
def FAddV10.step2Close (f : Format) (s : FAddV10.Step1 f)
    (rm : RoundingMode) : FAddV10.Close f :=
  let c9 := FAddV10.closeV9 f s rm
  { resSign := c9.resSign,
    resMan := c9.resMan,
    resExp := FAddV10.closeResExp f s rm,
    roundBitAfterShift := c9.roundBitAfterShift,
    stickyBitAfterShift := c9.stickyBitAfterShift }

/-! ### Step 3 and step 4 -/

/-- Step-3 state of FAddV10. -/
structure FAddV10.Step3 (f : Format) where
  useFar : Bool
  resSign : Bool
  resManFinal : BitVec f.mBits
  expAdj : BitVec (f.eBits + 2)
  roundBitAfterShift : Bool
  stickyBitAfterShift : Bool
  overflow : Bool

/-- Step 3 of FAddV10: select far or close, and select the overflow flag. -/
def FAddV10.step3 (f : Format) (s : FAddV10.Step1 f)
    (far : FAddV10.Far f) (close : FAddV10.Close f) : FAddV10.Step3 f :=
  let useFar := decide (2 ≤ s.expDiff.toNat) || !s.subtract
  { useFar := useFar,
    resSign := if useFar then far.resSign else close.resSign,
    resManFinal := if useFar then far.resManFinal else close.resMan,
    expAdj := if useFar then far.expAdj else close.resExp,
    roundBitAfterShift :=
      if useFar then far.roundBitAfterShift else close.roundBitAfterShift,
    stickyBitAfterShift :=
      if useFar then far.stickyBitAfterShift else close.stickyBitAfterShift,
    overflow := if useFar then far.overflow else false }

/-- Exponent field selected on overflow under V10's biased convention. -/
def FAddV10.overflowExp (f : Format) (st : FAddV10.Step3 f)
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
def FAddV10.overflowMan (f : Format) (st : FAddV10.Step3 f)
    (rm : RoundingMode) : BitVec f.mBits :=
  let manInf := BitVec.ofNat f.mBits 0
  let manMaxFinite := BitVec.ofNat f.mBits (2 ^ f.mBits - 1)
  if rm = RoundingMode.RDN then
    if st.resSign then manInf else manMaxFinite
  else if rm = RoundingMode.RUP then
    if st.resSign then manMaxFinite else manInf
  else if rm = RoundingMode.RTZ then manMaxFinite
  else manInf

/-- Finite-path result of FAddV10. -/
def FAddV10.finiteExp (f : Format) (st : FAddV10.Step3 f)
    (rm : RoundingMode) : BitVec f.eBits :=
  if st.overflow then FAddV10.overflowExp f st rm
  else BitVec.setWidth f.eBits st.expAdj

def FAddV10.finiteMan (f : Format) (st : FAddV10.Step3 f)
    (rm : RoundingMode) : BitVec f.mBits :=
  if st.overflow then FAddV10.overflowMan f st rm else st.resManFinal

def FAddV10.finiteFlags (f : Format) (st : FAddV10.Step3 f) : Flags :=
  { invalid := false, divideByZero := false, overflow := st.overflow,
    underflow := false,
    inexact := st.roundBitAfterShift || st.stickyBitAfterShift || st.overflow }

def FAddV10.finiteRes (f : Format) (st : FAddV10.Step3 f)
    (rm : RoundingMode) : BitVec f.width :=
  f.pack (BitVec.ofBool st.resSign) (FAddV10.finiteExp f st rm)
    (FAddV10.finiteMan f st rm)

/-- Step 4 of FAddV10: overflow selection, special values, and flags. -/
def FAddV10.step4 (f : Format) (s : FAddV10.Step1 f) (st : FAddV10.Step3 f)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  let expInf := BitVec.ofNat f.eBits (2 ^ f.eBits - 1)
  let manInf := BitVec.ofNat f.mBits 0
  let manQNaN := BitVec.ofNat f.mBits (2 ^ (f.mBits - 1))
  let expZero := BitVec.ofNat f.eBits 0
  let manZero := BitVec.ofNat f.mBits 0
  if s.isNaNA || s.isNaNB then
    (f.pack (BitVec.ofBool false) expInf manQNaN,
      { invalid := s.isSNaNA || s.isSNaNB, divideByZero := false,
        overflow := false, underflow := false, inexact := false })
  else if s.isInfA && s.isInfB then
    if s.signA = s.signB then
      (f.pack (BitVec.ofBool s.signA) expInf manInf, Flags.zero)
    else
      (f.pack (BitVec.ofBool false) expInf manQNaN,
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
    (FAddV10.finiteRes f st rm, FAddV10.finiteFlags f st)

/-- Bit-accurate model of FAddV10. -/
def FAddV10 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (_tm : TininessMode) : BitVec f.width × Flags :=
  let s := FAddV10.step1 f a b
  let far := FAddV10.step2Far f s rm
  let close := FAddV10.step2Close f s rm
  let st := FAddV10.step3 f s far close
  FAddV10.step4 f s st rm

end Fpu
