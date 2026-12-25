import Fpu.FAdd.Impl.FAddV8

/-!
# FAddV9 algorithm model

FAddV9 keeps the V8 step 1, close path, and step 4 unchanged.  The far path
places X and Y at fixed bit positions, rounds the three normalization cases in
parallel, and selects the final fields with the one-hot case conditions.
-/

namespace Fpu

/-- V9 reuses V8's step-1 state verbatim. -/
abbrev FAddV9.Step1 (f : Format) := FAddV8.Step1 f

/-- V9 step 1 (identical to V8 in the Chisel source). -/
def FAddV9.step1 (f : Format) (a b : BitVec f.width) : FAddV9.Step1 f :=
  FAddV8.step1 f a b

/-- V9 reuses V8's close-path state verbatim. -/
abbrev FAddV9.Close (f : Format) := FAddV8.Close f

/-- V9 close path (identical to V8 in the Chisel source). -/
def FAddV9.step2Close (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) : FAddV9.Close f :=
  FAddV8.step2Close f s rm

/-- V9 reuses V8's step-3 state verbatim. -/
abbrev FAddV9.Step3 (f : Format) := FAddV8.Step3 f

/-- Boolean AND reduction of a bit vector. -/
def FAddV9.andR {w : Nat} (x : BitVec w) : Bool :=
  decide (x.toNat = 2 ^ w - 1)

/-- Whether the exponent difference exceeds the padded Y width. -/
def FAddV9.shiftExceedsWidth (f : Format) (s : FAddV9.Step1 f) : Bool :=
  decide (f.mBits + 4 ≤ s.expDiff.toNat)

/-- Shift amount used to form the sticky mask. -/
def FAddV9.maskShift (f : Format) (s : FAddV9.Step1 f) : Nat :=
  if FAddV9.shiftExceedsWidth f s then 0
  else (f.mBits + 4) - s.expDiff.toNat

/-- Mask selecting the discarded Y bits below the round position. -/
def FAddV9.stickyMask (f : Format) (s : FAddV9.Step1 f) : BitVec (f.mBits + 4) :=
  if FAddV9.shiftExceedsWidth f s then
    BitVec.ofNat (f.mBits + 4) (2 ^ (f.mBits + 4) - 1)
  else
    BitVec.ushiftRight
      (BitVec.ofNat (f.mBits + 4) (2 ^ (f.mBits + 4) - 1))
      (FAddV9.maskShift f s)

/-- Far path: padded Y magnitude. -/
def FAddV9.manYPad (f : Format) (s : FAddV9.Step1 f) : BitVec (f.mBits + 4) :=
  FAddV8.farManYPad f s

/-- Far path: logical right shift of the padded Y magnitude. -/
def FAddV9.manYAfterShift (f : Format) (s : FAddV9.Step1 f) : BitVec (f.mBits + 4) :=
  FAddV8.farManYAfterShift f s

/-- Far path: OR of the discarded Y bits. -/
def FAddV9.stickyBitOrig (f : Format) (s : FAddV9.Step1 f) : Bool :=
  FAddV8.orR (FAddV9.manYPad f s &&& FAddV9.stickyMask f s)

/-- Far path: aligned Y with sticky appended below guard/round. -/
def FAddV9.manYCat (f : Format) (s : FAddV9.Step1 f) : BitVec (f.mBits + 5) :=
  @BitVec.append (f.mBits + 4) 1 (FAddV9.manYAfterShift f s)
    (BitVec.ofBool (FAddV9.stickyBitOrig f s))

/-- Far path: optional two's-complement negation of the aligned Y. -/
def FAddV9.manYFinal (f : Format) (s : FAddV9.Step1 f) : BitVec (f.mBits + 5) :=
  let cat := FAddV9.manYCat f s
  let base := if s.subtract then ~~~cat else cat
  base + BitVec.ofNat (f.mBits + 5) (if s.subtract then 1 else 0)

/-- Far path: X aligned with three low result bits. -/
def FAddV9.manXAdder (f : Format) (s : FAddV9.Step1 f) : BitVec (f.mBits + 5) :=
  @BitVec.append (f.mBits + 2) 3 (FAddV8.farManXPad f s) (BitVec.ofNat 3 0)

/-- Far path: fixed-position sum. -/
def FAddV9.adderResult (f : Format) (s : FAddV9.Step1 f) : BitVec (f.mBits + 5) :=
  FAddV9.manXAdder f s + FAddV9.manYFinal f s

/-- Normalization case 1: carry out of the aligned significand. -/
def FAddV9.case1 (f : Format) (s : FAddV9.Step1 f) : Bool :=
  (FAddV9.adderResult f s).getLsbD (f.mBits + 4)

/-- Normalization case 2: leading one at bit `mBits+3`. -/
def FAddV9.case2 (f : Format) (s : FAddV9.Step1 f) : Bool :=
  decide ((BitVec.extractLsb' (f.mBits + 3) 2 (FAddV9.adderResult f s)).toNat = 1)

/-- Normalization case 3: leading one at or below bit `mBits+2`. -/
def FAddV9.case3 (f : Format) (s : FAddV9.Step1 f) : Bool :=
  decide ((BitVec.extractLsb' (f.mBits + 3) 2 (FAddV9.adderResult f s)).toNat = 0)

/-- Case-1 mantissa candidate laid out as
`[carry, mBits fraction, round, sticky]`. -/
def FAddV9.case1Man (f : Format) (s : FAddV9.Step1 f) : BitVec (f.mBits + 4) :=
  @BitVec.append (f.mBits + 3) 1
    (BitVec.extractLsb' 2 (f.mBits + 3) (FAddV9.adderResult f s))
    (BitVec.ofBool
      ((FAddV9.adderResult f s).getLsbD 1 || (FAddV9.adderResult f s).getLsbD 0))

/-- Case-2 mantissa candidate. -/
def FAddV9.case2Man (f : Format) (s : FAddV9.Step1 f) : BitVec (f.mBits + 4) :=
  @BitVec.append (f.mBits + 3) 1
    (BitVec.extractLsb' 1 (f.mBits + 3) (FAddV9.adderResult f s))
    (BitVec.ofBool ((FAddV9.adderResult f s).getLsbD 0))

/-- Case-3 mantissa candidate. -/
def FAddV9.case3Man (f : Format) (s : FAddV9.Step1 f) : BitVec (f.mBits + 4) :=
  @BitVec.append (f.mBits + 3) 1
    (BitVec.extractLsb' 0 (f.mBits + 3) (FAddV9.adderResult f s))
    (BitVec.ofBool false)

/-- Round a mantissa candidate, returning the m-bit fraction, the rounded
biased-unbiased exponent, the round bit, and the sticky bit. -/
def FAddV9.roundCase (f : Format) (s : FAddV9.Step1 f) (rm : RoundingMode)
    (man : BitVec (f.mBits + 4)) (baseExp : BitVec (f.eBits + 2)) :
    BitVec f.mBits × BitVec (f.eBits + 2) × Bool × Bool :=
  let mantissa : BitVec f.mBits := BitVec.extractLsb' 3 f.mBits man
  let roundBit := man.getLsbD 2
  let stickyBit := man.getLsbD 1 || man.getLsbD 0
  let increment := FAddV2.roundingLogic rm s.signX roundBit stickyBit (mantissa.getLsbD 0)
  let carry := increment && FAddV9.andR mantissa
  let roundedMan := mantissa + BitVec.ofNat f.mBits (if increment then 1 else 0)
  let roundedExp := baseExp + BitVec.ofNat (f.eBits + 2) (if carry then 1 else 0)
  (roundedMan, roundedExp, roundBit, stickyBit)

/-- Sign-extended X actual exponent at width `eBits+2`. -/
def FAddV9.expXWide (f : Format) (s : FAddV9.Step1 f) : BitVec (f.eBits + 2) :=
  BitVec.signExtend (f.eBits + 2) s.expXActual

/-- Base exponent for the alignment-with-guard normalization case.  This is the
widened V8-compatible form of `expXWide - 1`. -/
def FAddV9.expBaseCase3 (f : Format) (s : FAddV9.Step1 f) : BitVec (f.eBits + 2) :=
  BitVec.signExtend (f.eBits + 2)
    (BitVec.signExtend (f.eBits + 1) (s.expXActual - BitVec.ofNat f.eBits 1))

/-- State produced by the far path. -/
structure FAddV9.Far (f : Format) where
  resSign : Bool
  resManFinal : BitVec f.mBits
  expAdj : BitVec (f.eBits + 2)
  roundBitAfterShift : Bool
  stickyBitAfterShift : Bool

/-- Far path of FAddV9. -/
def FAddV9.step2Far (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) : FAddV9.Far f :=
  let a := FAddV9.adderResult f s
  let case1 := FAddV9.case1 f s
  let case2 := FAddV9.case2 f s
  let expXWide := FAddV9.expXWide f s
  let one := BitVec.ofNat (f.eBits + 2) 1
  let (c1Man, c1Exp, c1Round, c1Sticky) :=
    FAddV9.roundCase f s rm (FAddV9.case1Man f s) (expXWide + one)
  let (c2Man, c2Exp, c2Round, c2Sticky) :=
    FAddV9.roundCase f s rm (FAddV9.case2Man f s) expXWide
  let (c3Man, c3Exp, c3Round, c3Sticky) :=
    FAddV9.roundCase f s rm (FAddV9.case3Man f s) (FAddV9.expBaseCase3 f s)
  let resManSel := if case1 then c1Man else if case2 then c2Man else c3Man
  let expSel := if case1 then c1Exp else if case2 then c2Exp else c3Exp
  let roundSel := if case1 then c1Round else if case2 then c2Round else c3Round
  let stickySel := if case1 then c1Sticky else if case2 then c2Sticky else c3Sticky
  let bothSubnormal := FAddV8.farBothSubnormal f s
  let resManFinal :=
    if bothSubnormal then BitVec.extractLsb' 3 f.mBits a else resManSel
  let expFinal :=
    if bothSubnormal then
      (if a.getLsbD (f.mBits + 3) then
        BitVec.signExtend (f.eBits + 2) (BitVec.ofInt (f.eBits + 1) f.eMin)
       else
        BitVec.signExtend (f.eBits + 2)
          (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))))
    else expSel
  let roundFinal := if bothSubnormal then false else roundSel
  let stickyFinal := if bothSubnormal then false else stickySel
  { resSign := s.signX,
    resManFinal := resManFinal,
    expAdj := expFinal,
    roundBitAfterShift := roundFinal,
    stickyBitAfterShift := stickyFinal }

/-- Step 3 of FAddV9: select far or close path. -/
def FAddV9.step3 (f : Format) (s : FAddV9.Step1 f)
    (far : FAddV9.Far f) (close : FAddV9.Close f) : FAddV9.Step3 f :=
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

/-- Step 4 of FAddV9 (identical to V8). -/
def FAddV9.step4 (f : Format) (s : FAddV9.Step1 f) (st : FAddV9.Step3 f)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  FAddV8.step4 f s st rm

/-- Bit-accurate model of FAddV9. -/
def FAddV9 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (_tm : TininessMode) : BitVec f.width × Flags :=
  let s := FAddV9.step1 f a b
  let far := FAddV9.step2Far f s rm
  let close := FAddV9.step2Close f s rm
  let st := FAddV9.step3 f s far close
  FAddV9.step4 f s st rm

end Fpu
