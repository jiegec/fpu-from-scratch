import Fpu.FAdd.Impl.FAddV10

/-!
# FAddV11 algorithm model

FAddV11 uses the same biased-exponent step-1 state, step-3 selection, and step-4
packing as FAddV10.  The far path computes the same three normalization cases,
but rounds each by injecting a mode-dependent constant into the low
guard/round/sticky bits and truncating.  The close path uses the same
injection at its single guard position.  The model records the close exponent
arithmetic at the Chisel width
`max (eBits+2) (log2Ceil (mBits+2)+2)`.
-/

namespace Fpu

abbrev FAddV11.Step1 (f : Format) := FAddV10.Step1 f

/-- Step 1 of FAddV11: identical to V10. -/
def FAddV11.step1 (f : Format) (a b : BitVec f.width) : FAddV11.Step1 f :=
  FAddV10.step1 f a b

abbrev FAddV11.Far (f : Format) := FAddV10.Far f
abbrev FAddV11.Close (f : Format) := FAddV10.Close f
abbrev FAddV11.Step3 (f : Format) := FAddV10.Step3 f

/-- Drop the low bit of a bit vector. -/
def FAddV11.clearLsb {w : Nat} (x : BitVec w) : BitVec w :=
  BitVec.ofNat w (x.toNat - x.toNat % 2)

/-- Far-path rounding injection: a three-bit constant placed in guard/round/sticky. -/
def FAddV11.injection (rm : RoundingMode) (sign : Bool) : BitVec 3 :=
  match rm with
  | .RNE => BitVec.ofNat 3 4
  | .RNA => BitVec.ofNat 3 4
  | .RUP => if sign then BitVec.ofNat 3 0 else BitVec.ofNat 3 7
  | .RDN => if sign then BitVec.ofNat 3 7 else BitVec.ofNat 3 0
  | .RTZ => BitVec.ofNat 3 0

/-- Round one far-path candidate by injection, returning the same five fields as
`FAddV10.roundCase`. -/
def FAddV11.roundCaseInjection (f : Format) (s : FAddV10.Step1 f)
    (rm : RoundingMode) (man : BitVec (f.mBits + 4))
    (baseExp : BitVec (f.eBits + 2)) :
    BitVec f.mBits × BitVec (f.eBits + 2) × Bool × Bool × Bool :=
  let injection := FAddV11.injection rm s.signX
  let roundedWide :=
    BitVec.zeroExtend (f.mBits + 5) man +
      BitVec.zeroExtend (f.mBits + 5) injection
  let roundedBase := roundedWide.extractLsb' 3 f.mBits
  let roundBit := man.getLsbD 2
  let stickyBit := man.getLsbD 1 || man.getLsbD 0
  let low3Zero := (roundedWide.extractLsb' 0 3).toNat = 0
  let roundedMan :=
    if rm = RoundingMode.RNE ∧ low3Zero then FAddV11.clearLsb roundedBase
    else roundedBase
  let carry := roundedWide.getLsbD (f.mBits + 4)
  let roundedExp :=
    baseExp + BitVec.ofNat (f.eBits + 2) (if carry then 1 else 0)
  let overflow :=
    decide (baseExp = FAddV10.infExpWide f) ||
      (carry && decide (baseExp = FAddV10.maxFiniteExpWide f))
  (roundedMan, roundedExp, roundBit, stickyBit, overflow)

/-- Far path of FAddV11. -/
def FAddV11.step2Far (f : Format) (s : FAddV11.Step1 f)
    (rm : RoundingMode) : FAddV11.Far f :=
  let v9s := FAddV10.toV9Step1 f s
  let a := FAddV9.adderResult f v9s
  let case1 := FAddV10.case1 f s
  let case2 := FAddV10.case2 f s
  let expXWide := FAddV10.expXWide f s
  let one := BitVec.ofNat (f.eBits + 2) 1
  let (c1Man, c1Exp, c1Round, c1Sticky, c1Overflow) :=
    FAddV11.roundCaseInjection f s rm (FAddV10.case1Man f s) (expXWide + one)
  let (c2Man, c2Exp, c2Round, c2Sticky, c2Overflow) :=
    FAddV11.roundCaseInjection f s rm (FAddV10.case2Man f s) expXWide
  let (c3Man, c3Exp, c3Round, c3Sticky, c3Overflow) :=
    FAddV11.roundCaseInjection f s rm (FAddV10.case3Man f s) (expXWide - one)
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

/-- Extra exponent width used by the close-path biased normalization. -/
def FAddV11.closeExpWidth (f : Format) : Nat :=
  Nat.max (f.eBits + 2) (log2Ceil (f.mBits + 2) + 2)

/-- Biased Y exponent at the close normalization width. -/
def FAddV11.closeExpYWide (f : Format) (s : FAddV11.Step1 f) :
    BitVec (FAddV11.closeExpWidth f) :=
  BitVec.zeroExtend (FAddV11.closeExpWidth f) s.expYBiased

/-- Biased close-path normalized exponent. -/
def FAddV11.closeExpNormBiased (f : Format) (s : FAddV11.Step1 f) :
    BitVec (FAddV11.closeExpWidth f) :=
  FAddV11.closeExpYWide f s -
    BitVec.ofNat (FAddV11.closeExpWidth f)
      (FAddV7.closeLeadingZeros f (FAddV10.toV9Step1 f s))

/-- Biased check for a subnormal close-path result. -/
def FAddV11.closeOutputSubnormal (f : Format) (s : FAddV11.Step1 f) : Bool :=
  decide ((FAddV11.closeExpNormBiased f s).toInt < 1)

/-- Biased close-path result exponent. -/
def FAddV11.closeResExp (f : Format) (s : FAddV11.Step1 f) : BitVec (f.eBits + 2) :=
  let v9s := FAddV10.toV9Step1 f s
  if FAddV7.closeSumIsZero f v9s then BitVec.ofNat (f.eBits + 2) 0
  else if FAddV7.closeTopOne f v9s then
    BitVec.zeroExtend (f.eBits + 2) s.expYBiased + BitVec.ofNat (f.eBits + 2) 1
  else if FAddV11.closeOutputSubnormal f s then BitVec.ofNat (f.eBits + 2) 0
  else BitVec.setWidth (f.eBits + 2) (FAddV11.closeExpNormBiased f s)

/-- Close-path rounding injection at the single guard position. -/
def FAddV11.closeInjection (f : Format) (s : FAddV11.Step1 f)
    (rm : RoundingMode) : Bool :=
  let v9s := FAddV10.toV9Step1 f s
  match rm with
  | .RNE => true
  | .RNA => true
  | .RUP => !(FAddV7.closeResSign f v9s rm)
  | .RDN => FAddV7.closeResSign f v9s rm
  | .RTZ => false

/-- Close-path mantissa using injection in the top-one case and exact shifts in
the normal and subnormal cases. -/
def FAddV11.closeResMan (f : Format) (s : FAddV11.Step1 f)
    (rm : RoundingMode) : BitVec f.mBits :=
  let v9s := FAddV10.toV9Step1 f s
  let sumAbsolute := FAddV7.closeSumAbsolute f v9s
  if FAddV7.closeSumIsZero f v9s then BitVec.ofNat f.mBits 0
  else if FAddV7.closeTopOne f v9s then
    let injection := FAddV11.closeInjection f s rm
    let injected :=
      BitVec.zeroExtend (f.mBits + 3) sumAbsolute +
        BitVec.zeroExtend (f.mBits + 3) (BitVec.ofBool injection)
    let man := injected.extractLsb' 1 f.mBits
    if rm = RoundingMode.RNE ∧ injected.getLsbD 0 = false then
      FAddV11.clearLsb man
    else man
  else if FAddV11.closeOutputSubnormal f s then
    let leftShift := s.expYBiased.toNat - 1
    (sumAbsolute <<< leftShift).extractLsb' 0 f.mBits
  else
    (sumAbsolute <<< (FAddV7.closeLeadingZeros f v9s)).extractLsb' 0 f.mBits

/-- Close path of FAddV11. -/
def FAddV11.step2Close (f : Format) (s : FAddV11.Step1 f)
    (rm : RoundingMode) : FAddV11.Close f :=
  let v9s := FAddV10.toV9Step1 f s
  { resSign := FAddV7.closeResSign f v9s rm,
    resMan := FAddV11.closeResMan f s rm,
    resExp := FAddV11.closeResExp f s,
    roundBitAfterShift := FAddV7.closeRoundBitAfterShift f v9s,
    stickyBitAfterShift := false }

/-! ### Step 3, step 4, and the full model -/

/-- Step 3 of FAddV11: identical to V10. -/
def FAddV11.step3 (f : Format) (s : FAddV11.Step1 f)
    (far : FAddV11.Far f) (close : FAddV11.Close f) : FAddV11.Step3 f :=
  FAddV10.step3 f s far close

/-- Step 4 of FAddV11: identical to V10. -/
def FAddV11.step4 (f : Format) (s : FAddV11.Step1 f) (st : FAddV11.Step3 f)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  FAddV10.step4 f s st rm

/-- Bit-accurate model of FAddV11. -/
def FAddV11 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (_tm : TininessMode) : BitVec f.width × Flags :=
  let s := FAddV11.step1 f a b
  let far := FAddV11.step2Far f s rm
  let close := FAddV11.step2Close f s rm
  let st := FAddV11.step3 f s far close
  FAddV11.step4 f s st rm

end Fpu
