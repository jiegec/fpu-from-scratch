import Fpu.Format
import Fpu.FAdd.Impl.FAddV2

/-!
# FAddV3 algorithm model

FAddV3 handles normal and subnormal operands of either sign and produces
normal, subnormal, or zero results.  It does not handle zero, infinity, or NaN
inputs and does not handle overflow.

The model follows `fpu/src/fpu/FAddV3.scala`, reusing the shared Chisel
`Common.roundingLogic` through `FAddV2.roundingLogic`.
-/

namespace Fpu

/-- Whether the (exponent, mantissa) fields describe a nonzero subnormal. -/
def FAddV3.isSubnormalField (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : Bool :=
  decide (e.toNat = 0) && decide (m.toNat ≠ 0)

/-- The unbiased exponent used by the adder.  Subnormal inputs use `eMin`. -/
def FAddV3.expActualOf (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : BitVec f.eBits :=
  if FAddV3.isSubnormalField f e m then BitVec.ofInt f.eBits f.eMin
  else e - BitVec.ofNat f.eBits f.bias

/-- The significand with the implicit leading one restored for normal inputs. -/
def FAddV3.manActualOf (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : BitVec (f.mBits + 1) :=
  if FAddV3.isSubnormalField f e m then BitVec.zeroExtend (f.mBits + 1) m
  else BitVec.zeroExtend (f.mBits + 1) m
    + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

/-- The sorted operands produced by step 1 of FAddV3. -/
structure FAddV3.Sorted (f : Format) where
  signX : Bool
  subtract : Bool
  expX : BitVec f.eBits
  expY : BitVec f.eBits
  manX : BitVec (f.mBits + 1)
  manY : BitVec (f.mBits + 1)
  d : Nat
  deriving Repr

/-- The unrounded result state between the far/close paths and step 3. -/
structure FAddV3.Unrounded (f : Format) where
  sign : Bool
  exp : BitVec f.eBits
  man : BitVec f.mBits
  roundBit : Bool
  stickyBit : Bool
  deriving Repr

/-- Guard bit of the far path: the first discarded bit of `y`. -/
def FAddV3.farGuardBit (f : Format) (y : BitVec (f.mBits + 2))
    (d : Nat) : Bool :=
  if d = 0 then false
  else if d ≤ f.mBits + 2 then y.getLsbD (d - 1)
  else y.getLsbD (f.mBits + 1)

/-- Round bit of the far path: the second discarded bit of `y`. -/
def FAddV3.farRoundBit (f : Format) (y : BitVec (f.mBits + 2))
    (d : Nat) : Bool :=
  if d < 2 then false
  else if d ≤ f.mBits + 3 then y.getLsbD (d - 2)
  else y.getLsbD (f.mBits + 1)

/-- Sticky bit of the far path: OR of all bits of `y` below the round bit. -/
def FAddV3.farStickyBit (f : Format) (y : BitVec (f.mBits + 2))
    (d : Nat) : Bool :=
  let k := Nat.min (f.mBits + 2) (d - 2)
  decide (y.toNat % 2 ^ k ≠ 0)

/-- The signed alignment operand in the far path. -/
def FAddV3.manYSigned (f : Format) (manY : BitVec (f.mBits + 1))
    (subtract : Bool) : BitVec (f.mBits + 2) :=
  if subtract then -BitVec.zeroExtend (f.mBits + 2) manY
  else BitVec.zeroExtend (f.mBits + 2) manY

/-- Arithmetic right shift of the signed far-path operands. -/
def FAddV3.manYAfterShift (f : Format) (manY : BitVec (f.mBits + 1))
    (subtract : Bool) (d : Nat) : BitVec (f.mBits + 2) :=
  BitVec.sshiftRight (FAddV3.manYSigned f manY subtract) d

/-- The aligned far-path sum. -/
def FAddV3.farSum (f : Format) (manX manY : BitVec (f.mBits + 1))
    (subtract : Bool) (d : Nat) : BitVec (f.mBits + 2) :=
  BitVec.zeroExtend (f.mBits + 2) manX +
    FAddV3.manYAfterShift f manY subtract d

/-- Far path: `expDiff ≥ 2`. -/
def FAddV3.far (f : Format) (signX subtract : Bool)
    (expX : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat) : FAddV3.Unrounded f :=
  let ySigned := FAddV3.manYSigned f manY subtract
  let guardBit := FAddV3.farGuardBit f ySigned d
  let roundBit := FAddV3.farRoundBit f ySigned d
  let stickyBit := FAddV3.farStickyBit f ySigned d
  let sum := FAddV3.farSum f manX manY subtract d
  let result :=
    if sum.getLsbD (f.mBits + 1) then
      (sum.extractLsb' 1 f.mBits, expX + BitVec.ofNat f.eBits 1,
        sum.getLsbD 0, stickyBit || roundBit || guardBit)
    else if sum.getLsbD f.mBits then
      (sum.extractLsb' 0 f.mBits, expX,
        guardBit, stickyBit || roundBit)
    else
      (BitVec.ofNat f.mBits
          ((sum.toNat % 2 ^ (f.mBits - 1)) * 2 + (if guardBit then 1 else 0)),
        expX - BitVec.ofNat f.eBits 1, roundBit, stickyBit)
  let (resMan, resExp, roundNew, stickyNew) := result
  { sign := signX, exp := resExp, man := resMan,
    roundBit := roundNew, stickyBit := stickyNew }

/-- Number of leading zeros of the close-path magnitude in the range
`[0, mBits]`.  Exact zero is handled by a separate branch. -/
def FAddV3.closeLeadingZeros (f : Format) (x : BitVec (f.mBits + 3)) : Nat :=
  f.mBits - Nat.log2 (x.toNat % 2 ^ (f.mBits + 1))

/-- The close path's shifted significand: one extra low zero for `d = 1`. -/
def FAddV3.closeManXInner (f : Format) (manX : BitVec (f.mBits + 1))
    (d : Nat) : BitVec (f.mBits + 2) :=
  if d = 0 then BitVec.zeroExtend (f.mBits + 2) manX
  else BitVec.ofNat (f.mBits + 2) (manX.toNat <<< 1)

def FAddV3.closeManXSigned (f : Format) (manX : BitVec (f.mBits + 1))
    (d : Nat) : BitVec (f.mBits + 3) :=
  BitVec.zeroExtend (f.mBits + 3) (FAddV3.closeManXInner f manX d)

def FAddV3.closeManYSigned (f : Format) (manY : BitVec (f.mBits + 1))
    (subtract : Bool) : BitVec (f.mBits + 3) :=
  if subtract then -BitVec.zeroExtend (f.mBits + 3) manY
  else BitVec.zeroExtend (f.mBits + 3) manY

/-- The exact signed sum in the close path, at width `mBits+4`. -/
def FAddV3.closeSum (f : Format) (manX manY : BitVec (f.mBits + 1))
    (subtract : Bool) (d : Nat) : BitVec (f.mBits + 4) :=
  BitVec.signExtend (f.mBits + 4) (FAddV3.closeManXSigned f manX d) +
    BitVec.signExtend (f.mBits + 4) (FAddV3.closeManYSigned f manY subtract)

def FAddV3.closeSumNegative (f : Format) (manX manY : BitVec (f.mBits + 1))
    (subtract : Bool) (d : Nat) : Bool :=
  (FAddV3.closeSum f manX manY subtract d).getLsbD (f.mBits + 3)

def FAddV3.closeSumAbsolute (f : Format) (manX manY : BitVec (f.mBits + 1))
    (subtract : Bool) (d : Nat) : BitVec (f.mBits + 3) :=
  let sum := FAddV3.closeSum f manX manY subtract d
  let neg := FAddV3.closeSumNegative f manX manY subtract d
  (if neg then -sum else sum).extractLsb' 0 (f.mBits + 3)

/-- Normalized exponent in the close path before truncating to the output
exponent width. -/
def FAddV3.closeExpNorm (f : Format) (expY : BitVec f.eBits)
    (leadingZeros : Nat) :
    BitVec (Nat.max f.eBits (log2Ceil (f.mBits + 2) + 1) + 1) :=
  let L := log2Ceil (f.mBits + 2)
  let lzVec := BitVec.ofNat (L + 1) leadingZeros
  let w := Nat.max f.eBits (L + 1) + 1
  BitVec.signExtend w expY - BitVec.signExtend w lzVec

def FAddV3.closeLeftShift (f : Format) (expY : BitVec f.eBits) : Nat :=
  (expY - BitVec.ofInt f.eBits f.eMin).toNat

def FAddV3.closeOutputSubnormal (f : Format) (expY : BitVec f.eBits)
    (leadingZeros : Nat) : Bool :=
  decide ((FAddV3.closeExpNorm f expY leadingZeros).toInt < f.eMin)

def FAddV3.closeSubnormalMan (f : Format) (A leftShift : Nat) : BitVec f.mBits :=
  BitVec.ofNat f.mBits ((A <<< leftShift) % 2 ^ f.mBits)

def FAddV3.closeNormalMan (f : Format) (A leadingZeros : Nat) : BitVec f.mBits :=
  BitVec.ofNat f.mBits ((A <<< leadingZeros) % 2 ^ f.mBits)

/-- Close path: `expDiff ≤ 1`.  The exact signed sum is computed at width
`mBits+4`, then normalized to a normal, subnormal, or zero result. -/
def FAddV3.close (f : Format) (rm : RoundingMode) (signX subtract : Bool)
    (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat) : FAddV3.Unrounded f :=
  let sumNegative := FAddV3.closeSumNegative f manX manY subtract d
  let sumAbsolute := FAddV3.closeSumAbsolute f manX manY subtract d
  let sumIsZero : Bool := sumAbsolute.toNat == 0
  let resSign :=
    if sumIsZero then (subtract && decide (rm = RoundingMode.RDN))
    else (signX != sumNegative)
  let leadingZeros := FAddV3.closeLeadingZeros f sumAbsolute
  let expNorm := FAddV3.closeExpNorm f expY leadingZeros
  let outputSubnormal := FAddV3.closeOutputSubnormal f expY leadingZeros
  let leftShift := FAddV3.closeLeftShift f expY
  let resExpSubnormal := BitVec.ofInt f.eBits (-(f.bias : Int))
  let resManSubnormal := FAddV3.closeSubnormalMan f sumAbsolute.toNat leftShift
  let resManNormal := FAddV3.closeNormalMan f sumAbsolute.toNat leadingZeros
  if sumIsZero then
    { sign := resSign, exp := resExpSubnormal,
      man := BitVec.ofNat f.mBits 0,
      roundBit := false, stickyBit := false }
  else if sumAbsolute.getLsbD (f.mBits + 2) then
    { sign := resSign, exp := expY + BitVec.ofNat f.eBits 2,
      man := sumAbsolute.extractLsb' 2 f.mBits,
      roundBit := sumAbsolute.getLsbD 1, stickyBit := sumAbsolute.getLsbD 0 }
  else if sumAbsolute.getLsbD (f.mBits + 1) then
    { sign := resSign, exp := expY + BitVec.ofNat f.eBits 1,
      man := sumAbsolute.extractLsb' 1 f.mBits,
      roundBit := sumAbsolute.getLsbD 0, stickyBit := false }
  else if outputSubnormal then
    { sign := resSign, exp := resExpSubnormal, man := resManSubnormal,
      roundBit := false, stickyBit := false }
  else
    { sign := resSign, exp := BitVec.setWidth f.eBits expNorm,
      man := resManNormal, roundBit := false, stickyBit := false }

/-- Step 1: unpack, classify, restore implicit bits, sort, and compute the
exponent difference. -/
def FAddV3.sortOperands (f : Format) (a b : BitVec f.width) :
    FAddV3.Sorted f :=
  let signA := (f.signField a).getLsbD 0
  let signB := (f.signField b).getLsbD 0
  let expA := f.expField a
  let expB := f.expField b
  let manA := f.manField a
  let manB := f.manField b
  let expAActual := FAddV3.expActualOf f expA manA
  let expBActual := FAddV3.expActualOf f expB manB
  let manAActual := FAddV3.manActualOf f expA manA
  let manBActual := FAddV3.manActualOf f expB manB
  let bLarger := expA < expB
  let signX := if bLarger then signB else signA
  let expX := if bLarger then expBActual else expAActual
  let expY := if bLarger then expAActual else expBActual
  let manX := if bLarger then manBActual else manAActual
  let manY := if bLarger then manAActual else manBActual
  let subtract := signA != signB
  let expDiff := expX - expY
  { signX := signX
    subtract := subtract
    expX := expX
    expY := expY
    manX := manX
    manY := manY
    d := expDiff.toNat }

/-- Step 1 and the far/close path selection. -/
def FAddV3.unrounded (f : Format) (rm : RoundingMode)
    (a b : BitVec f.width) : FAddV3.Unrounded f :=
  let s := FAddV3.sortOperands f a b
  if 2 ≤ s.d then FAddV3.far f s.signX s.subtract s.expX s.manX s.manY s.d
  else FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d

/-- Steps 3 and 4: round and pack an unrounded result. -/
def FAddV3.roundPack (f : Format) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) : BitVec f.width :=
  let increment := FAddV2.roundingLogic rm u.sign u.roundBit u.stickyBit
    (u.man.getLsbD 0)
  let resManAfterPlus :=
    BitVec.zeroExtend (f.mBits + 1) u.man
      + BitVec.ofNat (f.mBits + 1) (if increment then 1 else 0)
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  let expAdj :=
    if carryAfterPlus then u.exp + BitVec.ofNat f.eBits 1 else u.exp
  let resExp := expAdj + BitVec.ofNat f.eBits f.bias
  f.pack (BitVec.ofBool u.sign) resExp resManFinal

/-- Bit-accurate model of FAddV3. -/
def FAddV3 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (_tm : TininessMode) : BitVec f.width × Flags :=
  (FAddV3.roundPack f rm (FAddV3.unrounded f rm a b), Flags.zero)

end Fpu
