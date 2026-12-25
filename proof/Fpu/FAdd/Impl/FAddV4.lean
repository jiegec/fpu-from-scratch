import Fpu.FAdd.Impl.FAddV3

/-!
# FAddV4 algorithm model

FAddV4 extends FAddV3 with the full input and output domains.  It handles
zeros, infinities, and NaNs; canonicalizes NaNs to a positive quiet NaN; and
detects exponent overflow.  The finite nonzero mantissa, sign, guard, round,
and sticky logic is shared with `FAddV3`; only the intermediate exponent is
widened to `eBits+1` so that overflow remains visible.
-/

namespace Fpu

/-- An unrounded V4 result with a widened unbiased exponent. -/
structure FAddV4.Unrounded (f : Format) where
  sign : Bool
  exp : BitVec (f.eBits + 1)
  man : BitVec f.mBits
  roundBit : Bool
  stickyBit : Bool
  deriving Repr

/-- Positive canonical quiet NaN. -/
def FAddV4.qNaN (f : Format) : BitVec f.width :=
  f.pack (BitVec.ofBool false)
    (BitVec.ofNat f.eBits (2 ^ f.eBits - 1))
    (BitVec.ofNat f.mBits (2 ^ (f.mBits - 1)))

/-- Infinity with the given sign. -/
def FAddV4.inf (f : Format) (sign : Bool) : BitVec f.width :=
  f.pack (BitVec.ofBool sign)
    (BitVec.ofNat f.eBits (2 ^ f.eBits - 1))
    (BitVec.ofNat f.mBits 0)

/-- Zero with the given sign. -/
def FAddV4.zero (f : Format) (sign : Bool) : BitVec f.width :=
  f.pack (BitVec.ofBool sign)
    (BitVec.ofNat f.eBits 0)
    (BitVec.ofNat f.mBits 0)

/-- Largest finite magnitude with the given sign. -/
def FAddV4.maxFinite (f : Format) (sign : Bool) : BitVec f.width :=
  f.pack (BitVec.ofBool sign)
    (BitVec.ofNat f.eBits (2 ^ f.eBits - 2))
    (BitVec.ofNat f.mBits (2 ^ f.mBits - 1))

/-- Result selected when the finite path overflows. -/
def FAddV4.overflowResult (f : Format) (sign : Bool)
    (rm : RoundingMode) : BitVec f.width :=
  if rm = RoundingMode.RDN then
    if sign then FAddV4.inf f true else FAddV4.maxFinite f false
  else if rm = RoundingMode.RUP then
    if sign then FAddV4.maxFinite f true else FAddV4.inf f false
  else if rm = RoundingMode.RTZ then
    FAddV4.maxFinite f sign
  else
    FAddV4.inf f sign

/-- Copy one operand's fields, zeroing padding. -/
def FAddV4.copyOperand (f : Format) (x : BitVec f.width) : BitVec f.width :=
  f.pack (f.signField x) (f.expField x) (f.manField x)


/-- Select a special-value result, or fall back to the finite path. -/
def FAddV4.select (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (finite : BitVec f.width) : BitVec f.width :=
  let signA := (f.signField a).getLsbD 0
  let signB := (f.signField b).getLsbD 0
  if f.isNaN a || f.isNaN b then FAddV4.qNaN f
  else if f.isInf a && f.isInf b then
    if signA = signB then FAddV4.inf f signA else FAddV4.qNaN f
  else if f.isInf a then FAddV4.inf f signA
  else if f.isInf b then FAddV4.inf f signB
  else if f.isZero a && f.isZero b then
    if signA = signB then FAddV4.zero f signA
    else FAddV4.zero f (decide (rm = RoundingMode.RDN))
  else if f.isZero a then FAddV4.copyOperand f b
  else if f.isZero b then FAddV4.copyOperand f a
  else finite

/-- Sign-extend an actual exponent to the widened V4 exponent width. -/
def FAddV4.wideExp (f : Format) (e : BitVec f.eBits) : BitVec (f.eBits + 1) :=
  BitVec.signExtend (f.eBits + 1) e

/-- Far path with widened exponent.  Mantissa and rounding bits reuse V3. -/
def FAddV4.farWide (f : Format) (signX subtract : Bool)
    (expX : BitVec f.eBits) (manX manY : BitVec (f.mBits + 1)) (d : Nat) :
    FAddV4.Unrounded f :=
  let u := FAddV3.far f signX subtract expX manX manY d
  let sum := FAddV3.farSum f manX manY subtract d
  let expW := FAddV4.wideExp f expX
  let outExp :=
    if sum.getLsbD (f.mBits + 1) then
      expW + BitVec.ofNat (f.eBits + 1) 1
    else if sum.getLsbD f.mBits then
      expW
    else
      expW - BitVec.ofNat (f.eBits + 1) 1
  { sign := u.sign, exp := outExp, man := u.man,
    roundBit := u.roundBit, stickyBit := u.stickyBit }

/-- Close path with widened exponent.  Mantissa and rounding bits reuse V3. -/
def FAddV4.closeWide (f : Format) (rm : RoundingMode) (signX subtract : Bool)
    (expY : BitVec f.eBits) (manX manY : BitVec (f.mBits + 1)) (d : Nat) :
    FAddV4.Unrounded f :=
  let u := FAddV3.close f rm signX subtract expY manX manY d
  let sumAbs := FAddV3.closeSumAbsolute f manX manY subtract d
  let leadingZeros := FAddV3.closeLeadingZeros f sumAbs
  let expW := FAddV4.wideExp f expY
  let outExp :=
    if (sumAbs.toNat == 0) then
      BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))
    else if sumAbs.getLsbD (f.mBits + 2) then
      expW + BitVec.ofNat (f.eBits + 1) 2
    else if sumAbs.getLsbD (f.mBits + 1) then
      expW + BitVec.ofNat (f.eBits + 1) 1
    else if FAddV3.closeOutputSubnormal f expY leadingZeros then
      BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))
    else
      BitVec.setWidth (f.eBits + 1)
        (FAddV3.closeExpNorm f expY leadingZeros)
  { sign := u.sign, exp := outExp, man := u.man,
    roundBit := u.roundBit, stickyBit := u.stickyBit }

/-- Step 1 and far/close selection. -/
def FAddV4.unrounded (f : Format) (rm : RoundingMode)
    (a b : BitVec f.width) : FAddV4.Unrounded f :=
  let s := FAddV3.sortOperands f a b
  if 2 ≤ s.d then
    FAddV4.farWide f s.signX s.subtract s.expX s.manX s.manY s.d
  else
    FAddV4.closeWide f rm s.signX s.subtract s.expY s.manX s.manY s.d

/-- Rounding increment of the shared mantissa logic. -/
def FAddV4.roundIncrement (f : Format) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) : Bool :=
  FAddV2.roundingLogic rm u.sign u.roundBit u.stickyBit (u.man.getLsbD 0)

/-- Carry out of the rounded mantissa. -/
def FAddV4.roundCarry (f : Format) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) : Bool :=
  (BitVec.zeroExtend (f.mBits + 1) u.man
    + BitVec.ofNat (f.mBits + 1)
        (if FAddV4.roundIncrement f rm u then 1 else 0)).getLsbD f.mBits

/-- Finite-path result, including overflow selection. -/
def FAddV4.finiteResult (f : Format) (rm : RoundingMode)
    (a b : BitVec f.width) : BitVec f.width :=
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  let carry := FAddV4.roundCarry f rm u
  let expAdj :=
    if carry then w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp
  if f.eMax < expAdj.toInt then
    FAddV4.overflowResult f w.sign rm
  else
    FAddV3.roundPack f rm u

/-- Bit-accurate model of FAddV4. -/
def FAddV4 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (_tm : TininessMode) : BitVec f.width × Flags :=
  (FAddV4.select f a b rm (FAddV4.finiteResult f rm a b), Flags.zero)

end Fpu
