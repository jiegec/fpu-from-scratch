import Fpu.FMul.Impl.FMulV4
import Fpu.FMul.Spec.FMulV3Spec

/-!
# FMulV9 algorithm model

This is a direct, bit-accurate Lean transcription of
`fpu/src/fpu/FMulV9.scala`.

V9 carries exponents in biased form.  A zero exponent field (zero or a
subnormal) is replaced by biased `1`, so the product exponent is
`expABiased + expBBiased - bias`.  A subnormal operand keeps its significand
unnormalized; the left shift that would normalize it (`manLeftShift`) is not
materialized.  Instead, step 2 multiplies the unnormalized significands and
step 3/4 shift the product by a single variable right shift:

* for a normal result the shift is `mBits - manLeftShift`; the normalization
  carry is applied afterwards by taking the mantissa one bit higher;
* for a subnormal result the shift is `mBits + 1 - expMul`, which lands the
  product on the fixed subnormal LSB weight `2^(eMin - mBits)`;
* two zero bits hang below the product so the same right shift delivers the
  mantissa, the round bit, and one bit finer than the round bit for tininess
  after rounding.  The sticky bits are obtained from the product shifted the
  other way, with the shift amount clamped so all product bits participate
  when the right shift would leave the product range.

The subnormal decision is split: step 3 uses the carry-free comparison
`expMulAfterShift <= 0` to choose the right shift, and step 4 settles the
actual subnormal/tininess decision with the carry.  Step 6 combines the
rounding increment, overflow selection, special values, and all exception
flags, mirroring the branch order of the Chisel implementation.

## Step map (Chisel -> Lean)

- `step1`: `isSubnormalA/B`, `manAActual`, `manBActual`, `expABiased`,
  `expBBiased`, `manSubnormal`, `manLeftShift` (`FMulV9.isSubnormalA` ...,
  `FMulV9.manAActualOf`, `FMulV9.expABiasedOf`, `FMulV9.manSubnormalOf`,
  `FMulV9.manLeftShiftOf`).
- `step2`: `mul`, `expMul` (`FMulV9.mulOf`, `FMulV9.expMulOf`).
- `step3`: `expMulAfterShift`, `outputSubnormal` (carry-free),
  `normalRightShift`, `subnormalRightShift`, `rightShift`, `carry`
  (`FMulV9.expMulAfterShiftOf` ... `FMulV9.carryOf`).
- `step4`: `shifted`, `stepCarry`, `tinyAfterShift`, `shiftOne`,
  `resManAfterShift`, `roundBitAfterShift`, `stickyShift`, `mulLeftShifted`,
  `stickyBitAfterShift`, `roundBitForTiny`, `stickyBitForTiny`,
  `resManForTiny`, `expMulAdj`, `expMulAdjAfterShift`
  (`FMulV9.shiftedOf` ... `FMulV9.expMulAdjAfterShiftOf`).
- `step5`: `increment` (`FMulV9.incrementOf`).
- `step6`: `resManAfterPlus`, `carryAfterPlus`, `overflow`, `resManFinal`,
  `resExp`, `finiteResult`, `tinyAfterRound`, flags, special selection,
  final result (`FMulV9.resManAfterPlusOf` ... `FMulV9.finalOf`, `FMulV9`).
-/

namespace Fpu

/-! ## step 1: classify and prepare operands -/

/-- Chisel `step1.isSubnormalA`. -/
def FMulV9.isSubnormalA (f : Format) (a : BitVec f.width) : Bool :=
  FMulV3.isSubnormalField f (f.expField a) (f.manField a)

def FMulV9.isSubnormalB (f : Format) (b : BitVec f.width) : Bool :=
  FMulV3.isSubnormalField f (f.expField b) (f.manField b)

/-- The V9 operand significands: `Cat(!isSubnormalOrZero, man)`. -/
def FMulV9.manAActualOf (f : Format) (a : BitVec f.width) :
    BitVec (f.mBits + 1) :=
  if (f.expField a).toNat = 0 then
    BitVec.zeroExtend (f.mBits + 1) (f.manField a)
  else
    BitVec.zeroExtend (f.mBits + 1) (f.manField a)
      + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

def FMulV9.manBActualOf (f : Format) (b : BitVec f.width) :
    BitVec (f.mBits + 1) :=
  if (f.expField b).toNat = 0 then
    BitVec.zeroExtend (f.mBits + 1) (f.manField b)
  else
    BitVec.zeroExtend (f.mBits + 1) (f.manField b)
      + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

/-- The biased exponent: the exponent field, except that a zero exponent
field (zero or subnormal) uses the biased `eMin` value `1`. -/
def FMulV9.expABiasedOf (f : Format) (a : BitVec f.width) : BitVec f.eBits :=
  if (f.expField a).toNat = 0 then
    BitVec.ofNat f.eBits 1
  else
    f.expField a

def FMulV9.expBBiasedOf (f : Format) (b : BitVec f.width) : BitVec f.eBits :=
  if (f.expField b).toNat = 0 then
    BitVec.ofNat f.eBits 1
  else
    f.expField b

/-- The selected subnormal significand: A's if A is subnormal, otherwise
B's. -/
def FMulV9.manSubnormalOf (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  if FMulV9.isSubnormalA f a then f.manField a else f.manField b

/-- The gated scan of `manSubnormal`: the number of left shifts needed to
move its highest set bit to bit `mBits`.  The scan is gated by the presence
of a subnormal operand, so it is zero otherwise. -/
def FMulV9.manLeftShiftOf (f : Format) (a b : BitVec f.width) : Nat :=
  if FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b then
    FMulV3.manLeftShiftOf f (FMulV9.manSubnormalOf f a b)
  else 0

/-! ## step 2: multiply significands and add biased exponents -/

/-- Chisel `step2.mul`. -/
def FMulV9.mulOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  BitVec.zeroExtend (2 * f.mBits + 2) (FMulV9.manAActualOf f a)
    * BitVec.zeroExtend (2 * f.mBits + 2) (FMulV9.manBActualOf f b)

/-- Chisel `step2.expMul`. -/
def FMulV9.expMulOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  (BitVec.zeroExtend (f.eBits + 2) (FMulV9.expABiasedOf f a)
    + BitVec.zeroExtend (f.eBits + 2) (FMulV9.expBBiasedOf f b))
  - BitVec.ofNat (f.eBits + 2) f.bias

/-! ## step 3: choose the single variable right shift -/

/-- Chisel `step3.expMulAfterShift`. -/
def FMulV9.expMulAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  FMulV9.expMulOf f a b
    - BitVec.ofNat (f.eBits + 2) (FMulV9.manLeftShiftOf f a b)

/-- Step-3 carry-free subnormal decision `expMulAfterShift <= 0` (signed). -/
def FMulV9.outputSubnormalOf (f : Format) (a b : BitVec f.width) : Bool :=
  decide ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0)

/-- Step-3 normal-result right-shift candidate `mBits - manLeftShift`, at
width `eBits + 2`. -/
def FMulV9.normalRightShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  BitVec.ofNat (f.eBits + 2) (f.mBits - FMulV9.manLeftShiftOf f a b)

/-- Step-3 subnormal-result right-shift candidate `mBits + 1 - expMul`, at
width `eBits + 2`. -/
def FMulV9.subnormalRightShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  BitVec.ofNat (f.eBits + 2) (f.mBits + 1) - FMulV9.expMulOf f a b

/-- The selected right shift of step 3. -/
def FMulV9.rightShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  if FMulV9.outputSubnormalOf f a b then
    FMulV9.subnormalRightShiftOf f a b
  else
    FMulV9.normalRightShiftOf f a b

/-- The selected product bit that is the normalization carry.  In the RTL
this is a parallel scan over `manSubnormal` selecting `mul[mBits + 1 + i]`;
with `manLeftShift = mBits - i` this is exactly bit `2*mBits + 1 -
manLeftShift` (and bit `2*mBits + 1` when no operand is subnormal). -/
def FMulV9.carryOf (f : Format) (a b : BitVec f.width) : Bool :=
  (FMulV9.mulOf f a b).getLsbD
    (2 * f.mBits + 1 - FMulV9.manLeftShiftOf f a b)

/-! ## step 4: single variable right shift and sticky/tininess preprocessing -/

/-- Chisel `step4.shifted`: the single right-shifted product: `Cat(mul, 0.U(2.W)) >>
rightShift`. -/
def FMulV9.shiftedOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 4) :=
  (BitVec.shiftLeft
      (BitVec.zeroExtend (2 * f.mBits + 4) (FMulV9.mulOf f a b)) 2)
    >>> FMulV9.rightShiftOf f a b

/-- Chisel `step4.stepCarry`. -/
def FMulV9.stepCarryOf (f : Format) (a b : BitVec f.width) : Bool :=
  FMulV9.carryOf f a b

/-- Step-4 `tinyAfterShift`: the exact product is below `2^eMin`.  It settles
the boundary left open by the carry-free step-3 decision. -/
def FMulV9.tinyAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let e := (FMulV9.expMulAfterShiftOf f a b).toInt
  e < 0 || (e = 0 && !FMulV9.stepCarryOf f a b)

/-- Step-4 shift-by-one flag: the product is in `[2, 4)` (carry set) and the
step-3 selection was not already the subnormal shift. -/
def FMulV9.shiftOneOf (f : Format) (a b : BitVec f.width) : Bool :=
  !FMulV9.outputSubnormalOf f a b && FMulV9.stepCarryOf f a b

/-- Chisel `step4.resManAfterShift`. -/
def FMulV9.resManAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  let shifted := FMulV9.shiftedOf f a b
  if FMulV9.shiftOneOf f a b then
    shifted.extractLsb' 3 f.mBits
  else
    shifted.extractLsb' 2 f.mBits

/-- Chisel `step4.roundBitAfterShift`. -/
def FMulV9.roundBitAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let shifted := FMulV9.shiftedOf f a b
  if FMulV9.shiftOneOf f a b then
    shifted.getLsbD 2
  else
    shifted.getLsbD 1

/-- Chisel `step4.stickyShift` (`2*mBits + 3 - rightShift`, clamped to 0 when
the right shift would take every product bit below the round bit. -/
def FMulV9.stickyShiftOf (f : Format) (a b : BitVec f.width) : Nat :=
  let rightShift := (FMulV9.rightShiftOf f a b).toNat
  if rightShift > 2 * f.mBits + 3 then 0 else 2 * f.mBits + 3 - rightShift

/-- The product with the discarded low bits lifted to the top of the word:
low `2*mBits + 2` bits of `mul << stickyShift`. -/
def FMulV9.mulLeftShiftedOf (f : Format) (a b : BitVec f.width) :
    BitVec (2 * f.mBits + 2) :=
  BitVec.shiftLeft (FMulV9.mulOf f a b) (FMulV9.stickyShiftOf f a b)

/-- Step-4 sticky bit after the shift. -/
def FMulV9.stickyBitAfterShiftOf (f : Format) (a b : BitVec f.width) : Bool :=
  let stickyNoShiftOne := decide ((FMulV9.mulLeftShiftedOf f a b).toNat ≠ 0)
  let roundNoShiftOne := (FMulV9.shiftedOf f a b).getLsbD 1
  if FMulV9.shiftOneOf f a b then
    stickyNoShiftOne || roundNoShiftOne
  else
    stickyNoShiftOne

/-- Step-4 round bit one bit finer than the round bit, for tininess after
rounding. -/
def FMulV9.roundBitForTinyOf (f : Format) (a b : BitVec f.width) : Bool :=
  (FMulV9.shiftedOf f a b).getLsbD 0

/-- Step-4 sticky bit one bit finer than the round bit, for tininess after
rounding. -/
def FMulV9.stickyBitForTinyOf (f : Format) (a b : BitVec f.width) : Bool :=
  decide ((FMulV9.mulLeftShiftedOf f a b).toNat % 2 ^ (2 * f.mBits + 1) ≠ 0)

/-- Step-4 mantissa window one bit finer, for tininess after rounding. -/
def FMulV9.resManForTinyOf (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  (FMulV9.shiftedOf f a b).extractLsb' 1 f.mBits

/-- Chisel `step4.expMulAdj`. -/
def FMulV9.expMulAdjOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  FMulV9.expMulAfterShiftOf f a b
    + BitVec.ofNat (f.eBits + 2)
        (if FMulV9.stepCarryOf f a b then 1 else 0)

/-- Chisel `step4.expMulAdjAfterShift`: biased exponent pinned to 0 when the
exact product is tiny. -/
def FMulV9.expMulAdjAfterShiftOf (f : Format) (a b : BitVec f.width) :
    BitVec (f.eBits + 2) :=
  if FMulV9.tinyAfterShiftOf f a b then 0
  else FMulV9.expMulAdjOf f a b

/-! ## step 5: rounding decision -/

/-- Chisel `step5.increment`. -/
def FMulV9.incrementOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  FAddV2.roundingLogic rm (FMulV3.specSign f a b)
    (FMulV9.roundBitAfterShiftOf f a b)
    (FMulV9.stickyBitAfterShiftOf f a b)
    ((FMulV9.resManAfterShiftOf f a b).getLsbD 0)

/-! ## step 6: rounding increment, overflow, flags, and final result -/

/-- Chisel `step6.resManAfterPlus`, at width
`mBits + 1`. -/
def FMulV9.resManAfterPlusOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec (f.mBits + 1) :=
  FMulV2.mantAfterPlus f (FMulV9.resManAfterShiftOf f a b)
    (FMulV9.incrementOf f a b rm)

/-- Chisel `step6.carryAfterPlus`. -/
def FMulV9.carryAfterPlusOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  (FMulV9.resManAfterPlusOf f a b rm).getLsbD f.mBits

/-- Chisel `tinyAfterRound`. -/
def FMulV9.tinyAfterRoundOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let e := (FMulV9.expMulAfterShiftOf f a b).toInt
  if !FMulV9.tinyAfterShiftOf f a b then
    false
  else if e < 0 then
    true
  else
    let manTiny := FMulV9.resManForTinyOf f a b
    if manTiny.toNat = 2 ^ f.mBits - 1 then
      ! FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          (FMulV9.roundBitForTinyOf f a b)
          (FMulV9.stickyBitForTinyOf f a b)
          (manTiny.getLsbD 0)
    else
      true

/-- Chisel `step6.overflow`. -/
def FMulV9.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let e := (FMulV9.expMulAdjAfterShiftOf f a b).toInt
  let bound := f.eMax + (f.bias : Int)
  let carry := FMulV9.carryAfterPlusOf f a b rm
  decide (bound < e) || (decide (e = bound) && carry)

/-- Chisel `step6.resManFinal`. -/
def FMulV9.resManFinalOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.mBits :=
  let after := FMulV9.resManAfterPlusOf f a b rm
  if FMulV9.carryAfterPlusOf f a b rm then
    0
  else after.extractLsb' 0 f.mBits

/-- Chisel `step6.resExp`. -/
def FMulV9.resExpOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.eBits :=
  let e := FMulV9.expMulAdjAfterShiftOf f a b
    + BitVec.ofNat (f.eBits + 2)
        (if FMulV9.carryAfterPlusOf f a b rm then 1 else 0)
  BitVec.setWidth f.eBits e

/-- Chisel step-6 finite result, including overflow selection. -/
def FMulV9.finiteResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  let sign := FMulV3.specSign f a b
  if FMulV9.overflowOf f a b rm then
    FAddV4.overflowResult f sign rm
  else
    f.pack (BitVec.ofBool sign) (FMulV9.resExpOf f a b rm)
      (FMulV9.resManFinalOf f a b rm)

/-- Chisel `io.flags` in the finite nonzero branch. -/
def FMulV9.finiteFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let overflow := FMulV9.overflowOf f a b rm
  let discard := FMulV9.roundBitAfterShiftOf f a b
    || FMulV9.stickyBitAfterShiftOf f a b
  let inexact := discard || overflow
  let tiny :=
    match tm with
    | .before => FMulV9.tinyAfterShiftOf f a b
    | .after => FMulV9.tinyAfterRoundOf f a b rm
  { invalid := false
    divideByZero := false
    overflow := overflow
    underflow := tiny && inexact
    inexact := inexact }

/-- Chisel step-6 special-value/finite selector, in branch order. -/
def FMulV9.finalOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  let sign := FMulV3.specSign f a b
  if f.isZero a then
    if f.isInf b || f.isNaN b then
      (FAddV4.qNaN f,
        { Flags.zero with invalid := f.isInf b || f.isSNaN b })
    else
      (FAddV4.zero f sign, Flags.zero)
  else if f.isInf a then
    if f.isZero b || f.isNaN b then
      (FAddV4.qNaN f,
        { Flags.zero with invalid := f.isZero b || f.isSNaN b })
    else
      (FAddV4.inf f sign, Flags.zero)
  else if f.isNaN a then
    (FAddV4.qNaN f,
      { Flags.zero with invalid := f.isSNaN a || f.isSNaN b })
  else if f.isZero b then
    (FAddV4.zero f sign, Flags.zero)
  else if f.isInf b then
    (FAddV4.inf f sign, Flags.zero)
  else if f.isNaN b then
    (FAddV4.qNaN f, { Flags.zero with invalid := f.isSNaN b })
  else
    (FMulV9.finiteResult f a b rm,
      FMulV9.finiteFlags f a b rm tm)

/-- Bit-accurate model of FMulV9. -/
def FMulV9 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  FMulV9.finalOf f a b rm tm

end Fpu
