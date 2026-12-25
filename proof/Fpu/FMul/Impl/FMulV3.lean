import Fpu.Format
import Fpu.FMul.Impl.FMulV2

/-!
# FMulV3 algorithm model

This is a direct, bit-accurate Lean transcription of
`fpu/src/fpu/FMulV3.scala`.  FMulV3 supports nonzero normal and subnormal
operands of either sign.  It normalizes subnormal operands before the
multiplication, right-shifts products whose normalized exponent is below
`eMin` into the subnormal range, and then applies the five rounding modes
through `FAddV2.roundingLogic`.  Results may be normal, subnormal, or zero;
overflow, special inputs, and exception flags are not handled.

## Step map (Chisel -> Lean)

- `step1`: `isSubnormal`, `manLeftShift`, `manNormalized`, `expAUnbiased`,
  `manAActual`, `expAActual`, `resSign`
  (`FMulV3.isSubnormalField` ... `FMulV3.manActualOf`, `FMulV3.expActualOf`).
- `step2`: `mul`, `expMul` (`FMulV3.mulOf`, `FMulV3.expMulOf`).
- `step3`: `carry`, `resMan`, `roundBit`, `stickyBit`, `expMulAdj`
  (`FMulV3.expMulAdjOf`, `FMulV2.resManOf`/`roundBitOf`/`stickyBitOf`).
- `step4`: `outputSubnormal`, `rightShift`, `resManAfterShift`,
  `roundBitAfterShift`, `stickyBitAfterShift`, `expMulAdjAfterShift`
  (`FMulV3.outputSubnormalOf` ... `FMulV3.expMulAdjAfterShiftOf`).
- `step5`: rounding decision (`FAddV2.roundingLogic` in `finish`).
- `step6`: `resManAfterPlus`, `carryAfterPlus`, `expMulAdjAfterPlus`,
  `resManFinal`, `resExp`, `io.res` (`FMulV3.finish`,
  `FMulV3.expMulAdjAfterPlusOf`).
-/

namespace Fpu

/-! ## step 1: classify and normalize operands -/

/-- Chisel `step1.isSubnormalA/B` (field-level helper). -/
def FMulV3.isSubnormalField (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : Bool :=
  decide (e.toNat = 0) && decide (m.toNat ≠ 0)

/-- The left shift that normalizes a subnormal mantissa.  It places the
highest set bit at position `mBits`; zero maps to shift zero. -/
def FMulV3.manLeftShiftOf (f : Format) (m : BitVec f.mBits) : Nat :=
  if m.toNat = 0 then 0 else f.mBits - Nat.log2 m.toNat

/-- The normalized subnormal mantissa, with its leading one at bit `mBits`. -/
def FMulV3.manNormalizedOf (f : Format) (m : BitVec f.mBits) :
    BitVec (f.mBits + 1) :=
  BitVec.ofNat (f.mBits + 1)
    (m.toNat * 2 ^ FMulV3.manLeftShiftOf f m)

/-- The `eBits`-wide unbiased operand exponent before subnormal
normalization. -/
def FMulV3.expUnbiasedOf (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : BitVec f.eBits :=
  if FMulV3.isSubnormalField f e m then
    BitVec.ofInt f.eBits f.eMin
  else
    f.expActual e

/-- Step 1 normalized exponent at width `eBits + 1`.  Normal inputs keep
their unbiased exponent; subnormal inputs subtract the normalization
left shift from `eMin`. -/
def FMulV3.expActualOf (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : BitVec (f.eBits + 1) :=
  let u := FMulV3.expUnbiasedOf f e m
  let ls := BitVec.ofNat (f.eBits + 1) (FMulV3.manLeftShiftOf f m)
  if FMulV3.isSubnormalField f e m then
    BitVec.signExtend (f.eBits + 1) u - ls
  else
    BitVec.signExtend (f.eBits + 1) u

/-- Step 1 normalized significand at width `mBits + 1`. -/
def FMulV3.manActualOf (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : BitVec (f.mBits + 1) :=
  if FMulV3.isSubnormalField f e m then
    FMulV3.manNormalizedOf f m
  else
    BitVec.zeroExtend (f.mBits + 1) m
      + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

/-! ## step 2: multiply significands and add exponents -/

/-- Chisel `step2.mul`. -/
def FMulV3.mulOf (f : Format) (a b : BitVec (f.mBits + 1)) :
    BitVec (2 * f.mBits + 2) :=
  BitVec.zeroExtend (2 * f.mBits + 2) a
    * BitVec.zeroExtend (2 * f.mBits + 2) b

/-- Chisel `step2.expMul`. -/
def FMulV3.expMulOf (f : Format) (a b : BitVec (f.eBits + 1)) :
    BitVec (f.eBits + 2) :=
  BitVec.signExtend (f.eBits + 2) a
    + BitVec.signExtend (f.eBits + 2) b

/-! ## step 3: normalize the product and extract round/sticky bits -/

/-- Chisel `step3.expMulAdj`. -/
def FMulV3.expMulAdjOf (f : Format) (carry : Bool)
    (expMul : BitVec (f.eBits + 2)) : BitVec (f.eBits + 2) :=
  if carry then expMul + BitVec.ofNat (f.eBits + 2) 1 else expMul

/-! ## step 4: subnormal right shift -/

/-- Chisel `step4.outputSubnormal`. -/
def FMulV3.outputSubnormalOf (f : Format)
    (expMulAdj : BitVec (f.eBits + 2)) : Bool :=
  decide (expMulAdj.toInt < f.eMin)

/-- Chisel `step4.rightShift`. -/
def FMulV3.rightShiftOf (f : Format)
    (expMulAdj : BitVec (f.eBits + 2)) : BitVec (f.eBits + 2) :=
  BitVec.ofInt (f.eBits + 2) f.eMin - expMulAdj

/-- The normalized significand with its implicit leading one restored. -/
def FMulV3.manWithLeadingOneOf (f : Format)
    (resMan : BitVec f.mBits) : BitVec (f.mBits + 1) :=
  BitVec.zeroExtend (f.mBits + 1) resMan
    + BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)

/-- Chisel `step4.resManAfterShift`. `(resMan + 2^mBits) >> (eMin - exp)` low
`mBits` bits. -/
def FMulV3.resManAfterShiftOf (f : Format)
    (expMulAdj : BitVec (f.eBits + 2))
    (resMan : BitVec f.mBits) : BitVec f.mBits :=
  BitVec.setWidth f.mBits
    (FMulV3.manWithLeadingOneOf f resMan
      >>> FMulV3.rightShiftOf f expMulAdj)

/-- Chisel `step4.roundBitAfterShift`. -/
def FMulV3.roundBitAfterShiftOf (f : Format)
    (expMulAdj : BitVec (f.eBits + 2))
    (resMan : BitVec f.mBits) : Bool :=
  let d := (FMulV3.rightShiftOf f expMulAdj).toNat
  let w := FMulV3.manWithLeadingOneOf f resMan
  if d = 0 then false
  else if d ≤ f.mBits + 1 then w.getLsbD (d - 1)
  else false

/-- Chisel `step4.stickyBitAfterShift`: the old round and sticky bits, plus all mantissa bits below the new round bit. -/
def FMulV3.stickyBitAfterShiftOf (f : Format)
    (roundBit stickyBit : Bool) (expMulAdj : BitVec (f.eBits + 2))
    (resMan : BitVec f.mBits) : Bool :=
  let d := (FMulV3.rightShiftOf f expMulAdj).toNat
  let w := FMulV3.manWithLeadingOneOf f resMan
  stickyBit || roundBit
    || decide (w.toNat % 2 ^ Nat.min (f.mBits + 1) (d - 1) ≠ 0)

/-- Chisel `step4.expMulAdjAfterShift`. -/
def FMulV3.expMulAdjAfterShiftOf (f : Format)
    (outputSubnormal : Bool) (expMulAdj : BitVec (f.eBits + 2)) :
    BitVec (f.eBits + 1) :=
  if outputSubnormal then
    BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))
  else
    BitVec.setWidth (f.eBits + 1) expMulAdj

/-! ## step 5: rounding decision -/

-- The increment is `FAddV2.roundingLogic`, used directly in `FMulV3.finish`.

/-! ## step 6: rounding carry, exponent bias, and pack -/

/-- Chisel `step6.expMulAdjAfterPlus`. -/
def FMulV3.expMulAdjAfterPlusOf (f : Format)
    (expMulAdjAfterShift : BitVec (f.eBits + 1))
    (carryAfterPlus : Bool) : BitVec (f.eBits + 1) :=
  if carryAfterPlus then
    expMulAdjAfterShift + BitVec.ofNat (f.eBits + 1) 1
  else expMulAdjAfterShift

/-- Steps 1--6 on unpacked fields. -/
def FMulV3.finish (f : Format) (sign : Bool)
    (expA expB : BitVec f.eBits) (manA manB : BitVec f.mBits)
    (rm : RoundingMode) : BitVec f.width :=
  let expAActual := FMulV3.expActualOf f expA manA
  let expBActual := FMulV3.expActualOf f expB manB
  let manAActual := FMulV3.manActualOf f expA manA
  let manBActual := FMulV3.manActualOf f expB manB

  -- step 2: multiply the normalized significands, sum the exponents.
  let mul := FMulV3.mulOf f manAActual manBActual
  let expMul := FMulV3.expMulOf f expAActual expBActual

  -- step 3: normalize the product and extract round/sticky bits.
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let resMan := FMulV2.resManOf f mul
  let roundBit := FMulV2.roundBitOf f mul
  let stickyBit := FMulV2.stickyBitOf f mul
  let expMulAdj := FMulV3.expMulAdjOf f carry expMul

  -- step 4: shift into the subnormal range when required.
  let outputSubnormal := FMulV3.outputSubnormalOf f expMulAdj
  let resManAfterShift :=
    if outputSubnormal then FMulV3.resManAfterShiftOf f expMulAdj resMan
    else resMan
  let roundBitAfterShift :=
    if outputSubnormal then
      FMulV3.roundBitAfterShiftOf f expMulAdj resMan
    else roundBit
  let stickyBitAfterShift :=
    if outputSubnormal then
      FMulV3.stickyBitAfterShiftOf f roundBit stickyBit expMulAdj resMan
    else stickyBit
  let expMulAdjAfterShift :=
    FMulV3.expMulAdjAfterShiftOf f outputSubnormal expMulAdj

  -- step 5: rounding decision.
  let increment := FAddV2.roundingLogic rm sign roundBitAfterShift stickyBitAfterShift
    (resManAfterShift.getLsbD 0)

  -- step 6: increment, propagate the mantissa carry, add the bias, pack.
  let resManAfterPlus := FMulV2.mantAfterPlus f resManAfterShift increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expMulAdjAfterPlus :=
    FMulV3.expMulAdjAfterPlusOf f expMulAdjAfterShift carryAfterPlus
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  let resExp := expMulAdjAfterPlus + BitVec.ofNat (f.eBits + 1) f.bias
  f.pack (BitVec.ofBool sign)
    (resExp.extractLsb' 0 f.eBits) resManFinal

/-- Bit-accurate model of FMulV3. -/
def FMulV3 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (_tm : TininessMode) : BitVec f.width × Flags :=
  let sign := (f.signField a).getLsbD 0 != (f.signField b).getLsbD 0
  (FMulV3.finish f sign (f.expField a) (f.expField b)
    (f.manField a) (f.manField b) rm, Flags.zero)

end Fpu
