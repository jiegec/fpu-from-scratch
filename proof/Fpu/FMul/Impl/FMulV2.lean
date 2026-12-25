import Fpu.Format
import Fpu.FMul.Impl.FMulV1
import Fpu.FAdd.Impl.FAddV2

/-!
# FMulV2 algorithm model

This is a direct, bit-accurate Lean transcription of
`fpu/src/fpu/FMulV2.scala`.  FMulV2 keeps the normal-operand, normal-result
domain of FMulV1 and adds the round/sticky bits and all five rounding modes,
reusing `Common.roundingLogic` through `FAddV2.roundingLogic`.  Overflow and
underflow are not detected and all exception flags remain clear.

The product, normalization, and pre-rounding significand are shared with
FMulV1; the new part is the rounding increment and its possible carry into
the exponent.
-/

namespace Fpu

/-- The first discarded bit of the normalized product.  With a carry the
significand is `mul >> 1` and the round bit is bit `mBits`; without a carry
it is bit `mBits - 1`. -/
def FMulV2.roundBitOf (f : Format) (mul : BitVec (2 * f.mBits + 2)) : Bool :=
  let carry := mul.getLsbD (2 * f.mBits + 1)
  mul.getLsbD (if carry then f.mBits else f.mBits - 1)

/-- The OR of all discarded bits strictly below the round bit. -/
def FMulV2.stickyBitOf (f : Format) (mul : BitVec (2 * f.mBits + 2)) : Bool :=
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let keptBelowRound := if carry then f.mBits else f.mBits - 1
  decide (mul.toNat % 2 ^ keptBelowRound ≠ 0)

/-- The pre-rounding result mantissa, shared with FMulV1. -/
def FMulV2.resManOf (f : Format) (mul : BitVec (2 * f.mBits + 2)) :
    BitVec f.mBits :=
  FMulV1.resMan f mul

/-- The pre-rounding normalized exponent, shared with FMulV1. -/
def FMulV2.expMulAdjOf (f : Format) (expA expB : BitVec f.eBits)
    (carry : Bool) : BitVec (f.eBits + 1) :=
  FMulV1.expMulAdj f (FMulV1.expMul f expA expB) carry

/-- Add a rounding increment to the `mBits`-bit mantissa at width
`mBits + 1`, so the carry into the exponent is preserved. -/
def FMulV2.mantAfterPlus (f : Format) (resMan : BitVec f.mBits)
    (increment : Bool) : BitVec (f.mBits + 1) :=
  BitVec.zeroExtend (f.mBits + 1) resMan
    + BitVec.ofNat (f.mBits + 1) (if increment then 1 else 0)

/-- Add a carry to the normalized exponent, preserving the carry-out. -/
def FMulV2.expAfterCarry (f : Format) (expMulAdj : BitVec (f.eBits + 1))
    (carryAfterPlus : Bool) : BitVec (f.eBits + 1) :=
  if carryAfterPlus then expMulAdj + BitVec.ofNat (f.eBits + 1) 1
  else expMulAdj

/-- Step 4: the rounding increment decision for a normalized product. -/
def FMulV2.incrementOf (f : Format) (sign : Bool)
    (mul : BitVec (2 * f.mBits + 2)) (rm : RoundingMode) : Bool :=
  FAddV2.roundingLogic rm sign
    (FMulV2.roundBitOf f mul) (FMulV2.stickyBitOf f mul)
    ((FMulV2.resManOf f mul).getLsbD 0)

/-- Whether adding the rounding increment carries out of the mantissa. -/
def FMulV2.carryAfterPlusOf (f : Format)
    (mul : BitVec (2 * f.mBits + 2)) (increment : Bool) : Bool :=
  (FMulV2.mantAfterPlus f (FMulV2.resManOf f mul) increment).getLsbD f.mBits

/-- The final rounding mantissa field: clear on carry out of the mantissa. -/
def FMulV2.resManFinalOf (f : Format)
    (mul : BitVec (2 * f.mBits + 2)) (increment : Bool) : BitVec f.mBits :=
  let after := FMulV2.mantAfterPlus f (FMulV2.resManOf f mul) increment
  if after.getLsbD f.mBits then BitVec.ofNat f.mBits 0
  else after.extractLsb' 0 f.mBits

/-- The final biased exponent field before truncation to `eBits` bits. -/
def FMulV2.resExpOf (f : Format) (expA expB : BitVec f.eBits)
    (carry carryAfterPlus : Bool) : BitVec (f.eBits + 1) :=
  FMulV2.expAfterCarry f (FMulV2.expMulAdjOf f expA expB carry)
      carryAfterPlus
    + BitVec.ofNat (f.eBits + 1) f.bias

/-- Steps 3--5 on unpacked fields: normalize, round, handle the mantissa
carry, and pack the result. -/
def FMulV2.finish (f : Format) (sign : Bool)
    (expA expB : BitVec f.eBits) (manA manB : BitVec f.mBits)
    (rm : RoundingMode) : BitVec f.width :=
  let mul := FMulV1.mul f manA manB
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let resMan := FMulV2.resManOf f mul

  -- step 4: rounding decision.
  let increment := FMulV2.incrementOf f sign mul rm

  -- step 5: add the increment, propagate any carry into the exponent,
  -- then add the bias and pack.
  let resManAfterPlus := FMulV2.mantAfterPlus f resMan increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let resManFinal := FMulV2.resManFinalOf f mul increment
  let resExp := FMulV2.resExpOf f expA expB carry carryAfterPlus
  f.pack (BitVec.ofBool sign)
    (resExp.extractLsb' 0 f.eBits) resManFinal

/-- Bit-accurate model of FMulV2. -/
def FMulV2 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (_tm : TininessMode) : BitVec f.width × Flags :=
  let sign := (f.signField a).getLsbD 0 != (f.signField b).getLsbD 0
  (FMulV2.finish f sign (f.expField a) (f.expField b)
    (f.manField a) (f.manField b) rm, Flags.zero)

end Fpu
