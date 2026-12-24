import Fpu.Format

/-!
# FAddV1 algorithm model

This is a direct, bit-accurate Lean transcription of `fpu/src/fpu/FAddV1.scala`.
FAddV1 handles positive normal operands and normal results, uses
round-toward-zero, and leaves all exception flags clear.  It ignores the
rounding-mode and tininess-mode ports.

The arithmetic is written with `BitVec` operations of exactly the widths used
by Chisel, so explicit truncation and wrapping are part of the model rather
than hidden in mathematical integers.
-/

namespace Fpu

/-- Align Y to X by an unsigned right shift and add the restored
significands, with the sum width `mBits + 2`. -/
def FAddV1.align (f : Format) (expX expY : BitVec f.eBits)
    (manX manY : BitVec f.mBits) : BitVec (f.mBits + 2) :=
  let manXActual := f.manWithOne manX
  let manYActual := f.manWithOne manY
  let rightShift := f.expActual expX - f.expActual expY
  let manYAfterShift := manYActual >>> rightShift
  BitVec.zeroExtend (f.mBits + 2) manXActual
    + BitVec.zeroExtend (f.mBits + 2) manYAfterShift

/-- Truncate the sum to the result mantissa, removing the leading one and,
on a carry, one extra low bit. -/
def FAddV1.resManOf (f : Format) (sum : BitVec (f.mBits + 2)) : BitVec f.mBits :=
  if sum.getLsbD (f.mBits + 1)
    then sum.extractLsb' 1 f.mBits
    else sum.extractLsb' 0 f.mBits

/-- The unbiased exponent after normalization, before adding the bias. -/
def FAddV1.expAdjOf (f : Format) (expX : BitVec f.eBits) (carry : Bool) :
    BitVec f.eBits :=
  if carry then f.expActual expX + BitVec.ofNat f.eBits 1 else f.expActual expX

/-- The biased exponent field of the result. -/
def FAddV1.resExpOf (f : Format) (expX : BitVec f.eBits) (carry : Bool) :
    BitVec f.eBits :=
  FAddV1.expAdjOf f expX carry + BitVec.ofNat f.eBits f.bias

/-- Bit-accurate model of FAddV1.  Rounding is always toward zero. -/
def FAddV1 (f : Format) (a b : BitVec f.width)
    (_rm : RoundingMode) (_tm : TininessMode) : BitVec f.width × Flags :=
  -- step 1: unpack and sort the operands by exponent field.
  let signA := f.signField a
  let signB := f.signField b
  let expA := f.expField a
  let expB := f.expField b
  let manA := f.manField a
  let manB := f.manField b

  let swap := expA < expB
  let _signX := if swap then signB else signA
  let expX := if swap then expB else expA
  let manX := if swap then manB else manA
  let _signY := if swap then signA else signB
  let expY := if swap then expA else expB
  let manY := if swap then manA else manB

  -- step 2: align Y and add the restored significands.
  let sum := FAddV1.align f expX expY manX manY

  -- step 3: normalize.  `carry` is the bit above the implicit leading one.
  let carry := sum.getLsbD (f.mBits + 1)
  let resMan := FAddV1.resManOf f sum
  let resExp := FAddV1.resExpOf f expX carry

  -- step 4: pack the bias and mantissa.  The sign is always zero.
  let res := f.pack (BitVec.ofNat 1 0) resExp resMan
  (res, Flags.zero)


end Fpu
