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

/-- Bit-accurate model of FAddV1.  Rounding is always toward zero. -/
def FAddV1 (f : Format) (a b : BitVec f.width) : BitVec f.width × Flags :=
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

  -- Unbiased exponents in the eBits-wide two's-complement representation.
  let expXActual := f.expActual expX
  let expYActual := f.expActual expY

  -- Restore the implicit leading one.  The sum is eBits+1 bits wide.
  let manXActual := f.manWithOne manX
  let manYActual := f.manWithOne manY

  -- step 2: align Y by unsigned right shift, then add.
  let rightShift := expXActual - expYActual
  let manYAfterShift := manYActual >>> rightShift
  let sum :=
    BitVec.zeroExtend (f.mBits + 2) manXActual
      + BitVec.zeroExtend (f.mBits + 2) manYAfterShift

  -- step 3: normalize.  `carry` is the bit above the implicit leading one.
  let carry := sum.getLsbD (f.mBits + 1)
  let resMan :=
    if carry then sum.extractLsb' 1 f.mBits else sum.extractLsb' 0 f.mBits
  let expAdj :=
    if carry then expXActual + BitVec.ofNat f.eBits 1 else expXActual

  -- step 4: bias the exponent and pack.  The sign is always zero.
  let resExp := expAdj + BitVec.ofNat f.eBits f.bias
  let res :=
    f.pack (BitVec.ofNat 1 0) resExp resMan
  (res, Flags.zero)

/-- The exact sum of two positive normal operands, expressed as an integer
number of units of `2^(eMin - mBits)`, the smallest subnormal quantum. -/
def FAddV1.exactSum (f : Format) (a b : BitVec f.width) : Nat :=
  (2 ^ f.mBits + (f.manField a).toNat) * 2 ^ ((f.expField a).toNat - 1)
    + (2 ^ f.mBits + (f.manField b).toNat)
        * 2 ^ ((f.expField b).toNat - 1)

/-- The specification: round the exact sum toward zero to a normal result.

If the exact sum is `V * 2^(eMin - mBits)`, then `u = floor(log2 V) - mBits`
is the position of its leading bit relative to the smallest subnormal quantum.
The result has exponent field `u + 1` and significand `V / 2^u`.  The
hypotheses of the correctness theorem ensure that this is a normal number and
that no overflow occurs. -/
def FAddV1.spec (f : Format) (a b : BitVec f.width) : BitVec f.width :=
  let v := FAddV1.exactSum f a b
  let u := Nat.log2 v - f.mBits
  let significand := v / 2 ^ u
  f.pack (BitVec.ofNat 1 0)
    (BitVec.ofNat f.eBits (u + 1))
    (BitVec.ofNat f.mBits (significand - 2 ^ f.mBits))

end Fpu
