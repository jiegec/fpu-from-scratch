import Fpu.Format

/-!
# FMulV1 algorithm model

This is a direct, bit-accurate Lean transcription of
`fpu/src/fpu/FMulV1.scala`.  FMulV1 handles normal operands and normal
results of either sign.  It always truncates (rounds toward zero), ignores
the rounding-mode and tininess-mode ports, and leaves every exception flag
clear.  Overflow and underflow are not detected.

The arithmetic is written with `BitVec` operations of exactly the widths used
by Chisel, so explicit truncation and wrapping are part of the model rather
than hidden in mathematical integers.

## Step map (Chisel -> Lean)

- `step1`: unpack `a`/`b` and restore the hidden significand bit
  (`FMulV1` main; `Format.expActual`, `Format.manWithOne`).
- `step2`: `mul`, `expMul` (`FMulV1.mul`, `FMulV1.expMul`).
- `step3`: `carry`, `mulAdj`, `expMulAdj`, `resMan`
  (`FMulV1.mulAdj`, `FMulV1.expMulAdj`, `FMulV1.resMan`).
- `step4`: `resExp`, `io.res` (`FMulV1.resExp`, pack in `FMulV1`).
-/

namespace Fpu

/-! ## step 2: multiply significands and add exponents -/

/-- Chisel `step1.manAActual * step1.manBActual` (product at width `2*mBits + 2`).  Both restored
significands are `mBits + 1` bits wide, so their product fits exactly in
`2*mBits + 2` bits. -/
def FMulV1.mul (f : Format) (manA manB : BitVec f.mBits) :
    BitVec (2 * f.mBits + 2) :=
  BitVec.zeroExtend (2 * f.mBits + 2) (f.manWithOne manA)
    * BitVec.zeroExtend (2 * f.mBits + 2) (f.manWithOne manB)

/-- Chisel `step2.expMul`: biased exponent sum sign-extended to
`eBits + 1` bits so the addition cannot wrap. -/
def FMulV1.expMul (f : Format) (expA expB : BitVec f.eBits) :
    BitVec (f.eBits + 1) :=
  BitVec.signExtend (f.eBits + 1) (f.expActual expA)
    + BitVec.signExtend (f.eBits + 1) (f.expActual expB)

/-! ## step 3: normalize the product and form `resMan` -/

/-- Chisel `step3.carry` selects whether the product significand is shifted right
by one; this is the corresponding `mulAdj`.
has a carry out of the leading bit. -/
def FMulV1.mulAdj (f : Format) (mul : BitVec (2 * f.mBits + 2)) :
    BitVec (2 * f.mBits + 1) :=
  if mul.getLsbD (2 * f.mBits + 1) then
    mul.extractLsb' 1 (2 * f.mBits + 1)
  else
    mul.extractLsb' 0 (2 * f.mBits + 1)

/-- Chisel `step3.expMulAdj`. -/
def FMulV1.expMulAdj (f : Format) (expMul : BitVec (f.eBits + 1))
    (carry : Bool) : BitVec (f.eBits + 1) :=
  if carry then expMul + BitVec.ofNat (f.eBits + 1) 1 else expMul

/-- Chisel `step3.resMan`.
one removed and the low `mBits` bits discarded. -/
def FMulV1.resMan (f : Format) (mul : BitVec (2 * f.mBits + 2)) :
    BitVec f.mBits :=
  (FMulV1.mulAdj f mul).extractLsb' f.mBits f.mBits

/-! ## step 4: add the bias and pack the result -/

/-- Chisel `step6.resExp` (in V1 the pack is simply step 4). -/
def FMulV1.resExp (f : Format) (expA expB : BitVec f.eBits)
    (carry : Bool) : BitVec (f.eBits + 1) :=
  FMulV1.expMulAdj f (FMulV1.expMul f expA expB) carry
    + BitVec.ofNat (f.eBits + 1) f.bias

/-- Bit-accurate model of FMulV1. -/
def FMulV1 (f : Format) (a b : BitVec f.width)
    (_rm : RoundingMode) (_tm : TininessMode) : BitVec f.width × Flags :=
  -- step 1: unpack and restore the implicit leading ones.
  let signA := f.signField a
  let signB := f.signField b
  let expA := f.expField a
  let expB := f.expField b
  let manA := f.manField a
  let manB := f.manField b

  -- step 2: multiply the significands and add the actual exponents.
  let mul := FMulV1.mul f manA manB
  let carry := mul.getLsbD (2 * f.mBits + 1)

  -- step 3: normalize the product (round toward zero by truncation).
  let resMan := FMulV1.resMan f mul

  -- step 4: add the bias, keep the low exponent bits, and pack.
  let resExp := FMulV1.resExp f expA expB carry
  let res := f.pack
    (BitVec.ofBool
      (signA.getLsbD 0 != signB.getLsbD 0))
    (resExp.extractLsb' 0 f.eBits)
    resMan
  (res, Flags.zero)

end Fpu
