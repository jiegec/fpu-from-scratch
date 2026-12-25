import Fpu.FDiv.Impl.FDivV1

/-!
# FDivV2 algorithm model

This is a Lean transcription of `fpu/src/fpu/FDivV2.scala`.  FDivV2 supports
normal operands with both signs and all five rounding modes.  Overflow and
underflow are outside the supported domain, and all exception flags are clear.

The restoring-division loop is the `mBits + 3`-bit quotient loop: it appends
one extra quotient bit compared with FDivV1 so that both the round bit and the
sticky remainder are available for rounding.
-/

namespace Fpu

/-- The restored significand `2^mBits + mantissa` (same as FDivV1). -/
def FDivV2.significand (f : Format) (x : BitVec f.width) : Nat :=
  FDivV1.significand f x

/-- Sign of an operand as a Boolean (`true` means negative). -/
def FDivV2.signOf (f : Format) (x : BitVec f.width) : Bool :=
  (f.signField x).getLsbD 0

/-- Result sign: the XOR of the operand signs. -/
def FDivV2.resSignOf (f : Format) (a b : BitVec f.width) : Bool :=
  FDivV2.signOf f a != FDivV2.signOf f b

/-- The `(mBits + 3)`-bit quotient word `q0..q(mBits + 2)`, interpreted as a
natural number: `floor (A * 2^(mBits + 2) / B)`. -/
def FDivV2.quotient (f : Format) (a b : BitVec f.width) : Nat :=
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  let first := if B ≤ A then (A - B, true) else (A, false)
  (FDivV1.divLoop B (f.mBits + 2) first.1
    (if first.2 then 1 else 0)).2

/-- The integer quotient bit `q0`, taken from the high bit of the quotient
word. -/
def FDivV2.msb (f : Format) (a b : BitVec f.width) : Bool :=
  (BitVec.ofNat (f.mBits + 3) (FDivV2.quotient f a b)).getLsbD (f.mBits + 2)

/-- The normalized, truncated mantissa field (before rounding).  When
`q0 = 1`, keep bits `q1..q(mBits)`; otherwise keep `q2..q(mBits + 1)`. -/
def FDivV2.resManOf (f : Format) (a b : BitVec f.width) : BitVec f.mBits :=
  let q := BitVec.ofNat (f.mBits + 3) (FDivV2.quotient f a b)
  if q.getLsbD (f.mBits + 2)
    then q.extractLsb' 2 f.mBits
    else q.extractLsb' 1 f.mBits

/-- The round bit: `q(mBits + 1)` when `q0 = 1`, or `q(mBits + 2)`
otherwise. -/
def FDivV2.roundBitOf (f : Format) (a b : BitVec f.width) : Bool :=
  let q := BitVec.ofNat (f.mBits + 3) (FDivV2.quotient f a b)
  if q.getLsbD (f.mBits + 2) then q.getLsbD 1 else q.getLsbD 0

/-- The sticky bit: whether the restoring-division remainder after the round
bit is nonzero. -/
def FDivV2.stickyBitOf (f : Format) (a b : BitVec f.width) : Bool :=
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  let first := if B ≤ A then (A - B, true) else (A, false)
  let n := if B ≤ A then f.mBits + 1 else f.mBits + 2
  decide ((FDivV1.divLoop B n first.1 (if first.2 then 1 else 0)).1 ≠ 0)

/-- Lean transcription of `Common.roundingLogic`, including operand sign and
the truncated mantissa LSB. -/
def FDivV2.roundingLogic (rm : RoundingMode) (sign : Bool)
    (roundBit sticky lsb : Bool) : Bool :=
  let nonZero := roundBit || sticky
  let exactHalf := roundBit && !sticky
  let lessThanHalf := !roundBit
  match rm with
  | .RDN => if sign then nonZero else false
  | .RUP => if !sign then nonZero else false
  | .RTZ => false
  | .RNA => !lessThanHalf
  | .RNE =>
      if lessThanHalf then false
      else if exactHalf then lsb else true

/-- Whether the rounded mantissa is incremented. -/
def FDivV2.incrementOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  FDivV2.roundingLogic rm (FDivV2.resSignOf f a b)
    (FDivV2.roundBitOf f a b) (FDivV2.stickyBitOf f a b)
    ((FDivV2.resManOf f a b).getLsbD 0)

/-- The increment can carry out of the `mBits`-bit mantissa.  This is the
hardware `+&` result at width `mBits + 1`. -/
def FDivV2.resManAfterPlusOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec (f.mBits + 1) :=
  let m := FDivV2.resManOf f a b
  if FDivV2.incrementOf f a b rm then
    BitVec.zeroExtend (f.mBits + 1) m + BitVec.ofNat (f.mBits + 1) 1
  else
    BitVec.zeroExtend (f.mBits + 1) m

/-- Carry out of the mantissa after adding the rounding increment. -/
def FDivV2.carryAfterPlusOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  (FDivV2.resManAfterPlusOf f a b rm).getLsbD f.mBits

/-- The final mantissa field after the rounding increment. -/
def FDivV2.resManFinalOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.mBits :=
  if FDivV2.carryAfterPlusOf f a b rm then
    BitVec.ofNat f.mBits 0
  else
    (FDivV2.resManAfterPlusOf f a b rm).extractLsb' 0 f.mBits

/-- The adjusted unbiased exponent before rounding carry. -/
def FDivV2.expAdjOf (f : Format) (a b : BitVec f.width) : BitVec f.eBits :=
  if FDivV2.msb f a b then
    FDivV1.expDiffOf f a b
  else
    FDivV1.expDiffOf f a b - BitVec.ofNat f.eBits 1

/-- The adjusted exponent after the rounding carry. -/
def FDivV2.expAdjAfterPlusOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.eBits :=
  if FDivV2.carryAfterPlusOf f a b rm then
    FDivV2.expAdjOf f a b + BitVec.ofNat f.eBits 1
  else
    FDivV2.expAdjOf f a b

/-- The biased exponent field of the rounded result. -/
def FDivV2.resExpOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.eBits :=
  FDivV2.expAdjAfterPlusOf f a b rm + BitVec.ofNat f.eBits f.bias

/-- Bit-accurate model of FDivV2.  The result sign is the XOR of the operand
signs, the mantissa is rounded according to the rounding mode, and all
exception flags are clear. -/
def FDivV2 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (_tm : TininessMode) : BitVec f.width × Flags :=
  let resSign := BitVec.ofBool (FDivV2.resSignOf f a b)
  (f.pack resSign (FDivV2.resExpOf f a b rm)
    (FDivV2.resManFinalOf f a b rm), Flags.zero)

end Fpu
