import Fpu.FDiv.Impl.FDivV5

/-!
# FDivV6 algorithm model

FDivV6 keeps the V5 result and flag paths but replaces restoring division with
non-restoring division.  The signed partial remainder is kept as a
mathematical integer (it fits in the Chisel `mBits+2` signed residual width
under `formatFits`), and each fractional quotient digit is `+1` or `-1`.
-/

namespace Fpu

/-- One non-restoring division step: select digit `+1` for a nonnegative
remainder and `-1` for a negative remainder. -/
def FDivV6.nrStep (B : Nat) (r : Int) : Int × Bool :=
  if 0 ≤ r then
    (2 * r - (B : Int), true)
  else
    (2 * r + (B : Int), false)

/-- `n` non-restoring iterations.  The accumulator appends one encoded digit
per step, most-significant first. -/
def FDivV6.nrLoop (B : Nat) : Nat → Int → Nat → Int × Nat
  | 0, r, x => (r, x)
  | n + 1, r, x =>
      let s := FDivV6.nrStep B r
      FDivV6.nrLoop B n s.1 (2 * x + (if s.2 then 1 else 0))

/-- The number of fractional quotient digits (the quotient word is
`mBits + 3` bits including the integer bit `q0`). -/
def FDivV6.digitCount (f : Format) : Nat := f.mBits + 2

/-- The integer quotient bit `q0 = (A >= B)`. -/
def FDivV6.q0 (f : Format) (a b : BitVec f.width) : Nat :=
  if FDivV3.manActual f b ≤ FDivV3.manActual f a then 1 else 0

/-- The remainder after the integer bit. -/
def FDivV6.initialRem (f : Format) (a b : BitVec f.width) : Int :=
  (FDivV3.manActual f a : Int)
    - (FDivV6.q0 f a b : Int) * (FDivV3.manActual f b : Int)

/-- Final signed remainders and encoded fractional digits. -/
def FDivV6.nrResult (f : Format) (a b : BitVec f.width) : Int × Nat :=
  FDivV6.nrLoop (FDivV3.manActual f b) (FDivV6.digitCount f)
    (FDivV6.initialRem f a b) 0

/-- Final signed remainder. -/
def FDivV6.finalRem (f : Format) (a b : BitVec f.width) : Int :=
  (FDivV6.nrResult f a b).1

/-- Encoded fractional quotient digits `q1..q(mBits+2)`. -/
def FDivV6.digitX (f : Format) (a b : BitVec f.width) : Nat :=
  (FDivV6.nrResult f a b).2

/-- Signed-digit value of the fractional quotient, as a natural number
under the accepted operand range. -/
def FDivV6.qSigned (f : Format) (a b : BitVec f.width) : Nat :=
  2 * FDivV6.digitX f a b + 1 - 2 ^ FDivV6.digitCount f

/-- Final borrow correction: the two's-complement sign bit of the last
remainder. -/
def FDivV6.borrow (f : Format) (a b : BitVec f.width) : Nat :=
  if FDivV6.finalRem f a b < 0 then 1 else 0

/-- The ordinary quotient word `q0..q(mBits+2)`. -/
def FDivV6.wordNat (f : Format) (a b : BitVec f.width) : Nat :=
  FDivV6.q0 f a b * 2 ^ FDivV6.digitCount f
    + (FDivV6.qSigned f a b - FDivV6.borrow f a b)

/-- The `(mBits+3)`-bit quotient word. -/
def FDivV6.word (f : Format) (a b : BitVec f.width) :
    BitVec (f.mBits + 3) :=
  BitVec.ofNat (f.mBits + 3) (FDivV6.wordNat f a b)

/-- Whether the final remainder is nonzero after the final borrow
correction. -/
def FDivV6.remainderNonZero (f : Format) (a b : BitVec f.width) : Bool :=
  decide (FDivV6.finalRem f a b ≠ 0)
    && decide (FDivV6.finalRem f a b ≠ -(FDivV3.manActual f b : Int))

/-- The high quotient bit `q0`. -/
def FDivV6.msb (f : Format) (a b : BitVec f.width) : Bool :=
  (FDivV6.word f a b).getLsbD (f.mBits + 2)

/-- The truncated normalized mantissa field after step 3. -/
def FDivV6.step3Man (f : Format) (a b : BitVec f.width) : BitVec f.mBits :=
  let q := FDivV6.word f a b
  if q.getLsbD (f.mBits + 2)
    then q.extractLsb' 2 f.mBits
    else q.extractLsb' 1 f.mBits

/-- The normalized significand with its leading one. -/
def FDivV6.normalizedQ (f : Format) (a b : BitVec f.width) : Nat :=
  2 ^ f.mBits + (FDivV6.step3Man f a b).toNat

/-- The normalized round bit before any subnormal shift. -/
def FDivV6.oldRoundBit (f : Format) (a b : BitVec f.width) : Bool :=
  let q := FDivV6.word f a b
  if q.getLsbD (f.mBits + 2) then q.getLsbD 1 else q.getLsbD 0

/-- The normalized sticky bit before any subnormal shift. -/
def FDivV6.oldStickyBit (f : Format) (a b : BitVec f.width) : Bool :=
  if FDivV6.msb f a b then
    (FDivV6.word f a b).getLsbD 0 || FDivV6.remainderNonZero f a b
  else
    FDivV6.remainderNonZero f a b

/-- The normalized quotient exponent before subnormal alignment. -/
def FDivV6.expAdj (f : Format) (a b : BitVec f.width) : Int :=
  let diff := FDivV3.expActual f a - FDivV3.expActual f b
  if FDivV6.msb f a b then diff else diff - 1

/-- Whether the exact quotient is below the normal range. -/
def FDivV6.outputSubnormal (f : Format) (a b : BitVec f.width) : Bool :=
  decide (FDivV6.expAdj f a b < (f.eMin : Int))

/-- Right shift used to align a subnormal result. -/
def FDivV6.rightShift (f : Format) (a b : BitVec f.width) : Nat :=
  if FDivV6.outputSubnormal f a b then
    ((f.eMin : Int) - FDivV6.expAdj f a b).toNat
  else
    0

/-- The mantissa after any subnormal alignment (step 4). -/
def FDivV6.resManAfterShift (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  if FDivV6.outputSubnormal f a b then
    BitVec.ofNat f.mBits
      (FDivV6.normalizedQ f a b / 2 ^ FDivV6.rightShift f a b)
  else
    FDivV6.step3Man f a b

/-- The round bit after subnormal alignment (step 4). -/
def FDivV6.roundBitAfterShift (f : Format) (a b : BitVec f.width) : Bool :=
  if FDivV6.outputSubnormal f a b then
    decide ((FDivV6.normalizedQ f a b
      / 2 ^ (FDivV6.rightShift f a b - 1)) % 2 = 1)
  else
    FDivV6.oldRoundBit f a b

/-- The sticky bit after subnormal alignment (step 4). -/
def FDivV6.stickyBitAfterShift (f : Format) (a b : BitVec f.width) : Bool :=
  if FDivV6.outputSubnormal f a b then
    FDivV6.oldStickyBit f a b || FDivV6.oldRoundBit f a b
      || decide (FDivV6.normalizedQ f a b
        % 2 ^ (FDivV6.rightShift f a b - 1) ≠ 0)
  else
    FDivV6.oldStickyBit f a b

/-- The adjusted exponent stored after step 4. -/
def FDivV6.expDivAdjAfterShift (f : Format) (a b : BitVec f.width) : Int :=
  if FDivV6.outputSubnormal f a b then
    -(f.bias : Int)
  else
    FDivV6.expAdj f a b

/-- The rounding increment Boolean of step 5. -/
def FDivV6.incrementOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  FDivV2.roundingLogic rm (FDivV3.resSignOf f a b)
    (FDivV6.roundBitAfterShift f a b)
    (FDivV6.stickyBitAfterShift f a b)
    ((FDivV6.resManAfterShift f a b).getLsbD 0)

/-- Carry out of the mantissa after adding the rounding increment. -/
def FDivV6.carryAfterPlusOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide ((FDivV6.resManAfterShift f a b).toNat
    + (if FDivV6.incrementOf f a b rm then 1 else 0)
    = 2 ^ f.mBits)

/-- The final mantissa field after rounding. -/
def FDivV6.resManFinalOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.mBits :=
  if FDivV6.carryAfterPlusOf f a b rm then
    BitVec.ofNat f.mBits 0
  else
    BitVec.ofNat f.mBits
      ((FDivV6.resManAfterShift f a b).toNat
        + (if FDivV6.incrementOf f a b rm then 1 else 0))

/-- The adjusted exponent after the rounding carry. -/
def FDivV6.expDivAdjAfterPlus (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Int :=
  FDivV6.expDivAdjAfterShift f a b
    + (if FDivV6.carryAfterPlusOf f a b rm then 1 else 0)

/-- The biased exponent field of the result. -/
def FDivV6.resExpOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.eBits :=
  BitVec.ofNat f.eBits
    ((FDivV6.expDivAdjAfterPlus f a b rm + (f.bias : Int)).toNat)

/-- Overflow detection for the rounded finite path. -/
def FDivV6.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide (FDivV6.expDivAdjAfterPlus f a b rm > (f.eMax : Int))

/-- Finite-nonzero result, including overflow selection. -/
def FDivV6.finiteResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  let sign := FDivV3.resSignOf f a b
  if FDivV6.overflowOf f a b rm then
    FDivV4.overflowResult f sign rm
  else
    f.pack (BitVec.ofBool sign)
      (FDivV6.resExpOf f a b rm) (FDivV6.resManFinalOf f a b rm)

/-- Tininess after rounding, from the V6 normalized state. -/
def FDivV6.tinyAfterRound (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let e := FDivV6.expAdj f a b
  let eMin := (f.eMin : Int)
  if decide (e < eMin - 1) then true
  else if decide (eMin - 1 < e) then false
  else
    if (FDivV6.step3Man f a b).toNat = 2 ^ f.mBits - 1 then
      ! FDivV2.roundingLogic rm (FDivV3.resSignOf f a b)
          (FDivV6.oldRoundBit f a b) (FDivV6.oldStickyBit f a b)
          ((FDivV6.step3Man f a b).getLsbD 0)
    else true

/-- Exception flags computed by FDivV6. -/
def FDivV6.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FDivV6.overflowOf f a b rm
  let inexact := finite && (FDivV6.roundBitAfterShift f a b
    || FDivV6.stickyBitAfterShift f a b || FDivV6.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FDivV6.outputSubnormal f a b
    | .after => FDivV6.tinyAfterRound f a b rm
  let underflow := finite && inexact && tiny
  let invalid := (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isZero b) || (f.isInf a && f.isInf b)
  let divideByZero := f.isFiniteNonzeroB a && f.isZero b
  { invalid := invalid
    divideByZero := divideByZero
    overflow := overflow
    underflow := underflow
    inexact := inexact }

/-- Model of FDivV6. -/
def FDivV6 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  (FDivV4.select f a b rm (FDivV6.finiteResult f a b rm),
    FDivV6.flags f a b rm tm)

end Fpu
