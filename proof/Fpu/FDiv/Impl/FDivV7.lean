import Fpu.FDiv.Impl.FDivV6

/-!
# FDivV7 algorithm model

FDivV7 uses radix-2 SRT division with quotient digits `{-1, 0, +1}`.  The
first digit `q0 = +1` is peeled and the remaining `mBits + 2` fractional
digits are selected from a redundant residual kept in `[-B, B)`.

The SRT digit choice is modelled with the same conservative thresholds as the
RTL: `+1` for residuals at or above `u = 2^(mBits-1)`, `-1` below `-u`, and
`0` in between.  This keeps every residual in `[-B, B)` and leaves the final
ordinary quotient and remainder-nonzero status independent of the redundant
digit choices.  All stages after step 2 are identical to FDivV6.
-/

namespace Fpu

/-- SRT radix-2 digit selection and residual update. -/
def FDivV7.srtStep (B u : Nat) (r : Int) : Int × Int :=
  if (u : Int) ≤ r then
    (2 * r - (B : Int), 1)
  else if r < -(u : Int) then
    (2 * r + (B : Int), -1)
  else
    (2 * r, 0)

/-- `n` SRT fractional digit iterations.  The accumulator starts at the
peeled digit `q0 = 1` and appends one signed digit per step. -/
def FDivV7.srtLoop (B u : Nat) : Nat → Int → Int → Int × Int
  | 0, r, s => (r, s)
  | n + 1, r, s =>
      let st := FDivV7.srtStep B u r
      FDivV7.srtLoop B u n st.1 (2 * s + st.2)

/-- Number of fractional quotient digits. -/
def FDivV7.digitCount (f : Format) : Nat := f.mBits + 2

/-- SRT residual threshold. -/
def FDivV7.u (f : Format) : Nat := 2 ^ (f.mBits - 1)

/-- Final residual and signed digit word. -/
def FDivV7.srtResult (f : Format) (a b : BitVec f.width) : Int × Int :=
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  FDivV7.srtLoop B (FDivV7.u f) (FDivV7.digitCount f)
    ((A : Int) - (B : Int)) 1

/-- Final SRT residual. -/
def FDivV7.finalRem (f : Format) (a b : BitVec f.width) : Int :=
  (FDivV7.srtResult f a b).1

/-- Signed digit word including the peeled leading `+1` digit. -/
def FDivV7.signedWord (f : Format) (a b : BitVec f.width) : Int :=
  (FDivV7.srtResult f a b).2

/-- The ordinary quotient word after the final borrow correction. -/
def FDivV7.wordNat (f : Format) (a b : BitVec f.width) : Nat :=
  Int.toNat (FDivV7.signedWord f a b
    - (if FDivV7.finalRem f a b < 0 then (1 : Int) else 0))

/-- The `(mBits+3)`-bit quotient word. -/
def FDivV7.word (f : Format) (a b : BitVec f.width) :
    BitVec (f.mBits + 3) :=
  BitVec.ofNat (f.mBits + 3) (FDivV7.wordNat f a b)

/-- Whether the final residual is nonzero after the final borrow
correction. -/
def FDivV7.remainderNonZero (f : Format) (a b : BitVec f.width) : Bool :=
  decide (FDivV7.finalRem f a b ≠ 0)
    && decide (FDivV7.finalRem f a b ≠ -(FDivV3.manActual f b : Int))

/-- 3:2 carry-save adder sum output. -/
def FDivV7.csaSum (a b c : Nat) : Nat := a ^^^ b ^^^ c

/-- 3:2 carry-save adder majority-carry output. -/
def FDivV7.csaCarry (a b c : Nat) : Nat :=
  (a &&& b) ||| (a &&& c) ||| (b &&& c)

/-- Signed interpretation of the low four bits of an estimate. -/
def FDivV7.signed4 (raw : Nat) : Int :=
  if raw < 8 then (raw : Int) else (raw : Int) - 16

/-- Cheap high-bit radix-2 SRT estimate from the sum and carry registers. -/
def FDivV7.estimate (f : Format) (sum carry : Nat) : Int :=
  let u := FDivV7.u f
  FDivV7.signed4 (((sum / u) % 16 + ((2 * carry) / u) % 16) % 16)

/-- Radix-2 digit selected from the high-bit estimate. -/
def FDivV7.digitFromEstimate (e : Int) : Int :=
  if 0 ≤ e then 1 else if e < -1 then -1 else 0

/-- Width of the carry-save sum register. -/
def FDivV7.csaWidth (f : Format) : Nat := f.mBits + 3

/-- Two's-complement interpretation of the low `w` bits of `x`. -/
def FDivV7.signedBits (w x : Nat) : Int :=
  let r := x % 2 ^ w
  if r < 2 ^ (w - 1) then (r : Int) else (r : Int) - 2 ^ w

/-- Initial carry-save residual `A - B = A + ~B + 1`. -/
def FDivV7.initSum (f : Format) (a b : BitVec f.width) : Nat :=
  let W := FDivV7.csaWidth f
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  FDivV7.csaSum A (2 ^ W - 1 - B) 1

/-- Initial stored carry register (low `W-1` bits). -/
def FDivV7.initCarry (f : Format) (a b : BitVec f.width) : Nat :=
  let W := FDivV7.csaWidth f
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  FDivV7.csaCarry A (2 ^ W - 1 - B) 1 % 2 ^ (W - 1)

/-- Shifted sum operand `2 * (sum mod 2^(W-1))`. -/
def FDivV7.sumShift (f : Format) (sum : Nat) : Nat :=
  2 * (sum % 2 ^ (FDivV7.csaWidth f - 1))

/-- Shifted carry operand `4 * (carry mod 2^(W-2))`. -/
def FDivV7.carryShift (f : Format) (carry : Nat) : Nat :=
  4 * (carry % 2 ^ (FDivV7.csaWidth f - 2))

/-- One CSA residual update for radix-2 SRT. -/
def FDivV7.r2Update (f : Format) (B sum carry : Nat) (q : Int) : Nat × Nat :=
  let W := FDivV7.csaWidth f
  let s := FDivV7.sumShift f sum
  let c := FDivV7.carryShift f carry
  let a := if q = 1 then s + 1 else s
  let b := if q = 1 then 2 ^ W - 1 - B else if q = -1 then B else 0
  let s' := FDivV7.csaSum a c b
  let c' := FDivV7.csaCarry a c b
  (s', c' % 2 ^ (W - 1))

/-- One radix-2 SRT cycle on the CSA sum/carry and quotient masks. -/
def FDivV7.r2Step (f : Format) (B sum carry pos neg : Nat) :
    Nat × Nat × Nat × Nat :=
  let q := FDivV7.digitFromEstimate (FDivV7.estimate f sum carry)
  let sc := FDivV7.r2Update f B sum carry q
  let pbit := if q = 1 then 1 else 0
  let nbit := if q = -1 then 1 else 0
  (sc.1, sc.2, 2 * pos + pbit, 2 * neg + nbit)

/-- Radix-2 SRT iteration loop over CSA sum/carry and quotient masks. -/
def FDivV7.r2Loop (f : Format) (B : Nat) :
    Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, st => st
  | n + 1, st =>
      let st' := FDivV7.r2Step f B st.1 st.2.1 st.2.2.1 st.2.2.2
      FDivV7.r2Loop f B n st'

/-- Final signed residual from the low `mBits+2` bits of sum + 2*carry. -/
def FDivV7.hwFinalResidual (f : Format) (sum carry : Nat) : Int :=
  let w := f.mBits + 2
  let raw := (sum % 2 ^ w + 2 * (carry % 2 ^ (w - 1))) % 2 ^ w
  FDivV7.signedBits w raw

/-- Result of the radix-2 CSA loop. -/
def FDivV7.r2Result (f : Format) (a b : BitVec f.width) :
    Nat × Nat × Nat × Nat :=
  FDivV7.r2Loop f (FDivV3.manActual f b) (FDivV7.digitCount f)
    (FDivV7.initSum f a b, FDivV7.initCarry f a b, 1, 0)

/-- Corrected remainder-nonzero flag from the final signed residual. -/
def FDivV7.hwRemainderNonZero (f : Format) (a b : BitVec f.width) : Bool :=
  let r := FDivV7.hwFinalResidual f (FDivV7.r2Result f a b).1
    (FDivV7.r2Result f a b).2.1
  decide (r ≠ 0) && decide (r ≠ -(FDivV3.manActual f b : Int))

/-- Ordinary quotient word produced by the radix-2 CSA loop. -/
def FDivV7.hwWordNat (f : Format) (a b : BitVec f.width) : Nat :=
  let st := FDivV7.r2Result f a b
  let r := FDivV7.hwFinalResidual f st.1 st.2.1
  Int.toNat ((st.2.2.1 : Int) - (st.2.2.2 : Int)
    - (if r < 0 then (1 : Int) else 0))

/-- Quotient bit vector from the actual hardware CSA/SRT word. -/
def FDivV7.hwWord (f : Format) (a b : BitVec f.width) :
    BitVec (f.mBits + 3) :=
  BitVec.ofNat (f.mBits + 3) (FDivV7.hwWordNat f a b)

def FDivV7.msb (f : Format) (a b : BitVec f.width) : Bool :=
  (FDivV7.hwWord f a b).getLsbD (f.mBits + 2)

/-- The truncated normalized mantissa field after step 3. -/
def FDivV7.step3Man (f : Format) (a b : BitVec f.width) : BitVec f.mBits :=
  let q := FDivV7.hwWord f a b
  if q.getLsbD (f.mBits + 2)
    then q.extractLsb' 2 f.mBits
    else q.extractLsb' 1 f.mBits

/-- The normalized significand with its leading one. -/
def FDivV7.normalizedQ (f : Format) (a b : BitVec f.width) : Nat :=
  2 ^ f.mBits + (FDivV7.step3Man f a b).toNat

/-- The normalized round bit before any subnormal shift. -/
def FDivV7.oldRoundBit (f : Format) (a b : BitVec f.width) : Bool :=
  let q := FDivV7.hwWord f a b
  if q.getLsbD (f.mBits + 2) then q.getLsbD 1 else q.getLsbD 0

/-- The normalized sticky bit before any subnormal shift. -/
def FDivV7.oldStickyBit (f : Format) (a b : BitVec f.width) : Bool :=
  if FDivV7.msb f a b then
    (FDivV7.hwWord f a b).getLsbD 0 || FDivV7.hwRemainderNonZero f a b
  else
    FDivV7.hwRemainderNonZero f a b

/-- The normalized quotient exponent before subnormal alignment. -/
def FDivV7.expAdj (f : Format) (a b : BitVec f.width) : Int :=
  let diff := FDivV3.expActual f a - FDivV3.expActual f b
  if FDivV7.msb f a b then diff else diff - 1

/-- Whether the exact quotient is below the normal range. -/
def FDivV7.outputSubnormal (f : Format) (a b : BitVec f.width) : Bool :=
  decide (FDivV7.expAdj f a b < (f.eMin : Int))

/-- Right shift used to align a subnormal result. -/
def FDivV7.rightShift (f : Format) (a b : BitVec f.width) : Nat :=
  if FDivV7.outputSubnormal f a b then
    ((f.eMin : Int) - FDivV7.expAdj f a b).toNat
  else
    0

/-- The mantissa after any subnormal alignment (step 4). -/
def FDivV7.resManAfterShift (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  if FDivV7.outputSubnormal f a b then
    BitVec.ofNat f.mBits
      (FDivV7.normalizedQ f a b / 2 ^ FDivV7.rightShift f a b)
  else
    FDivV7.step3Man f a b

/-- The round bit after subnormal alignment (step 4). -/
def FDivV7.roundBitAfterShift (f : Format) (a b : BitVec f.width) : Bool :=
  if FDivV7.outputSubnormal f a b then
    decide ((FDivV7.normalizedQ f a b
      / 2 ^ (FDivV7.rightShift f a b - 1)) % 2 = 1)
  else
    FDivV7.oldRoundBit f a b

/-- The sticky bit after subnormal alignment (step 4). -/
def FDivV7.stickyBitAfterShift (f : Format) (a b : BitVec f.width) : Bool :=
  if FDivV7.outputSubnormal f a b then
    FDivV7.oldStickyBit f a b || FDivV7.oldRoundBit f a b
      || decide (FDivV7.normalizedQ f a b
        % 2 ^ (FDivV7.rightShift f a b - 1) ≠ 0)
  else
    FDivV7.oldStickyBit f a b

/-- The adjusted exponent stored after step 4. -/
def FDivV7.expDivAdjAfterShift (f : Format) (a b : BitVec f.width) : Int :=
  if FDivV7.outputSubnormal f a b then
    -(f.bias : Int)
  else
    FDivV7.expAdj f a b

/-- The rounding increment Boolean of step 5. -/
def FDivV7.incrementOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  FDivV2.roundingLogic rm (FDivV3.resSignOf f a b)
    (FDivV7.roundBitAfterShift f a b)
    (FDivV7.stickyBitAfterShift f a b)
    ((FDivV7.resManAfterShift f a b).getLsbD 0)

/-- Carry out of the mantissa after adding the rounding increment. -/
def FDivV7.carryAfterPlusOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide ((FDivV7.resManAfterShift f a b).toNat
    + (if FDivV7.incrementOf f a b rm then 1 else 0)
    = 2 ^ f.mBits)

/-- The final mantissa field after rounding. -/
def FDivV7.resManFinalOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.mBits :=
  if FDivV7.carryAfterPlusOf f a b rm then
    BitVec.ofNat f.mBits 0
  else
    BitVec.ofNat f.mBits
      ((FDivV7.resManAfterShift f a b).toNat
        + (if FDivV7.incrementOf f a b rm then 1 else 0))

/-- The adjusted exponent after the rounding carry. -/
def FDivV7.expDivAdjAfterPlus (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Int :=
  FDivV7.expDivAdjAfterShift f a b
    + (if FDivV7.carryAfterPlusOf f a b rm then 1 else 0)

/-- The biased exponent field of the result. -/
def FDivV7.resExpOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.eBits :=
  BitVec.ofNat f.eBits
    ((FDivV7.expDivAdjAfterPlus f a b rm + (f.bias : Int)).toNat)

/-- Overflow detection for the rounded finite path. -/
def FDivV7.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide (FDivV7.expDivAdjAfterPlus f a b rm > (f.eMax : Int))

/-- Finite-nonzero result, including overflow selection. -/
def FDivV7.finiteResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  let sign := FDivV3.resSignOf f a b
  if FDivV7.overflowOf f a b rm then
    FDivV4.overflowResult f sign rm
  else
    f.pack (BitVec.ofBool sign)
      (FDivV7.resExpOf f a b rm) (FDivV7.resManFinalOf f a b rm)

/-- Tininess after rounding, from the V6 normalized state. -/
def FDivV7.tinyAfterRound (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let e := FDivV7.expAdj f a b
  let eMin := (f.eMin : Int)
  if decide (e < eMin - 1) then true
  else if decide (eMin - 1 < e) then false
  else
    if (FDivV7.step3Man f a b).toNat = 2 ^ f.mBits - 1 then
      ! FDivV2.roundingLogic rm (FDivV3.resSignOf f a b)
          (FDivV7.oldRoundBit f a b) (FDivV7.oldStickyBit f a b)
          ((FDivV7.step3Man f a b).getLsbD 0)
    else true

/-- Exception flags computed by FDivV7. -/
def FDivV7.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FDivV7.overflowOf f a b rm
  let inexact := finite && (FDivV7.roundBitAfterShift f a b
    || FDivV7.stickyBitAfterShift f a b || FDivV7.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FDivV7.outputSubnormal f a b
    | .after => FDivV7.tinyAfterRound f a b rm
  let underflow := finite && inexact && tiny
  let invalid := (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isZero b) || (f.isInf a && f.isInf b)
  let divideByZero := f.isFiniteNonzeroB a && f.isZero b
  { invalid := invalid
    divideByZero := divideByZero
    overflow := overflow
    underflow := underflow
    inexact := inexact }

/-- Model of FDivV7 using the actual radix-2 CSA/SRT word and remainder. -/
def FDivV7.hwModel (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  (FDivV4.select f a b rm (FDivV7.finiteResult f a b rm),
    FDivV7.flags f a b rm tm)


/-- Model of FDivV7.  The quotient and remainder status are produced by the
actual radix-2 CSA/SRT datapath; the remaining stages are shared with FDivV6. -/
def FDivV7 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  FDivV7.hwModel f a b rm tm

end Fpu
