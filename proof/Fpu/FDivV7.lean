import Fpu.FDivV6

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

/-- Model of FDivV7.  Steps 3-6 are textually identical to FDivV6, so the
result and flags are those of FDivV6; the V7 SRT step-2 word is proved equal
to the restoring quotient word in `FDivV7Proof`. -/
def FDivV7 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  FDivV6 f a b rm tm

end Fpu
