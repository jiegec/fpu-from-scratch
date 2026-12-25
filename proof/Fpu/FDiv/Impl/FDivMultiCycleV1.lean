import Fpu.FDiv.Impl.FDivV7
import Fpu.FDiv.Impl.FDivMultiCycle

/-!
# FDivMultiCycleV1 model

The multi-cycle divider is modelled as a three-state controller:

* `input` accepts one request,
* `iterate` runs a fixed number of quotient-iteration cycles,
* `output` presents one valid response.

The arithmetic result is the same externally visible result as `FDivV7`
(whose SRT step was proved equivalent to the restoring quotient word in
`FDivV7Proof`).  The state machine below models the handshake, cycle count and
the single-cycle valid response.
-/

namespace Fpu

namespace FDivMultiCycleV1

/-- Bit extraction from a natural-number quotient word. -/
def qBit (q i : Nat) : Bool := decide (2 ^ i ≤ q % 2 ^ (i + 1))

/-- Extraction of `len` bits starting at bit `low`. -/
def qBits (q low len : Nat) : Nat := (q / 2 ^ low) % 2 ^ len

/-- The quotient bits needed by the shared normalization/rounding path. -/
structure QuotientState (f : Format) where
  msb : Bool
  step3Man : BitVec f.mBits
  oldRoundBit : Bool
  oldStickyBit : Bool

/-- Build the normalization/rounding state from an extended quotient word
with `nGen` fractional digits and a corrected-remainder-nonzero flag. -/
def stateFromExtended (f : Format) (q nGen : Nat) (remNZ : Bool) :
    QuotientState f :=
  let msb := qBit q nGen
  let manLow := if msb then nGen - f.mBits else nGen - f.mBits - 1
  let roundPos := if msb then nGen - f.mBits - 1 else nGen - f.mBits - 2
  let stickyMask := if msb then nGen - f.mBits - 1 else nGen - f.mBits - 2
  { msb := msb
    step3Man := BitVec.ofNat f.mBits (qBits q manLow f.mBits)
    oldRoundBit := qBit q roundPos
    oldStickyBit := decide (q % 2 ^ stickyMask ≠ 0) || remNZ }

/-- The standard-precision state has `mBits + 2` fractional quotient bits. -/
def stateFromWord (f : Format) (q : Nat) (remNZ : Bool) : QuotientState f :=
  let word := BitVec.ofNat (f.mBits + 3) q
  let msb := word.getLsbD (f.mBits + 2)
  { msb := msb
    step3Man :=
      if msb then word.extractLsb' 2 f.mBits
      else word.extractLsb' 1 f.mBits
    oldRoundBit := if msb then word.getLsbD 1 else word.getLsbD 0
    oldStickyBit :=
      if msb then word.getLsbD 0 || remNZ else remNZ }

/-- Normalized significand with its leading one. -/
def normalizedQ (f : Format) (s : QuotientState f) : Nat :=
  2 ^ f.mBits + s.step3Man.toNat

/-- Normalized quotient exponent before subnormal alignment. -/
def expAdj (f : Format) (a b : BitVec f.width) (s : QuotientState f) : Int :=
  let diff := FDivV3.expActual f a - FDivV3.expActual f b
  if s.msb then diff else diff - 1

/-- Whether the exact quotient is below the normal range. -/
def outputSubnormal (f : Format) (a b : BitVec f.width)
    (s : QuotientState f) : Bool :=
  decide (expAdj f a b s < (f.eMin : Int))

/-- Right shift used to align a subnormal result. -/
def rightShift (f : Format) (a b : BitVec f.width)
    (s : QuotientState f) : Nat :=
  if outputSubnormal f a b s then
    ((f.eMin : Int) - expAdj f a b s).toNat
  else
    0

/-- Mantissa after subnormal alignment. -/
def resManAfterShift (f : Format) (a b : BitVec f.width)
    (s : QuotientState f) : BitVec f.mBits :=
  if outputSubnormal f a b s then
    BitVec.ofNat f.mBits
      (normalizedQ f s / 2 ^ rightShift f a b s)
  else
    s.step3Man

/-- Round bit after subnormal alignment. -/
def roundBitAfterShift (f : Format) (a b : BitVec f.width)
    (s : QuotientState f) : Bool :=
  if outputSubnormal f a b s then
    decide ((normalizedQ f s / 2 ^ (rightShift f a b s - 1)) % 2 = 1)
  else
    s.oldRoundBit

/-- Sticky bit after subnormal alignment. -/
def stickyBitAfterShift (f : Format) (a b : BitVec f.width)
    (s : QuotientState f) : Bool :=
  if outputSubnormal f a b s then
    s.oldStickyBit || s.oldRoundBit
      || decide (normalizedQ f s % 2 ^ (rightShift f a b s - 1) ≠ 0)
  else
    s.oldStickyBit

/-- Adjusted exponent after subnormal alignment. -/
def expDivAdjAfterShift (f : Format) (a b : BitVec f.width)
    (s : QuotientState f) : Int :=
  if outputSubnormal f a b s then
    -(f.bias : Int)
  else
    expAdj f a b s

/-- Rounding increment. -/
def incrementOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (s : QuotientState f) : Bool :=
  FDivV2.roundingLogic rm (FDivV3.resSignOf f a b)
    (roundBitAfterShift f a b s)
    (stickyBitAfterShift f a b s)
    ((resManAfterShift f a b s).getLsbD 0)

/-- Carry out of the mantissa after adding the rounding increment. -/
def carryAfterPlusOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (s : QuotientState f) : Bool :=
  decide ((resManAfterShift f a b s).toNat
    + (if incrementOf f a b rm s then 1 else 0)
    = 2 ^ f.mBits)

/-- Final mantissa field after rounding. -/
def resManFinalOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (s : QuotientState f) : BitVec f.mBits :=
  if carryAfterPlusOf f a b rm s then
    BitVec.ofNat f.mBits 0
  else
    BitVec.ofNat f.mBits
      ((resManAfterShift f a b s).toNat
        + (if incrementOf f a b rm s then 1 else 0))

/-- Adjusted exponent after the rounding carry. -/
def expDivAdjAfterPlus (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (s : QuotientState f) : Int :=
  expDivAdjAfterShift f a b s
    + (if carryAfterPlusOf f a b rm s then 1 else 0)

/-- Biased exponent field of the result. -/
def resExpOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (s : QuotientState f) : BitVec f.eBits :=
  BitVec.ofNat f.eBits
    ((expDivAdjAfterPlus f a b rm s + (f.bias : Int)).toNat)

/-- Overflow detection for the rounded finite path. -/
def overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (s : QuotientState f) : Bool :=
  decide (expDivAdjAfterPlus f a b rm s > (f.eMax : Int))

/-- Finite-nonzero result, including overflow selection. -/
def finiteResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (s : QuotientState f) : BitVec f.width :=
  let sign := FDivV3.resSignOf f a b
  if overflowOf f a b rm s then
    FDivV4.overflowResult f sign rm
  else
    f.pack (BitVec.ofBool sign)
      (resExpOf f a b rm s) (resManFinalOf f a b rm s)

/-- Tininess after rounding from the quotient state. -/
def tinyAfterRound (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (s : QuotientState f) : Bool :=
  let e := expAdj f a b s
  let eMin := (f.eMin : Int)
  if decide (e < eMin - 1) then true
  else if decide (eMin - 1 < e) then false
  else
    if s.step3Man.toNat = 2 ^ f.mBits - 1 then
      ! FDivV2.roundingLogic rm (FDivV3.resSignOf f a b)
          s.oldRoundBit s.oldStickyBit (s.step3Man.getLsbD 0)
    else true

/-- Exception flags from the quotient state. -/
def flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) (s : QuotientState f) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && overflowOf f a b rm s
  let inexact := finite && (roundBitAfterShift f a b s
    || stickyBitAfterShift f a b s || overflowOf f a b rm s)
  let tiny :=
    match tm with
    | .before => outputSubnormal f a b s
    | .after => tinyAfterRound f a b rm s
  let underflow := finite && inexact && tiny
  let invalid := (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isZero b) || (f.isInf a && f.isInf b)
  let divideByZero := f.isFiniteNonzeroB a && f.isZero b
  { invalid := invalid
    divideByZero := divideByZero
    overflow := overflow
    underflow := underflow
    inexact := inexact }

/-- Final result computed from a quotient state. -/
def finalize (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) (s : QuotientState f) : BitVec f.width × Flags :=
  (FDivV4.select f a b rm (finiteResult f a b rm s), flags f a b rm tm s)

end FDivMultiCycleV1

namespace FDivMultiCycleV1

/-- Total number of fractional quotient digits. -/
def totalDigits (f : Format) : Nat := f.mBits + 2

/-- V1 performs one radix-2 SRT digit per iteration cycle. -/
def bitsPerCycle (_f : Format) : Nat := 1

/-- V1 iteration cycle count. -/
def iterCycles (f : Format) : Nat := totalDigits f

/-- Number of quotient digits generated by V1. -/
def generatedDigits (f : Format) : Nat := bitsPerCycle f * iterCycles f

/-- Extra quotient digits beyond the required precision. -/
def extraDigits (f : Format) : Nat := generatedDigits f - totalDigits f

/-- V1 SRT final quotient word. -/
def srtWord (f : Format) (a b : BitVec f.width) : Nat :=
  FDivV7.hwWordNat f a b

/-- V1 SRT final remainder-nonzero flag. -/
def srtRemainderNonZero (f : Format) (a b : BitVec f.width) : Bool :=
  FDivV7.hwRemainderNonZero f a b

/-- V1 quotient state fed to the shared normalization/rounding path. -/
def quotientState (f : Format) (a b : BitVec f.width) : QuotientState f :=
  stateFromWord f (srtWord f a b) (srtRemainderNonZero f a b)

/-- V1 arithmetic computation. -/
def compute (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  finalize f a b rm tm (quotientState f a b)

/-- Start a division request from the reset state. -/
def start (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : FDivMultiCycleMachine f :=
  FDivMultiCycle.accept f (FDivMultiCycle.reset f)
    (compute f a b rm tm)

end FDivMultiCycleV1


/-- V1 arithmetic result. -/
def FDivMultiCycleV1 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivMultiCycleV1.compute f a b rm tm

end Fpu
