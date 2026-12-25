import Fpu.FDiv.Impl.FDivMultiCycleV1

/-!
# FDivMultiCycleV2 model

V2 executes two radix-2 SRT digit steps per iteration cycle.  For formats with
an odd number of fractional quotient digits, the final cycle performs only the
first step, so the total generated precision is exactly `mBits + 2` bits.
-/

namespace Fpu

namespace FDivMultiCycleV2

/-- Total number of fractional quotient digits. -/
def totalDigits (f : Format) : Nat := f.mBits + 2

/-- V2 performs two radix-2 SRT digits per full iteration cycle. -/
def bitsPerCycle (_f : Format) : Nat := 2

/-- Whether the final cycle performs just one step. -/
def oddDigits (f : Format) : Bool := totalDigits f % 2 == 1

/-- V2 iteration cycle count. -/
def iterCycles (f : Format) : Nat := (totalDigits f + 1) / 2

/-- V2 always generates exactly the required precision. -/
def generatedDigits (f : Format) : Nat := totalDigits f

/-- Extra quotient digits beyond the required precision. -/
def extraDigits (f : Format) : Nat := generatedDigits f - totalDigits f

/-- One radix-2 SRT step updating the signed-digit accumulator. -/
def srt1Step (B u : Nat) (r S : Int) : Int × Int :=
  let st := FDivV7.srtStep B u r
  (st.1, 2 * S + st.2)

/-- Two radix-2 SRT steps (one full two-digit cycle). -/
def srt2Step (B u : Nat) (r S : Int) : Int × Int :=
  let a := srt1Step B u r S
  srt1Step B u a.1 a.2

/-- V2 cycle loop: two steps per cycle, with only one step on the final cycle
when the total digit count is odd. -/
def srt2Cycles (B u : Nat) : Nat → Bool → Int → Int → Int × Int
  | 0, _, r, S => (r, S)
  | k + 1, true, r, S =>
      if k = 0 then
        srt1Step B u r S
      else
        let a := srt2Step B u r S
        srt2Cycles B u k true a.1 a.2
  | k + 1, false, r, S =>
      let a := srt2Step B u r S
      srt2Cycles B u k false a.1 a.2

/-- V2 SRT result with the hardware cycle schedule. -/
def srtResult (f : Format) (a b : BitVec f.width) : Int × Int :=
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  srt2Cycles B (FDivV7.u f) (iterCycles f) (oddDigits f)
    ((A : Int) - (B : Int)) 1

/-- Final SRT residual. -/
def finalRem (f : Format) (a b : BitVec f.width) : Int :=
  (srtResult f a b).1

/-- Signed digit word including the peeled leading digit. -/
def signedWord (f : Format) (a b : BitVec f.width) : Int :=
  (srtResult f a b).2

/-- One radix-2 hardware step on the carry-save state. -/
def hwStep (f : Format) (B sum carry pos neg : Nat) :
    Nat × Nat × Nat × Nat :=
  FDivV7.r2Step f B sum carry pos neg

/-- Two radix-2 hardware steps. -/
def hwTwoStep (f : Format) (B : Nat)
    (st : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let st1 := hwStep f B st.1 st.2.1 st.2.2.1 st.2.2.2
  hwStep f B st1.1 st1.2.1 st1.2.2.1 st1.2.2.2

/-- V2 hardware cycle loop: two steps per cycle, with one step on the final
cycle for odd digit counts. -/
def hwLoop (f : Format) (B : Nat) :
    Nat → Bool → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, _, st => st
  | k + 1, true, st =>
      if k = 0 then hwStep f B st.1 st.2.1 st.2.2.1 st.2.2.2
      else hwLoop f B k true (hwTwoStep f B st)
  | k + 1, false, st =>
      hwLoop f B k false (hwTwoStep f B st)

/-- Result of the V2 hardware SRT cycle schedule. -/
def hwResult (f : Format) (a b : BitVec f.width) :
    Nat × Nat × Nat × Nat :=
  hwLoop f (FDivV3.manActual f b) (iterCycles f) (oddDigits f)
    (FDivV7.initSum f a b, FDivV7.initCarry f a b, 1, 0)

/-- Final signed residual of the V2 hardware loop. -/
def hwFinalResidual (f : Format) (a b : BitVec f.width) : Int :=
  let st := hwResult f a b
  FDivV7.hwFinalResidual f st.1 st.2.1

/-- Corrected remainder-nonzero flag for the V2 hardware loop. -/
def hwRemainderNonZero (f : Format) (a b : BitVec f.width) : Bool :=
  let r := hwFinalResidual f a b
  decide (r ≠ 0) && decide (r ≠ -(FDivV3.manActual f b : Int))

/-- Ordinary quotient word after the V2 hardware loop. -/
def hwWordNat (f : Format) (a b : BitVec f.width) : Nat :=
  let st := hwResult f a b
  let r := FDivV7.hwFinalResidual f st.1 st.2.1
  Int.toNat ((st.2.2.1 : Int) - (st.2.2.2 : Int)
    - (if r < 0 then (1 : Int) else 0))

/-- Ordinary quotient word after borrow correction. -/
def srtWord (f : Format) (a b : BitVec f.width) : Nat :=
  hwWordNat f a b

/-- Corrected remainder-nonzero flag. -/
def srtRemainderNonZero (f : Format) (a b : BitVec f.width) : Bool :=
  hwRemainderNonZero f a b

/-- V2 quotient state for the shared finalization path. -/
def quotientState (f : Format) (a b : BitVec f.width) :
    FDivMultiCycleV1.QuotientState f :=
  FDivMultiCycleV1.stateFromWord f (srtWord f a b) (srtRemainderNonZero f a b)

/-- V2 arithmetic computation. -/
def compute (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivMultiCycleV1.finalize f a b rm tm (quotientState f a b)

/-- Start a division request from the reset state. -/
def start (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : FDivMultiCycleMachine f :=
  FDivMultiCycle.accept f (FDivMultiCycle.reset f)
    (compute f a b rm tm)

end FDivMultiCycleV2

/-- V2 arithmetic result. -/
def FDivMultiCycleV2 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivMultiCycleV2.compute f a b rm tm

end Fpu
