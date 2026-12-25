import Fpu.FDivV7
import Fpu.FDivMultiCycle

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

/-- V2 arithmetic computation. -/
def compute (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivV7 f a b rm tm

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
