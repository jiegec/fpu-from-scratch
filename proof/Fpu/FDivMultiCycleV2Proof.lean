import Fpu.FDivMultiCycleV2Spec
import Fpu.FDivV7Proof
import Fpu.FDivMultiCycleProof

namespace Fpu

namespace FDivMultiCycleV2

/-- Protocol correctness for V2. -/
theorem protocol (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    let m := start f a b rm tm
    let out := FDivMultiCycle.iterateN f (iterCycles f - 1)
      (iterCycles f) m
    FDivMultiCycle.ready f (FDivMultiCycle.reset f) = true
      ∧ FDivMultiCycle.ready f m = false
      ∧ m.state = .iterate
      ∧ m.iter = 0
      ∧ m.result = some (compute f a b rm tm)
      ∧ out.state = .output
      ∧ FDivMultiCycle.valid f out = true
      ∧ FDivMultiCycle.response f out = some (compute f a b rm tm)
      ∧ (let m' := FDivMultiCycle.leaveOutput f out;
          m'.state = .input ∧ FDivMultiCycle.ready f m' = true
            ∧ FDivMultiCycle.valid f m' = false
            ∧ FDivMultiCycle.response f m' = none) := by
  apply FDivMultiCycle.correct_after_cycles f (iterCycles f) (iterCycles f - 1)
    (compute f a b rm tm)
  · unfold iterCycles totalDigits
    have hm : 1 ≤ f.mBits := hf.2
    omega
  · rfl

end FDivMultiCycleV2

theorem FDivMultiCycleV2_correct : FDivMultiCycleV2_correct_statement := by
  unfold FDivMultiCycleV2_correct_statement
  intro f hf a b rm tm
  unfold FDivMultiCycleV2 FDivMultiCycleV2.spec
  exact FDivV7_correct f hf a b rm tm

end Fpu
