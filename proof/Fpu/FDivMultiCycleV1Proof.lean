import Fpu.FDivMultiCycleV1Spec
import Fpu.FDivV7Proof
import Fpu.FDivMultiCycleProof

/-!
# Correctness of FDivMultiCycleV1

The arithmetic result is inherited from the proven FDivV7 SRT step; the
multi-cycle protocol proof is in `FDivMultiCycleV1.lean`.
-/

namespace Fpu



namespace FDivMultiCycleV1

/-- Protocol correctness for V1. -/
theorem protocol (f : Format) (_hf : f.Valid)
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
    omega
  · rfl

end FDivMultiCycleV1

theorem FDivMultiCycleV1_correct : FDivMultiCycleV1_correct_statement := by
  unfold FDivMultiCycleV1_correct_statement
  intro f hf a b rm tm
  unfold FDivMultiCycleV1 FDivMultiCycleV1.spec
  exact FDivV7_correct f hf a b rm tm

end Fpu
