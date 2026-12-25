import Fpu.FDiv.Spec.FDivMultiCycleV2Spec
import Fpu.FDiv.Proof.FDivV7Proof
import Fpu.FDiv.Proof.FDivMultiCycleProof
import Fpu.FDiv.Proof.FDivMultiCycleV1Proof

/-!
FDivMultiCycleV2 executes two radix-2 SRT digit steps per cycle, with a
single final step when the digit count is odd.  The proof identifies this
schedule with the ordinary radix-2 SRT loop, relates the hardware loop to the
reference loop, and reduces the V2 result and flags to the already verified
FDivV1/FDivV7 implementation.
-/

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

namespace FDivMultiCycleV2

def r2StepT (f : Format) (B : Nat) (st : Nat × Nat × Nat × Nat) :=
  FDivV7.r2Step f B st.1 st.2.1 st.2.2.1 st.2.2.2

theorem r2Loop_two (f : Format) (B n : Nat)
    (st : Nat × Nat × Nat × Nat) :
    FDivV7.r2Loop f B (n + 2) st =
      FDivV7.r2Loop f B n (r2StepT f B (r2StepT f B st)) := by
  dsimp [FDivV7.r2Loop, r2StepT]

theorem hwLoop_false (f : Format) (B : Nat) :
    ∀ (k : Nat) (st : Nat × Nat × Nat × Nat),
      hwLoop f B k false st = FDivV7.r2Loop f B (2 * k) st := by
  intro k
  induction k with
  | zero => intro st; rfl
  | succ k ih =>
      intro st
      dsimp [hwLoop]
      rw [ih]
      have hk : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hk, r2Loop_two]
      rfl

theorem hwLoop_true (f : Format) (B : Nat) :
    ∀ (k : Nat) (st : Nat × Nat × Nat × Nat),
      hwLoop f B k true st = FDivV7.r2Loop f B (2 * k - 1) st := by
  intro k
  induction k with
  | zero => intro st; rfl
  | succ k ih =>
      intro st
      by_cases hk : k = 0
      · subst hk
        dsimp [hwLoop, FDivV7.r2Loop]
        rfl
      · have hkne : k ≠ 0 := hk
        dsimp [hwLoop]
        simp [hkne]
        rw [ih]
        have hkidx : 2 * (k + 1) - 1 = 2 + (2 * k - 1) := by omega
        rw [hkidx]
        dsimp [hwTwoStep, hwStep]
        change FDivV7.r2Loop f B (2 * k - 1) (r2StepT f B (r2StepT f B st)) =
          FDivV7.r2Loop f B (2 + (2 * k - 1)) st
        rw [← r2Loop_two f B (2 * k - 1) st]
        congr 1
        omega

theorem hwResult_eq_r2Result (f : Format) (a b : BitVec f.width) :
    hwResult f a b = FDivV7.r2Result f a b := by
  let N := totalDigits f
  have hdm := Nat.div_add_mod N 2
  have hmodlt := Nat.mod_lt N (by omega : 0 < 2)
  by_cases hpar : N % 2 = 1
  · have hodd : oddDigits f = true := by
      dsimp [oddDigits]
      have hpar' : totalDigits f % 2 = 1 := by simpa [N] using hpar
      simp [hpar']
    have hiter : iterCycles f = N / 2 + 1 := by
      unfold iterCycles
      apply Nat.div_eq_of_lt_le <;> omega
    unfold hwResult
    rw [hodd, hiter, hwLoop_true]
    have hN : 2 * (N / 2 + 1) - 1 = N := by omega
    change FDivV7.r2Loop f (FDivV3.manActual f b) (2 * (N / 2 + 1) - 1)
        (FDivV7.initSum f a b, FDivV7.initCarry f a b, 1, 0) =
      FDivV7.r2Loop f (FDivV3.manActual f b) (FDivV7.digitCount f)
        (FDivV7.initSum f a b, FDivV7.initCarry f a b, 1, 0)
    rw [hN]
    simp [FDivV7.digitCount, N, totalDigits]
  · have hpar0 : N % 2 = 0 := by omega
    have hodd : oddDigits f = false := by
      dsimp [oddDigits]
      have hpar0' : totalDigits f % 2 = 0 := by simpa [N] using hpar0
      simp [hpar0']
    have hiter : iterCycles f = N / 2 := by
      unfold iterCycles
      apply Nat.div_eq_of_lt_le <;> omega
    unfold hwResult
    rw [hodd, hiter, hwLoop_false]
    change FDivV7.r2Loop f (FDivV3.manActual f b) (2 * (N / 2))
        (FDivV7.initSum f a b, FDivV7.initCarry f a b, 1, 0) =
      FDivV7.r2Loop f (FDivV3.manActual f b) (FDivV7.digitCount f)
        (FDivV7.initSum f a b, FDivV7.initCarry f a b, 1, 0)
    have hN : 2 * (N / 2) = N := by omega
    rw [hN]
    simp [FDivV7.digitCount, N, totalDigits]

theorem hwWordNat_eq_v7 (f : Format) (a b : BitVec f.width) :
    hwWordNat f a b = FDivV7.hwWordNat f a b := by
  dsimp [hwWordNat, FDivV7.hwWordNat]
  rw [hwResult_eq_r2Result]

theorem hwFinalResidual_eq_v7 (f : Format) (a b : BitVec f.width) :
    hwFinalResidual f a b = FDivV7.hwFinalResidual f
      (FDivV7.r2Result f a b).1 (FDivV7.r2Result f a b).2.1 := by
  dsimp [hwFinalResidual]
  rw [hwResult_eq_r2Result]

theorem hwRemainderNonZero_eq_v7 (f : Format) (a b : BitVec f.width) :
    hwRemainderNonZero f a b = FDivV7.hwRemainderNonZero f a b := by
  dsimp [hwRemainderNonZero, FDivV7.hwRemainderNonZero]
  rw [hwFinalResidual_eq_v7]

end FDivMultiCycleV2

/-- V2 arithmetic computation agrees with V1's hardware SRT output. -/
theorem compute_eq_v1 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) :
    FDivMultiCycleV2.compute f a b rm tm
      = FDivMultiCycleV1.compute f a b rm tm := by
  unfold FDivMultiCycleV2.compute FDivMultiCycleV1.compute
  unfold FDivMultiCycleV2.quotientState FDivMultiCycleV1.quotientState
  unfold FDivMultiCycleV2.srtWord FDivMultiCycleV1.srtWord
  unfold FDivMultiCycleV2.srtRemainderNonZero FDivMultiCycleV1.srtRemainderNonZero
  rw [FDivMultiCycleV2.hwWordNat_eq_v7]
  rw [FDivMultiCycleV2.hwRemainderNonZero_eq_v7]

end FDivMultiCycleV2

theorem FDivMultiCycleV2_correct : FDivMultiCycleV2_correct_statement := by
  unfold FDivMultiCycleV2_correct_statement
  intro f hf a b rm tm
  unfold FDivMultiCycleV2 FDivMultiCycleV2.spec
  rw [FDivMultiCycleV2.compute_eq_v1 f a b rm tm]
  rw [FDivMultiCycleV1.compute_eq_v6 f hf a b rm tm]
  exact FDivV6_correct f hf a b rm tm

end Fpu
