import Fpu.FDiv.Impl.FDivMultiCycle

/-!
# Common multi-cycle protocol proof

Generic proof of the shared three-state controller: reaching the output state
after a fixed number of iteration cycles and presenting exactly one valid
response.
-/

namespace Fpu

namespace FDivMultiCycle

theorem iterateStep_result (f : Format) (last : Nat)
    (m : FDivMultiCycleMachine f) :
    (iterateStep f last m).result = m.result := by
  unfold iterateStep
  by_cases hs : m.state = .iterate
  · simp [hs]
    by_cases hi : m.iter = last <;> simp [hi]
  · simp [hs]

theorem iterateN_result (f : Format) (last : Nat) :
    ∀ (n : Nat) (m : FDivMultiCycleMachine f),
      (iterateN f last n m).result = m.result := by
  intro n
  induction n with
  | zero => intro m; rfl
  | succ n ih =>
      intro m
      simp only [iterateN]
      rw [ih, iterateStep_result]

/-- Starting at iteration zero, `last + 1` iteration cycles reach the output
state. -/
theorem iterateN_to_output (f : Format) :
    ∀ (n : Nat) (last : Nat) (m : FDivMultiCycleMachine f),
      m.state = .iterate → m.iter ≤ last → m.iter + n = last + 1 →
      (iterateN f last n m).state = .output := by
  intro n
  induction n with
  | zero =>
      intro last m hstate hle hiter
      omega
  | succ n ih =>
      intro last m hstate hle hiter
      by_cases hlast : m.iter = last
      · have hn : n = 0 := by omega
        subst hn
        simp [iterateN, iterateStep, hstate, hlast]
      · have hlt : m.iter < last := by omega
        have hstate' : (iterateStep f last m).state = .iterate := by
          simp [iterateStep, hstate, hlast]
        have hiter' : (iterateStep f last m).iter = m.iter + 1 := by
          simp [iterateStep, hstate, hlast]
        simp only [iterateN]
        apply ih last _ hstate'
        · rw [hiter']; omega
        · rw [hiter']; omega

/-- The generic controller proof for a version with `cycles` iteration cycles. -/
theorem correct_after_cycles (f : Format) (cycles last : Nat)
    (res : BitVec f.width × Flags)
    (hcycles : 0 < cycles) (hlast : last = cycles - 1) :
    let m := accept f (reset f) res
    let out := iterateN f last cycles m
    ready f (reset f) = true
      ∧ ready f m = false
      ∧ m.state = .iterate
      ∧ m.iter = 0
      ∧ m.result = some res
      ∧ out.state = .output
      ∧ valid f out = true
      ∧ response f out = some res
      ∧ (let m' := leaveOutput f out;
          m'.state = .input ∧ ready f m' = true
            ∧ valid f m' = false ∧ response f m' = none) := by
  intro m out
  have hreset : ready f (reset f) = true := by simp [ready, reset]
  have hact : m.state = .iterate := by
    simp [m, accept, reset]
  have hready : ready f m = false := by
    simp [m, accept, ready, reset]
  have hiter : m.iter = 0 := by simp [m, accept, reset]
  have hres : m.result = some res := by simp [m, accept, reset]
  have hout : out.state = .output := by
    apply iterateN_to_output f cycles last m hact
    · rw [hiter, hlast]
      omega
    · rw [hiter, hlast]
      omega
  have hvalid : valid f out = true := by simp [valid, hout]
  have houtres : out.result = some res := by
    rw [iterateN_result]
    exact hres
  have hresponse : response f out = some res := by
    simp [response, hout, houtres]
  have hleave : let m' := leaveOutput f out;
      m'.state = .input ∧ ready f m' = true
        ∧ valid f m' = false ∧ response f m' = none := by
    simp [leaveOutput, hout, ready, valid, response]
  exact ⟨hreset, hready, hact, hiter, hres, hout, hvalid, hresponse, hleave⟩

end FDivMultiCycle

end Fpu
