import Fpu.FDiv.Spec.FDivMultiCycleV4Spec
import Fpu.FDiv.Proof.FDivV7Proof
import Fpu.FDiv.Proof.FDivMultiCycleProof
import Fpu.FDiv.Proof.FDivMultiCycleV3Proof
import Fpu.FDiv.Proof.FDivMultiCycleV1Proof

/-!
FDivMultiCycleV4 cascades a radix-4 SRT step with a radix-2 SRT step,
producing three quotient bits per cycle.  The proof shows that the cascaded
hardware step and loop compute the same quotient and remainder as FDivV6 and
concludes protocol and implementation correctness.
-/

namespace Fpu

namespace FDivMultiCycleV4

/-- Protocol correctness for V4. -/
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

end FDivMultiCycleV4

namespace FDivMultiCycleV4

theorem hwStep_spec (f : Format) (hf : f.Valid)
    (B S C pos neg : Nat) (P r k : Int)
    (hB2 : 2 * FDivV7.u f ≤ B)
    (hB4 : B < 4 * FDivV7.u f)
    (hB3 : 3 * B < 2 ^ FDivV7.csaWidth f)
    (hS : S < 2 ^ FDivV7.csaWidth f)
    (hC : C < 2 ^ (FDivV7.csaWidth f - 1))
    (hrep : (S : Int) + 2 * (C : Int)
      = r + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int))
    (hrlo : -((B : Nat) : Int) ≤ r) (hrhi : r < (B : Int))
    (hP : P = ((pos : Int) - (neg : Int)) * (B : Int) + r)
    (hSacc : 1 ≤ (pos : Int) - (neg : Int)) :
    let out := hwStep f B S C pos neg
    out.1 < 2 ^ FDivV7.csaWidth f ∧
      out.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
      ∃ r' k' : Int,
        -((B : Nat) : Int) ≤ r' ∧ r' < (B : Int) ∧
        (out.1 : Int) + 2 * (out.2.1 : Int)
          = r' + k' * ((2 ^ FDivV7.csaWidth f : Nat) : Int) ∧
        1 ≤ (out.2.2.1 : Int) - (out.2.2.2 : Int) ∧
        8 * P = ((out.2.2.1 : Int) - (out.2.2.2 : Int)) * (B : Int) + r' := by
  intro out
  let d := FDivMultiCycleV3.srt4PdDigit f B (FDivMultiCycleV3.srt4Estimate f S C)
  let st4 := FDivMultiCycleV3.srt4HwStep f B S C pos neg
  let r1 := 4 * r - d * (B : Int)
  let q := FDivV7.digitFromEstimate (FDivV7.estimate f st4.1 st4.2.1)
  let r2 := 2 * r1 - q * (B : Int)
  have h4 := FDivMultiCycleV3.srt4HwStep_spec f hf B S C pos neg r k
    hB2 hB4 hB3 hS hC hrep hrlo hrhi
  have h4' : st4.1 < 2 ^ FDivV7.csaWidth f ∧
      st4.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
      -((B : Nat) : Int) ≤ r1 ∧ r1 < (B : Int) ∧
      (∃ k1 : Int, (st4.1 : Int) + 2 * (st4.2.1 : Int)
        = r1 + k1 * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) ∧
      ((st4.2.2.1 : Int) - (st4.2.2.2 : Int))
        = 4 * ((pos : Int) - (neg : Int)) + d := by
    simpa [st4, r1, d] using h4
  obtain ⟨hS4, hC4, hr1lo, hr1hi, hrep4, hpos4⟩ := h4'
  obtain ⟨k1, hrep4'⟩ := hrep4
  have hqmem : q = 1 ∨ q = 0 ∨ q = -1 := by
    simpa [q] using FDivV7.digit_mem (FDivV7.estimate f st4.1 st4.2.1)
  have hBM : B < 2 ^ FDivV7.csaWidth f := by
    have hM16 := FDivV7.csaWidth_pow f hf
    have hu4 := FDivV7.four_u_eq f hf
    omega
  have h7 := FDivV7.r2Step_spec f hf B st4.1 st4.2.1 st4.2.2.1 st4.2.2.2
    hBM hB2 hB4 hS4 hC4 r1 k1 hrep4' hr1lo hr1hi
  have h7' : out.1 < 2 ^ FDivV7.csaWidth f ∧
      out.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
      -((B : Nat) : Int) ≤ r2 ∧ r2 < (B : Int) ∧
      (∃ k2 : Int, (out.1 : Int) + 2 * (out.2.1 : Int)
        = r2 + k2 * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) ∧
      ((out.2.2.1 : Int) - (out.2.2.2 : Int))
        = 2 * ((st4.2.2.1 : Int) - (st4.2.2.2 : Int)) + q := by
    simpa [out, st4, q, r2, FDivMultiCycleV4.hwStep] using h7
  obtain ⟨hSo, hCo, hr2lo, hr2hi, hrepo, hposo⟩ := h7'
  obtain ⟨k2, hrepo'⟩ := hrepo
  have hdmem := FDivMultiCycleV3.srt4PdDigit_mem f B (FDivMultiCycleV3.srt4Estimate f S C)
  have hd : -3 ≤ d ∧ d ≤ 3 := by simpa [d] using hdmem
  have hSacc1 : 1 ≤ (st4.2.2.1 : Int) - (st4.2.2.2 : Int) := by
    rw [hpos4]; omega
  have hSacc2 : 1 ≤ (out.2.2.1 : Int) - (out.2.2.2 : Int) := by
    rw [hposo]
    rcases hqmem with hq | hq | hq <;> omega
  have hP1 : 4 * P = ((st4.2.2.1 : Int) - (st4.2.2.2 : Int)) * (B : Int) + r1 := by
    exact FDivMultiCycleV3.srt4Accum_step P (B : Int) r ((pos : Int) - (neg : Int))
      ((st4.2.2.1 : Int) - (st4.2.2.2 : Int)) d r1 hP hpos4 rfl
  have hP2 : 2 * (4 * P) = ((out.2.2.1 : Int) - (out.2.2.2 : Int)) * (B : Int) + r2 := by
    exact FDivV7.accum_step (4 * P) (B : Int) r1
      ((st4.2.2.1 : Int) - (st4.2.2.2 : Int))
      ((out.2.2.1 : Int) - (out.2.2.2 : Int)) q r2 hP1 hposo hqmem rfl
  refine ⟨hSo, hCo, r2, k2, hr2lo, hr2hi, hrepo', hSacc2, ?_⟩
  omega

end FDivMultiCycleV4

namespace FDivMultiCycleV4

theorem hwLoop_spec (f : Format) (hf : f.Valid) (B : Nat)
    (hB3 : 3 * B < 2 ^ FDivV7.csaWidth f)
    (hB2 : 2 * FDivV7.u f ≤ B)
    (hB4 : B < 4 * FDivV7.u f) :
    ∀ (n : Nat) (S C pos neg : Nat) (P r k : Int),
    S < 2 ^ FDivV7.csaWidth f →
    C < 2 ^ (FDivV7.csaWidth f - 1) →
    (S : Int) + 2 * (C : Int)
      = r + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int) →
    -((B : Nat) : Int) ≤ r → r < (B : Int) →
    P = ((pos : Int) - (neg : Int)) * (B : Int) + r →
    1 ≤ (pos : Int) - (neg : Int) →
    let out := hwLoop f B n (S, C, pos, neg)
    out.1 < 2 ^ FDivV7.csaWidth f ∧
      out.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
      ∃ r' k' : Int,
        -((B : Nat) : Int) ≤ r' ∧ r' < (B : Int) ∧
        (out.1 : Int) + 2 * (out.2.1 : Int)
          = r' + k' * ((2 ^ FDivV7.csaWidth f : Nat) : Int) ∧
        1 ≤ (out.2.2.1 : Int) - (out.2.2.2 : Int) ∧
        P * ((8 ^ n : Nat) : Int)
          = ((out.2.2.1 : Int) - (out.2.2.2 : Int)) * (B : Int) + r' := by
  intro n
  induction n with
  | zero =>
      intro S C pos neg P r k hS hC hrep hrlo hrhi hP hSacc
      refine ⟨hS, hC, r, k, hrlo, hrhi, hrep, hSacc, ?_⟩
      simpa [hwLoop] using hP
  | succ n ih =>
      intro S C pos neg P r k hS hC hrep hrlo hrhi hP hSacc
      let st1 := hwStep f B S C pos neg
      have hstep := hwStep_spec f hf B S C pos neg P r k hB2 hB4 hB3
        hS hC hrep hrlo hrhi hP hSacc
      have hspec : st1.1 < 2 ^ FDivV7.csaWidth f ∧
          st1.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
          ∃ r1 k1 : Int,
            -((B : Nat) : Int) ≤ r1 ∧ r1 < (B : Int) ∧
            (st1.1 : Int) + 2 * (st1.2.1 : Int)
              = r1 + k1 * ((2 ^ FDivV7.csaWidth f : Nat) : Int) ∧
            1 ≤ (st1.2.2.1 : Int) - (st1.2.2.2 : Int) ∧
            8 * P = ((st1.2.2.1 : Int) - (st1.2.2.2 : Int)) * (B : Int) + r1 := by
        simpa [st1] using hstep
      obtain ⟨hS1, hC1, r1, k1, hr1lo, hr1hi, hrep1, hSacc1, hP1⟩ := hspec
      have hIH := ih st1.1 st1.2.1 st1.2.2.1 st1.2.2.2 (8 * P) r1 k1
        hS1 hC1 hrep1 hr1lo hr1hi hP1 hSacc1
      simpa [hwLoop, st1, Nat.pow_succ, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hIH

end FDivMultiCycleV4

namespace FDivMultiCycleV4

theorem hwComputed (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivMultiCycleV4.hwWordNat f a b
        = FDivV3.manActual f a * 2 ^ (generatedDigits f)
          / FDivV3.manActual f b
      ∧ FDivMultiCycleV4.hwRemainderNonZero f a b =
        decide (FDivV3.manActual f a * 2 ^ (generatedDigits f)
          % FDivV3.manActual f b ≠ 0) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let Ngen := generatedDigits f
  let W := FDivV7.csaWidth f
  let M := 2 ^ W
  have hm : 1 ≤ f.mBits := hf.2
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hu4 := FDivV7.four_u_eq f hf
  have hB2 : 2 * FDivV7.u f ≤ B := by
    have := FDivV7.two_u_le f hf b hb
    omega
  have hB4 : B < 4 * FDivV7.u f := by omega
  have hB3 : 3 * B < M := by
    have hM16 : M = 16 * FDivV7.u f := by dsimp [M, W]; exact FDivV7.csaWidth_pow f hf
    omega
  have hAM : A < M := by
    dsimp [M, W, FDivV7.csaWidth]
    have : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 3) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hBM : B < M := by
    dsimp [M, W, FDivV7.csaWidth]
    have : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 3) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hnegBM : M - 1 - B < M := by
    have hMpos : 0 < M := Nat.two_pow_pos _
    omega
  have h1M : 1 < M := by
    dsimp [M, W, FDivV7.csaWidth]
    have : 2 ^ 1 ≤ 2 ^ (f.mBits + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hS0 : FDivV7.initSum f a b < M := by
    dsimp [FDivV7.initSum, A, B, W, M]
    exact FDivV7.csaSum_lt _ _ _ W hAM hnegBM h1M
  have hC0 : FDivV7.initCarry f a b < 2 ^ (W - 1) := by
    dsimp [FDivV7.initCarry, W, M]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨k0, hk0⟩ := FDivV7.r2InitialRep f hf a b ha hb
  have hr0 := FDivV7.r2InitialRange f hf a b ha hb
  have hP0 : (A : Int) = ((1 : Int) - (0 : Int)) * (B : Int)
      + ((A : Int) - (B : Int)) := by omega
  have hSacc0 : 1 ≤ ((1 : Int) - (0 : Int)) := by omega
  let st := hwLoop f B (iterCycles f)
    (FDivV7.initSum f a b, FDivV7.initCarry f a b, 1, 0)
  have hloop := hwLoop_spec f hf B hB3 hB2 hB4 (iterCycles f)
    (FDivV7.initSum f a b) (FDivV7.initCarry f a b) 1 0 (A : Int)
    ((A : Int) - (B : Int)) k0 hS0 hC0 (by simpa [A, B, M, W] using hk0)
    hr0.1 hr0.2 hP0 hSacc0
  have hloop' : st.1 < M ∧ st.2.1 < 2 ^ (W - 1) ∧
      ∃ r' k' : Int, -((B : Nat) : Int) ≤ r' ∧ r' < (B : Int) ∧
        (st.1 : Int) + 2 * (st.2.1 : Int) = r' + k' * (M : Int) ∧
        1 ≤ (st.2.2.1 : Int) - (st.2.2.2 : Int) ∧
        (A : Int) * ((8 ^ iterCycles f : Nat) : Int)
          = ((st.2.2.1 : Int) - (st.2.2.2 : Int)) * (B : Int) + r' := by
    simpa [st, W, M] using hloop
  obtain ⟨hSout, hCout, r', k', hrlo, hrhi, hrep, hSacc, hP⟩ := hloop'
  have hpow : ((8 ^ iterCycles f : Nat) : Int) = ((2 ^ Ngen : Nat) : Int) := by
    have h := Nat.pow_mul 2 3 (iterCycles f)
    have hpowNat : 8 ^ iterCycles f = 2 ^ Ngen := by
      have hs : Ngen = 3 * iterCycles f := by
        dsimp [Ngen, generatedDigits]
        unfold bitsPerCycle
        rfl
      rw [hs]
      exact h.symm
    exact_mod_cast hpowNat
  have hP2 : (A : Int) * ((2 ^ Ngen : Nat) : Int)
      = ((st.2.2.1 : Int) - (st.2.2.2 : Int)) * (B : Int) + r' := by
    simpa [hpow] using hP
  have hfinal := FDivV7.hwFinalResidual_eq f hf B st.1 st.2.1 r' k' hB4 hSout hCout
    hrlo hrhi hrep
  have hconv := FDivV7.word_from_invariant A B Ngen r'
    ((st.2.2.1 : Int) - (st.2.2.2 : Int)) hBpos hrlo hrhi hSacc hP2.symm
  constructor
  · have hhw : FDivMultiCycleV4.hwWordNat f a b
        = Int.toNat (((st.2.2.1 : Int) - (st.2.2.2 : Int))
          - (if FDivV7.hwFinalResidual f st.1 st.2.1 < 0 then (1 : Int) else 0)) := by
      rfl
    rw [hhw, hfinal, hconv.1]
  · have hrem : FDivMultiCycleV4.hwRemainderNonZero f a b
        = (decide (FDivV7.hwFinalResidual f st.1 st.2.1 ≠ 0)
          && decide (FDivV7.hwFinalResidual f st.1 st.2.1 ≠ -(B : Int))) := by
      rfl
    rw [hrem, hfinal, hconv.2]

end FDivMultiCycleV4

namespace FDivMultiCycleV4

theorem totalDigits_le_generatedDigits (f : Format) :
    totalDigits f ≤ generatedDigits f := by
  unfold generatedDigits bitsPerCycle iterCycles
  let N := totalDigits f
  have h := Nat.div_add_mod (N + 2) 3
  have hmod := Nat.mod_lt (N + 2) (by omega : 0 < 3)
  dsimp [N] at h hmod
  omega

end FDivMultiCycleV4

namespace FDivMultiCycleV4

theorem compute_eq_v6_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (tm : TininessMode) :
    compute f a b rm tm = FDivV6 f a b rm tm := by
  unfold compute hwQuotientState
  have hw := hwComputed f hf a b ha hb
  exact FDivMultiCycleV3.finalize_stateFromExtended_eq_v6_of_le f hf a b ha hb
    (generatedDigits f) (totalDigits_le_generatedDigits f)
    (hwWordNat f a b) (hwRemainderNonZero f a b) rm tm hw.1 hw.2

theorem compute_eq_v6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    compute f a b rm tm = FDivV6 f a b rm tm := by
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · have hfinA : f.isFiniteNonzeroB a = true := (Bool.and_eq_true_iff.mp hfin).1
    have hfinB : f.isFiniteNonzeroB b = true := (Bool.and_eq_true_iff.mp hfin).2
    have ha : f.isFiniteNonzero a :=
      (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
    have hb : f.isFiniteNonzero b :=
      (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
    exact compute_eq_v6_finite f hf a b ha hb rm tm
  · have hfinFalse : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfin
    unfold compute
    exact FDivMultiCycleV1.finalize_eq_v6_not_finite f a b rm tm
      (hwQuotientState f a b) hfinFalse

end FDivMultiCycleV4

theorem FDivMultiCycleV4_correct : FDivMultiCycleV4_correct_statement := by
  unfold FDivMultiCycleV4_correct_statement
  intro f hf a b rm tm
  unfold FDivMultiCycleV4 FDivMultiCycleV4.spec
  rw [FDivMultiCycleV4.compute_eq_v6 f hf a b rm tm]
  exact FDivV6_correct f hf a b rm tm

end Fpu
