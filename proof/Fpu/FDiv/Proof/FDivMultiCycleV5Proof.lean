import Fpu.FDiv.Spec.FDivMultiCycleV5Spec
import Fpu.FDiv.Proof.FDivV7Proof
import Fpu.FDiv.Proof.FDivMultiCycleProof
import Fpu.FDiv.Proof.FDivMultiCycleV3Proof
import Fpu.FDiv.Proof.FDivMultiCycleV1Proof

namespace Fpu

namespace FDivMultiCycleV5

/-- Protocol correctness for V5. -/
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

end FDivMultiCycleV5

namespace FDivMultiCycleV5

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
        16 * P = ((out.2.2.1 : Int) - (out.2.2.2 : Int)) * (B : Int) + r' := by
  intro out
  let d1 := FDivMultiCycleV3.srt4PdDigit f B (FDivMultiCycleV3.srt4Estimate f S C)
  let st1 := FDivMultiCycleV3.srt4HwStep f B S C pos neg
  let r1 := 4 * r - d1 * (B : Int)
  let d2 := FDivMultiCycleV3.srt4PdDigit f B
    (FDivMultiCycleV3.srt4Estimate f st1.1 st1.2.1)
  let r2 := 4 * r1 - d2 * (B : Int)
  have hstep1 := FDivMultiCycleV3.srt4HwStep_spec f hf B S C pos neg r k
    hB2 hB4 hB3 hS hC hrep hrlo hrhi
  have hspec1 : st1.1 < 2 ^ FDivV7.csaWidth f ∧
      st1.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
      -((B : Nat) : Int) ≤ r1 ∧ r1 < (B : Int) ∧
      (∃ k1 : Int, (st1.1 : Int) + 2 * (st1.2.1 : Int)
        = r1 + k1 * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) ∧
      ((st1.2.2.1 : Int) - (st1.2.2.2 : Int))
        = 4 * ((pos : Int) - (neg : Int)) + d1 := by
    simpa [st1, r1, d1] using hstep1
  obtain ⟨hS1, hC1, hr1lo, hr1hi, hrep1, hpos1⟩ := hspec1
  obtain ⟨k1, hrep1'⟩ := hrep1
  have hd1mem := FDivMultiCycleV3.srt4PdDigit_mem f B
    (FDivMultiCycleV3.srt4Estimate f S C)
  have hd1 : -3 ≤ d1 ∧ d1 ≤ 3 := by simpa [d1] using hd1mem
  have hSacc1 : 1 ≤ (st1.2.2.1 : Int) - (st1.2.2.2 : Int) := by
    rw [hpos1]; omega
  have hP1 : 4 * P = ((st1.2.2.1 : Int) - (st1.2.2.2 : Int)) * (B : Int) + r1 := by
    exact FDivMultiCycleV3.srt4Accum_step P (B : Int) r ((pos : Int) - (neg : Int))
      ((st1.2.2.1 : Int) - (st1.2.2.2 : Int)) d1 r1 hP hpos1 rfl
  have hstep2 := FDivMultiCycleV3.srt4HwStep_spec f hf B st1.1 st1.2.1
    st1.2.2.1 st1.2.2.2 r1 k1 hB2 hB4 hB3 hS1 hC1 hrep1' hr1lo hr1hi
  have hspec2 : out.1 < 2 ^ FDivV7.csaWidth f ∧
      out.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
      -((B : Nat) : Int) ≤ r2 ∧ r2 < (B : Int) ∧
      (∃ k2 : Int, (out.1 : Int) + 2 * (out.2.1 : Int)
        = r2 + k2 * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) ∧
      ((out.2.2.1 : Int) - (out.2.2.2 : Int))
        = 4 * ((st1.2.2.1 : Int) - (st1.2.2.2 : Int)) + d2 := by
    simpa [out, st1, d2, r2, FDivMultiCycleV5.hwStep] using hstep2
  obtain ⟨hSo, hCo, hr2lo, hr2hi, hrepo, hpos2⟩ := hspec2
  obtain ⟨k2, hrepo'⟩ := hrepo
  have hd2mem := FDivMultiCycleV3.srt4PdDigit_mem f B
    (FDivMultiCycleV3.srt4Estimate f st1.1 st1.2.1)
  have hd2 : -3 ≤ d2 ∧ d2 ≤ 3 := by simpa [d2] using hd2mem
  have hSacc2 : 1 ≤ (out.2.2.1 : Int) - (out.2.2.2 : Int) := by
    rw [hpos2]; omega
  have hP2 : 4 * (4 * P) = ((out.2.2.1 : Int) - (out.2.2.2 : Int)) * (B : Int) + r2 := by
    exact FDivMultiCycleV3.srt4Accum_step (4 * P) (B : Int) r1
      ((st1.2.2.1 : Int) - (st1.2.2.2 : Int))
      ((out.2.2.1 : Int) - (out.2.2.2 : Int)) d2 r2 hP1 hpos2 rfl
  refine ⟨hSo, hCo, r2, k2, hr2lo, hr2hi, hrepo', hSacc2, ?_⟩
  omega


end FDivMultiCycleV5

namespace FDivMultiCycleV5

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
        P * ((16 ^ n : Nat) : Int)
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
            16 * P = ((st1.2.2.1 : Int) - (st1.2.2.2 : Int)) * (B : Int) + r1 := by
        simpa [st1] using hstep
      obtain ⟨hS1, hC1, r1, k1, hr1lo, hr1hi, hrep1, hSacc1, hP1⟩ := hspec
      have hIH := ih st1.1 st1.2.1 st1.2.2.1 st1.2.2.2 (16 * P) r1 k1
        hS1 hC1 hrep1 hr1lo hr1hi hP1 hSacc1
      simpa [hwLoop, st1, Nat.pow_succ, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hIH


end FDivMultiCycleV5

namespace FDivMultiCycleV5

theorem hwComputed (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivMultiCycleV5.hwWordNat f a b
        = FDivV3.manActual f a * 2 ^ (generatedDigits f)
          / FDivV3.manActual f b
      ∧ FDivMultiCycleV5.hwRemainderNonZero f a b =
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
        (A : Int) * ((16 ^ iterCycles f : Nat) : Int)
          = ((st.2.2.1 : Int) - (st.2.2.2 : Int)) * (B : Int) + r' := by
    simpa [st, W, M] using hloop
  obtain ⟨hSout, hCout, r', k', hrlo, hrhi, hrep, hSacc, hP⟩ := hloop'
  have hpow : ((16 ^ iterCycles f : Nat) : Int) = ((2 ^ Ngen : Nat) : Int) := by
    have h := Nat.pow_mul 2 4 (iterCycles f)
    have hpowNat : 16 ^ iterCycles f = 2 ^ Ngen := by
      have hs : Ngen = 4 * iterCycles f := by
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
  · have hhw : FDivMultiCycleV5.hwWordNat f a b
        = Int.toNat (((st.2.2.1 : Int) - (st.2.2.2 : Int))
          - (if FDivV7.hwFinalResidual f st.1 st.2.1 < 0 then (1 : Int) else 0)) := by
      rfl
    rw [hhw, hfinal, hconv.1]
  · have hrem : FDivMultiCycleV5.hwRemainderNonZero f a b
        = (decide (FDivV7.hwFinalResidual f st.1 st.2.1 ≠ 0)
          && decide (FDivV7.hwFinalResidual f st.1 st.2.1 ≠ -(B : Int))) := by
      rfl
    rw [hrem, hfinal, hconv.2]


end FDivMultiCycleV5

namespace FDivMultiCycleV5

theorem totalDigits_le_generatedDigits (f : Format) :
    totalDigits f ≤ generatedDigits f := by
  unfold generatedDigits bitsPerCycle iterCycles
  let N := totalDigits f
  have h := Nat.div_add_mod (N + 3) 4
  have hmod := Nat.mod_lt (N + 3) (by omega : 0 < 4)
  dsimp [N] at h hmod
  omega

end FDivMultiCycleV5

namespace FDivMultiCycleV5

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

end FDivMultiCycleV5

namespace FDivMultiCycleV5

theorem csaSum_slice (a b c off width : Nat) :
    ((FDivV7.csaSum a b c / 2 ^ off) % 2 ^ width)
      = FDivV7.csaSum ((a / 2 ^ off) % 2 ^ width)
          ((b / 2 ^ off) % 2 ^ width)
          ((c / 2 ^ off) % 2 ^ width) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · simp [hi, FDivV7.csaSum, Nat.testBit_xor, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow]
  · simp [hi, FDivV7.csaSum, Nat.testBit_xor, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow]

theorem csaCarry_slice (a b c off width : Nat) :
    ((FDivV7.csaCarry a b c / 2 ^ off) % 2 ^ width)
      = FDivV7.csaCarry ((a / 2 ^ off) % 2 ^ width)
          ((b / 2 ^ off) % 2 ^ width)
          ((c / 2 ^ off) % 2 ^ width) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < width
  · simp [hi, FDivV7.csaCarry, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  · simp [hi, FDivV7.csaCarry, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

theorem candidateTopsNarrow_eq (f : Format) (_hf : f.Valid) (B S C : Nat) (d : Int)
    (hm : 4 ≤ f.mBits) :
    let st := FDivMultiCycleV3.srt4Update f B S C d
    let U := FDivV7.u f
    (hwCandidateTopsNarrow f B S C d).1 = (4 * st.1 / U) % 64 ∧
      (hwCandidateTopsNarrow f B S C d).2 = (8 * st.2 / U) % 64 := by
  intro st U
  let m := f.mBits
  let sw := hwSumOperand f S d
  let cw := hwCarryShift f C
  let bw := hwOffsetOperand f B d
  let sw7 := (sw / 2 ^ (m - 4)) % 128
  let cw7 := (cw / 2 ^ (m - 4)) % 128
  let bw7 := (bw / 2 ^ (m - 4)) % 128
  have hA : st.1 = FDivV7.csaSum sw cw bw := by
    dsimp [st, FDivMultiCycleV3.srt4Update, sw, cw, bw, hwSumShift, hwCarryShift,
      hwSumOperand, hwOffsetOperand, m]
  have hBfull : st.2 = FDivV7.csaCarry sw cw bw % 2 ^ (FDivV7.csaWidth f - 1) := by
    dsimp [st, FDivMultiCycleV3.srt4Update, sw, cw, bw, hwSumShift, hwCarryShift,
      hwSumOperand, hwOffsetOperand, m]
  have hsumSlice : ((FDivV7.csaSum sw cw bw / 2 ^ (m - 4)) % 128)
      = FDivV7.csaSum sw7 cw7 bw7 := by
    dsimp [sw7, cw7, bw7]
    exact csaSum_slice sw cw bw (m - 4) 7
  have hcarrySlice : ((FDivV7.csaCarry sw cw bw / 2 ^ (m - 4)) % 128)
      = FDivV7.csaCarry sw7 cw7 bw7 := by
    dsimp [sw7, cw7, bw7]
    exact csaCarry_slice sw cw bw (m - 4) 7
  have hU : U = 2 ^ (m - 1) := by rfl
  have hdiv4 : 4 * st.1 / U = st.1 / 2 ^ (m - 3) := by
    rw [hU]
    have hp : 2 ^ (m - 1) = 4 * 2 ^ (m - 3) := by
      rw [show m - 1 = (m - 3) + 2 by omega, Nat.pow_add]
      ac_rfl
    rw [hp]
    exact Nat.mul_div_mul_left st.1 (2 ^ (m - 3)) (by omega)
  have hdiv8 : 8 * st.2 / U = st.2 / 2 ^ (m - 4) := by
    rw [hU]
    have hp : 2 ^ (m - 1) = 8 * 2 ^ (m - 4) := by
      rw [show m - 1 = (m - 4) + 3 by omega, Nat.pow_add]
      ac_rfl
    rw [hp]
    exact Nat.mul_div_mul_left st.2 (2 ^ (m - 4)) (by omega)
  have hsumTop : (hwCandidateTopsNarrow f B S C d).1 = (st.1 / 2 ^ (m - 3)) % 64 := by
    dsimp [hwCandidateTopsNarrow]
    change (FDivV7.csaSum sw7 cw7 bw7 / 2) = (st.1 / 2 ^ (m - 3)) % 64
    rw [← hsumSlice]
    rw [hA]
    dsimp [m] at *
    rw [show (128 : Nat) = 2 * 64 by rfl]
    rw [Nat.mod_mul_right_div_self]
    have hshift : (FDivV7.csaSum sw cw bw / 2 ^ (f.mBits - 4)) / 2
        = FDivV7.csaSum sw cw bw / 2 ^ (f.mBits - 3) := by
      rw [Nat.div_div_eq_div_mul]
      have hp : 2 ^ (f.mBits - 4) * 2 = 2 ^ (f.mBits - 3) := by
        rw [show f.mBits - 3 = (f.mBits - 4) + 1 by omega, Nat.pow_succ]
      rw [hp]
    rw [hshift]
  have htrunc : (st.2 / 2 ^ (m - 4)) % 64
      = (FDivV7.csaCarry sw cw bw / 2 ^ (m - 4)) % 64 := by
    rw [hBfull]
    have hW : FDivV7.csaWidth f - 1 = m + 2 := by dsimp [FDivV7.csaWidth, m]
    rw [hW]
    have hp : 2 ^ (m + 2) = 2 ^ (m - 4) * 64 := by
      rw [show m + 2 = (m - 4) + 6 by omega, Nat.pow_add]
    rw [hp, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have hcarryTop : (hwCandidateTopsNarrow f B S C d).2 =
      (st.2 / 2 ^ (m - 4)) % 64 := by
    dsimp [hwCandidateTopsNarrow]
    change FDivV7.csaCarry sw7 cw7 bw7 % 64 = (st.2 / 2 ^ (m - 4)) % 64
    rw [htrunc, ← hcarrySlice]
    exact Nat.mod_mod_of_dvd (FDivV7.csaCarry sw cw bw / 2 ^ (m - 4))
      (⟨2, rfl⟩ : (64 : Nat) ∣ 128)
  constructor
  · rw [hsumTop, hdiv4]
  · rw [hcarryTop, hdiv8]

theorem candidateTops_eq (f : Format) (hf : f.Valid) (B S C : Nat) (d : Int) :
    let st := FDivMultiCycleV3.srt4Update f B S C d
    let U := FDivV7.u f
    (hwCandidateTops f B S C d).1 = (4 * st.1 / U) % 64 ∧
      (hwCandidateTops f B S C d).2 = (8 * st.2 / U) % 64 := by
  intro st U
  by_cases hm : 4 ≤ f.mBits
  · simpa [hwCandidateTops, hm] using candidateTopsNarrow_eq f hf B S C d hm
  · have hnot : ¬ 4 ≤ f.mBits := hm
    simp [hwCandidateTops, hnot, st, U]

theorem bmod_add_mod (a b : Nat) :
    Int.bmod ((((a % 64) + (b % 64) : Nat) : Int)) 64
      = Int.bmod (((a + b : Nat) : Int)) 64 := by
  have ha := Nat.div_add_mod a 64
  have hb := Nat.div_add_mod b 64
  have hNat : (a % 64) + (b % 64) + 64 * (a / 64 + b / 64) = a + b := by
    rw [Nat.mul_add]
    omega
  have hcast : ((((a % 64) + (b % 64) : Nat) : Int))
      = ((a + b : Nat) : Int)
        + (-((a / 64 + b / 64 : Nat) : Int)) * 64 := by
    have hcastNat := congrArg (fun x : Nat => (x : Int)) hNat
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul] at hcastNat
    rw [Int.natCast_add, Int.natCast_add]
    omega
  rw [hcast]
  change (((a + b : Nat) : Int) + (-((a / 64 + b / 64 : Nat) : Int)) * ((64 : Nat) : Int)).bmod 64
      = ((a + b : Nat) : Int).bmod 64
  rw [Int.add_mul_bmod_self_right]

theorem candidateDigit_eq (f : Format) (hf : f.Valid) (B S C : Nat) (d : Int) :
    hwCandidateDigit f B S C d
      = FDivMultiCycleV3.srt4PdDigit f B
        (FDivMultiCycleV3.srt4Estimate f
          (FDivMultiCycleV3.srt4Update f B S C d).1
          (FDivMultiCycleV3.srt4Update f B S C d).2) := by
  let st := FDivMultiCycleV3.srt4Update f B S C d
  let U := FDivV7.u f
  have htop := candidateTops_eq f hf B S C d
  have h1 : (hwCandidateTops f B S C d).1 = (4 * st.1 / U) % 64 := by
    simpa [st, U] using htop.1
  have h2 : (hwCandidateTops f B S C d).2 = (8 * st.2 / U) % 64 := by
    simpa [st, U] using htop.2
  dsimp [hwCandidateDigit]
  rw [h1, h2]
  rw [← Int.natCast_add]
  rw [bmod_add_mod]
  congr 1


end FDivMultiCycleV5

namespace FDivMultiCycleV5

theorem hwStepOverlap_eq_hwStep (f : Format) (hf : f.Valid)
    (B S C pos neg : Nat) :
    hwStepOverlap f B S C pos neg = hwStep f B S C pos neg := by
  let sel1 := FDivMultiCycleV3.srt4PdDigit f B
    (FDivMultiCycleV3.srt4Estimate f S C)
  let st1 := FDivMultiCycleV3.srt4Update f B S C sel1
  have hsel2 : hwCandidateDigit f B S C sel1
      = FDivMultiCycleV3.srt4PdDigit f B
        (FDivMultiCycleV3.srt4Estimate f st1.1 st1.2) := by
    dsimp [st1, sel1]
    exact candidateDigit_eq f hf B S C sel1
  dsimp [hwStepOverlap, hwOverlapSel2, hwStep, FDivMultiCycleV3.srt4HwStep]
  rw [hsel2]
  ext <;> dsimp [st1, sel1] at * <;> first | rfl | omega


end FDivMultiCycleV5

theorem FDivMultiCycleV5_correct : FDivMultiCycleV5_correct_statement := by
  unfold FDivMultiCycleV5_correct_statement
  intro f hf a b rm tm
  unfold FDivMultiCycleV5 FDivMultiCycleV5.spec
  rw [FDivMultiCycleV5.compute_eq_v6 f hf a b rm tm]
  exact FDivV6_correct f hf a b rm tm

end Fpu
