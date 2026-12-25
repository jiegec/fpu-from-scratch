import Fpu.FDiv.Impl.FDivV7
import Fpu.FDiv.Spec.FDivV7Spec
import Fpu.FDiv.Proof.FDivV6Proof
import Fpu.FDiv.Impl.FDivV4
import Fpu.FDiv.Proof.FDivV5Proof
import Fpu.BasicLemmas
import Lean.Elab.Tactic.Omega

/-!
# Correctness of FDivV7

The new part is the radix-2 SRT loop: it keeps the redundant residual in
`[-B, B)` and produces the same ordinary quotient word and remainder-nonzero
status as restoring division.  Steps 3-6 are identical to FDivV6, so the V7
model reuses the proven V6 result and flag paths.
-/

namespace Fpu

/-- The SRT threshold `u = 2^(mBits-1)` is positive. -/
theorem FDivV7.u_pos (f : Format) (_hf : f.Valid) : 0 < FDivV7.u f := by
  unfold FDivV7.u
  exact Nat.two_pow_pos _

/-- `2 * u <= B` for a normalized divisor significand. -/
theorem FDivV7.two_u_le (f : Format) (hf : f.Valid)
    (b : BitVec f.width) (hb : f.isFiniteNonzero b) :
    2 * FDivV7.u f ≤ FDivV3.manActual f b := by
  have hB := (FDivV3.manActual_bounds f hf b hb).1
  have hm : 1 ≤ f.mBits := hf.2
  have hpow : 2 ^ f.mBits = 2 * 2 ^ (f.mBits - 1) := by
    calc
      2 ^ f.mBits = 2 ^ ((f.mBits - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ (f.mBits - 1) * 2 := Nat.pow_succ 2 (f.mBits - 1)
      _ = 2 * 2 ^ (f.mBits - 1) := Nat.mul_comm _ _
  unfold FDivV7.u
  omega

/-- One SRT step preserves the residual range `[-B, B)` and keeps the digit
value in `{-1, 0, 1}`. -/
theorem FDivV7.srtStep_spec (B u : Nat) (hB : 2 * u ≤ B) (r : Int)
    (hlo : -((B : Nat) : Int) ≤ r) (hhi : r < (B : Int)) :
    -((B : Nat) : Int) ≤ (FDivV7.srtStep B u r).1
      ∧ (FDivV7.srtStep B u r).1 < (B : Int)
      ∧ ((FDivV7.srtStep B u r).2 = 1
        ∨ (FDivV7.srtStep B u r).2 = 0
        ∨ (FDivV7.srtStep B u r).2 = -1)
      ∧ 2 * r = (FDivV7.srtStep B u r).2 * (B : Int)
          + (FDivV7.srtStep B u r).1 := by
  unfold FDivV7.srtStep
  by_cases h1 : (u : Int) ≤ r
  · rw [ite_eq_left h1]
    have hu0 : (0 : Int) ≤ (u : Int) := by exact_mod_cast Nat.zero_le u
    have hBu : (2 * (u : Int)) ≤ (B : Int) := by exact_mod_cast hB
    refine ⟨by omega, by omega, ?_, by omega⟩
    left
    trivial
  · rw [ite_eq_right h1]
    by_cases h2 : r < -((u : Int))
    · rw [ite_eq_left h2]
      have hBu : (2 * (u : Int)) ≤ (B : Int) := by exact_mod_cast hB
      refine ⟨by omega, by omega, ?_, by omega⟩
      right
      right
      trivial
    · rw [ite_eq_right h2]
      have hge : -((u : Int)) ≤ r := by omega
      have hltu : r < (u : Int) := by omega
      have hBu : (2 * (u : Int)) ≤ (B : Int) := by exact_mod_cast hB
      refine ⟨by omega, by omega, ?_, by omega⟩
      right
      left
      trivial

/-- The SRT loop preserves the residual range, keeps the signed word positive,
and maintains `S * B + R = (s * B + r) * 2^n`. -/
theorem FDivV7.srtLoop_spec (B u : Nat) (hB : 2 * u ≤ B) :
    ∀ (n : Nat) (r s : Int),
      -((B : Nat) : Int) ≤ r → r < (B : Int) → 1 ≤ s →
      let out := FDivV7.srtLoop B u n r s
      (-((B : Nat) : Int) ≤ out.1 ∧ out.1 < (B : Int)
        ∧ 1 ≤ out.2
        ∧ out.2 * (B : Int) + out.1
          = (s * (B : Int) + r) * ((2 ^ n : Nat) : Int)) := by
  intro n
  induction n with
  | zero =>
      intro r s hlo hhi hs
      simp [FDivV7.srtLoop, hlo, hhi, hs]
  | succ n ih =>
      intro r s hlo hhi hs
      let st := FDivV7.srtStep B u r
      have hst := FDivV7.srtStep_spec B u hB r hlo hhi
      have hlo1 : -((B : Nat) : Int) ≤ st.1 := hst.1
      have hhi1 : st.1 < (B : Int) := hst.2.1
      have hd : st.2 = 1 ∨ st.2 = 0 ∨ st.2 = -1 := hst.2.2.1
      have hrel : 2 * r = st.2 * (B : Int) + st.1 := hst.2.2.2
      have hs1 : 1 ≤ 2 * s + st.2 := by
        rcases hd with hd | hd | hd <;> rw [hd] <;> omega
      have hih := ih st.1 (2 * s + st.2) hlo1 hhi1 hs1
      change -((B : Nat) : Int) ≤
          (FDivV7.srtLoop B u n st.1 (2 * s + st.2)).1
        ∧ (FDivV7.srtLoop B u n st.1 (2 * s + st.2)).1 < (B : Int)
        ∧ 1 ≤ (FDivV7.srtLoop B u n st.1 (2 * s + st.2)).2
        ∧ (FDivV7.srtLoop B u n st.1 (2 * s + st.2)).2 * (B : Int)
            + (FDivV7.srtLoop B u n st.1 (2 * s + st.2)).1
          = (s * (B : Int) + r)
            * ((2 ^ (n + 1) : Nat) : Int)
      refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
      have hihval := hih.2.2.2
      have hpow : ((2 ^ (n + 1) : Nat) : Int) =
          2 * ((2 ^ n : Nat) : Int) := by
        rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm]
        simp
      rw [hpow]
      calc
        (FDivV7.srtLoop B u n st.1 (2 * s + st.2)).2 * (B : Int)
            + (FDivV7.srtLoop B u n st.1 (2 * s + st.2)).1
            = ((2 * s + st.2) * (B : Int) + st.1)
              * ((2 ^ n : Nat) : Int) := hihval
        _ = (s * (B : Int) + r) * (2 * ((2 ^ n : Nat) : Int)) := by
            have hX : (2 * s + st.2) * (B : Int) + st.1
                = 2 * (s * (B : Int) + r) := by
              calc
                (2 * s + st.2) * (B : Int) + st.1
                    = 2 * (s * (B : Int)) + (st.2 * (B : Int) + st.1) := by
                      rw [Int.add_mul]
                      ac_rfl
                _ = 2 * (s * (B : Int)) + 2 * r := by rw [hrel]
                _ = 2 * (s * (B : Int) + r) := by rw [Int.mul_add]
            rw [hX, Int.mul_assoc]
            ac_rfl


/-- Any bounded SRT residual with the invariant `S * B + R = A * 2^N` yields
the ordinary quotient word and remainder-nonzero status. -/
theorem FDivV7.word_from_invariant (A B N : Nat) (r S : Int)
    (_hBpos : 0 < B)
    (hrlo : -((B : Nat) : Int) ≤ r) (hrhi : r < (B : Int))
    (hS : 1 ≤ S)
    (hinv : S * (B : Int) + r = (A : Int) * ((2 ^ N : Nat) : Int)) :
    Int.toNat (S - (if r < 0 then (1 : Int) else 0)) = A * 2 ^ N / B
      ∧ (decide (r ≠ 0) && decide (r ≠ -((B : Nat) : Int)))
        = decide (A * 2 ^ N % B ≠ 0) := by
  have hAc : ((A * 2 ^ N : Nat) : Int)
      = (A : Int) * ((2 ^ N : Nat) : Int) := by
    rw [Int.natCast_mul]
  by_cases hneg : r < 0
  · let R := (r + (B : Int)).toNat
    have hRcast : (R : Int) = r + (B : Int) :=
      Int.toNat_of_nonneg (by omega)
    have hRlt : R < B := by
      have : (R : Int) < (B : Int) := by rw [hRcast]; omega
      exact_mod_cast this
    have hborrow : (if r < 0 then (1 : Int) else 0) = 1 := by simp [hneg]
    have hword : Int.toNat (S - (if r < 0 then (1 : Int) else 0))
        = (S - 1).toNat := by rw [hborrow]
    have hSone : (((S - 1).toNat) : Int) = S - 1 :=
      Int.toNat_of_nonneg (by omega)
    have hEqInt : ((A * 2 ^ N : Nat) : Int)
        = (((S - 1).toNat) * B + R : Nat) := by
      have hSBl : (((((S - 1).toNat) * B + R : Nat)) : Int)
          = (((S - 1).toNat) : Int) * (B : Int) + (R : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]
      rw [hSBl, hSone, hRcast, hAc, ← hinv, Int.sub_mul]
      omega
    have hEqNat : A * 2 ^ N = ((S - 1).toNat) * B + R := by
      exact_mod_cast hEqInt
    have hdiv := FDivV6.div_mod_of_eq (A * 2 ^ N) ((S - 1).toNat) B R
      hRlt hEqNat
    have hrem : (decide (r ≠ 0) && decide (r ≠ -((B : Nat) : Int)))
        = decide (R ≠ 0) := by
      have hrne0 : r ≠ 0 := by omega
      by_cases hR0 : R = 0
      · have heqnegB : r = -((B : Nat) : Int) := by
          have : (R : Int) = 0 := by simp [hR0]
          rw [hRcast] at this
          omega
        simp [hR0, heqnegB]
      · have hrneB : r ≠ -((B : Nat) : Int) := by
          intro heq
          apply hR0
          have : (R : Int) = 0 := by rw [hRcast, heq]; omega
          exact Int.ofNat.inj (by simpa using this)
        simp [hR0, hrneB, hrne0]
    constructor
    · rw [hword]
      exact hdiv.1.symm
    · rw [hrem, hdiv.2]
  · have hr0 : 0 ≤ r := by omega
    let R := r.toNat
    have hRcast : (R : Int) = r := Int.toNat_of_nonneg hr0
    have hRlt : R < B := by
      have : (R : Int) < (B : Int) := by rw [hRcast]; exact hrhi
      exact_mod_cast this
    have hborrow : (if r < 0 then (1 : Int) else 0) = 0 := by simp [hneg]
    have hword : Int.toNat (S - (if r < 0 then (1 : Int) else 0))
        = S.toNat := by
      rw [hborrow]
      rw [show S - (0 : Int) = S by omega]
    have hSCast : (S.toNat : Int) = S :=
      Int.toNat_of_nonneg (by omega)
    have hEqInt : ((A * 2 ^ N : Nat) : Int)
        = ((S.toNat) * B + R : Nat) := by
      have hSBl : ((((S.toNat) * B + R : Nat)) : Int)
          = (S.toNat : Int) * (B : Int) + (R : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]
      rw [hSBl, hSCast, hRcast, hAc, hinv]
    have hEqNat : A * 2 ^ N = (S.toNat) * B + R := by
      exact_mod_cast hEqInt
    have hdiv := FDivV6.div_mod_of_eq (A * 2 ^ N) (S.toNat) B R
      hRlt hEqNat
    have hrem : (decide (r ≠ 0) && decide (r ≠ -((B : Nat) : Int)))
        = decide (R ≠ 0) := by
      have hrneB : r ≠ -((B : Nat) : Int) := by omega
      by_cases hR0 : R = 0
      · have hr_zero : r = 0 := by
          have : (R : Int) = 0 := by simp [hR0]
          rw [hRcast] at this
          exact this
        simp [hR0, hr_zero]
      · have hRne : r ≠ 0 := by
          intro heq
          apply hR0
          have : (R : Int) = 0 := by rw [hRcast, heq]
          exact Int.ofNat.inj (by simpa using this)
        simp [hR0, hRne, hrneB]
    constructor
    · rw [hword]
      exact hdiv.1.symm
    · rw [hrem, hdiv.2]

/-- SRT word and remainder-nonzero status equal the restoring ones. -/
theorem FDivV7.step2_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV7.wordNat f a b = FDivV3.quotient f a b
      ∧ FDivV7.remainderNonZero f a b =
        decide (FDivV3.manActual f a * 2 ^ (f.mBits + 2)
          % FDivV3.manActual f b ≠ 0) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let N := FDivV7.digitCount f
  let u := FDivV7.u f
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hB2u : 2 * u ≤ B := by
    simpa [u] using FDivV7.two_u_le f hf b hb
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2 : 2 ^ f.mBits * 2 ≤ B * 2 := Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by simpa [hp] using hA.2
    omega
  have hr0lo : -((B : Nat) : Int) ≤ (A : Int) - (B : Int) := by omega
  have hr0hi : (A : Int) - (B : Int) < (B : Int) := by omega
  have hloop := FDivV7.srtLoop_spec B u hB2u N
    ((A : Int) - (B : Int)) 1 hr0lo hr0hi (by omega)
  let r := FDivV7.finalRem f a b
  let S := FDivV7.signedWord f a b
  have hloop' : -((B : Nat) : Int) ≤ r ∧ r < (B : Int)
      ∧ 1 ≤ S
      ∧ S * (B : Int) + r = (A : Int) * ((2 ^ N : Nat) : Int) := by
    have h := hloop
    dsimp [FDivV7.srtResult, FDivV7.finalRem, FDivV7.signedWord, r, S]
    have hstart : ((1 : Int) * (B : Int)
        + ((A : Int) - (B : Int))) = (A : Int) := by omega
    have hstart' : (B : Int) + ((A : Int) - (B : Int)) = (A : Int) := by omega
    simpa [hstart, hstart', A, B, N, u, FDivV7.srtResult, FDivV7.finalRem,
      FDivV7.signedWord] using h
  have hconv := FDivV7.word_from_invariant A B N r S hBpos hloop'.1 hloop'.2.1
    hloop'.2.2.1 hloop'.2.2.2
  have hword : FDivV7.wordNat f a b
      = Int.toNat (S - (if r < 0 then (1 : Int) else 0)) := rfl
  have hrem : FDivV7.remainderNonZero f a b
      = (decide (r ≠ 0) && decide (r ≠ -((B : Nat) : Int))) := rfl
  constructor
  · rw [hword, hconv.1]
    rw [FDivV3.quotient_eq f hf a b ha hb]
    simp [A, B, N, FDivV7.digitCount]
  · rw [hrem, hconv.2]
    simp [A, B, N, FDivV7.digitCount]

theorem FDivV7.signed4_range (raw : Nat) (hraw : raw < 16) :
    -8 ≤ FDivV7.signed4 raw ∧ FDivV7.signed4 raw ≤ 7 := by
  unfold FDivV7.signed4
  by_cases h : raw < 8
  · simp [h]; omega
  · simp [h]; omega

theorem FDivV7.signed4_decomp (E : Nat) :
    ∃ m : Int, (E : Int) = FDivV7.signed4 (E % 16) + 16 * m := by
  have hdiv := Nat.div_add_mod E 16
  by_cases h : E % 16 < 8
  · refine ⟨(E / 16 : Nat), ?_⟩
    unfold FDivV7.signed4
    simp [h]
    omega
  · refine ⟨(E / 16 : Nat) + 1, ?_⟩
    unfold FDivV7.signed4
    simp [h]
    omega

theorem FDivV7.estimate_sign (u M B : Nat) (hupos : 0 < u) (hM : M = 16 * u)
    (hB4 : B < 4 * u)
    (S C : Nat) (r : Int)
    (hS : S < M) (hC : 2 * C < M)
    (hcong : ∃ k : Int, (S : Int) + 2 * (C : Int) = r + k * (M : Int))
    (hlo : -((B : Nat) : Int) ≤ r) (hhi : r < (B : Int)) :
    let e := FDivV7.signed4 (((S / u) % 16 + ((2 * C) / u) % 16) % 16)
    (e ≥ 0 → 0 ≤ r) ∧ (e < -1 → r < 0) ∧
      (e = -1 → -((u : Nat) : Int) ≤ r ∧ r < (u : Int)) := by
  rcases hcong with ⟨k, hk⟩
  let A := S / u
  let B2 := (2 * C) / u
  let E := A + B2
  let e := FDivV7.signed4 (E % 16)
  have hSdiv_lt : A < 16 := by
    dsimp [A]
    have hSlt : S < (16 : Nat) * u := by omega
    rw [Nat.div_lt_iff_lt_mul hupos]
    omega
  have hC2div_lt : B2 < 16 := by
    dsimp [B2]
    have hClt : 2 * C < (16 : Nat) * u := by omega
    rw [Nat.div_lt_iff_lt_mul hupos]
    omega
  have hAmod : A % 16 = A := Nat.mod_eq_of_lt hSdiv_lt
  have hBmod : B2 % 16 = B2 := Nat.mod_eq_of_lt hC2div_lt
  have hraw : (A % 16 + B2 % 16) % 16 = E % 16 := by
    rw [hAmod, hBmod]
  have hEst : ((S / u) % 16 + ((2 * C) / u) % 16) % 16 = E % 16 := by
    exact hraw
  simp only [hEst]
  have hSlo : A * u ≤ S := by
    have h := Nat.div_add_mod S u
    dsimp [A]
    rw [Nat.mul_comm (S / u) u]
    omega
  have hShi : S < (A + 1) * u := by
    have h := Nat.div_add_mod S u
    have hmod := Nat.mod_lt S hupos
    dsimp [A]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (S / u) u]
    omega
  have hClo : B2 * u ≤ 2 * C := by
    have h := Nat.div_add_mod (2 * C) u
    dsimp [B2]
    rw [Nat.mul_comm ((2 * C) / u) u]
    omega
  have hChi : 2 * C < (B2 + 1) * u := by
    have h := Nat.div_add_mod (2 * C) u
    have hmod := Nat.mod_lt (2 * C) hupos
    dsimp [B2]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((2 * C) / u) u]
    omega
  have hXloNat : E * u ≤ S + 2 * C := by
    dsimp [E]
    rw [Nat.add_mul]
    omega
  have hXhiNat : S + 2 * C < (E + 2) * u := by
    dsimp [E]
    have hShi' : S < A * u + u := by
      simpa [Nat.add_mul, Nat.one_mul] using hShi
    have hChi' : 2 * C < B2 * u + u := by
      simpa [Nat.add_mul, Nat.one_mul] using hChi
    have hsum : S + 2 * C < (A * u + u) + (B2 * u + u) := by omega
    have hEq : (A + B2 + 2) * u = (A * u + u) + (B2 * u + u) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.two_mul]
      ac_rfl
    rw [hEq]
    exact hsum
  have hXlo : ((E : Int) * (u : Int)) ≤ (S : Int) + 2 * (C : Int) := by
    exact_mod_cast hXloNat
  have hXhi : (S : Int) + 2 * (C : Int) < ((E : Int) + 2) * (u : Int) := by
    exact_mod_cast hXhiNat
  rcases FDivV7.signed4_decomp E with ⟨m, hm⟩
  have hErange := FDivV7.signed4_range (E % 16) (Nat.mod_lt E (by omega))
  let d : Int := m - k
  have hMcast : (M : Int) = 16 * (u : Int) := by exact_mod_cast hM
  have hlow : (e + 16 * d) * (u : Int) ≤ r := by
    have h1 := hXlo
    have hEeq : (E : Int) = e + 16 * m := hm
    rw [hEeq, hk] at h1
    have hkm : k * (M : Int) = 16 * (k * (u : Int)) := by
      rw [hMcast]
      ac_rfl
    rw [hkm] at h1
    have hsub : (e + 16 * m) * (u : Int) - 16 * (k * (u : Int)) ≤ r := by omega
    have htarget : (e + 16 * d) * (u : Int)
        = (e + 16 * m) * (u : Int) - 16 * (k * (u : Int)) := by
      have hd : d = m - k := rfl
      rw [hd]
      have hcoef : e + 16 * (m - k) = (e + 16 * m) - 16 * k := by omega
      rw [hcoef, Int.sub_mul]
      ac_rfl
    rwa [htarget]
  have hhigh : r < (e + 16 * d + 2) * (u : Int) := by
    have h1 := hXhi
    have hEeq : (E : Int) = e + 16 * m := hm
    rw [hEeq, hk] at h1
    have hkm : k * (M : Int) = 16 * (k * (u : Int)) := by
      rw [hMcast]
      ac_rfl
    rw [hkm] at h1
    have hsub : r < (e + 16 * m + 2) * (u : Int) - 16 * (k * (u : Int)) := by omega
    have htarget : (e + 16 * d + 2) * (u : Int)
        = (e + 16 * m + 2) * (u : Int) - 16 * (k * (u : Int)) := by
      have hd : d = m - k := rfl
      rw [hd]
      have hcoef : e + 16 * (m - k) + 2 = (e + 16 * m + 2) - 16 * k := by omega
      rw [hcoef, Int.sub_mul]
      ac_rfl
    rwa [htarget]
  have h4lo : (-4 : Int) * (u : Int) < r := by
    have hB4I : (B : Int) < 4 * (u : Int) := by exact_mod_cast hB4
    omega
  have h4hi : r < (4 : Int) * (u : Int) := by
    have hB4I : (B : Int) < 4 * (u : Int) := by exact_mod_cast hB4
    omega
  have hUpos : (0 : Int) < (u : Int) := by exact_mod_cast hupos
  have helo := hErange.1
  have hehi := hErange.2
  constructor
  · intro he0
    have hd : ¬ d < 0 := by
      intro hdneg
      have hcoef : e + 16 * d + 2 ≤ -7 := by omega
      have hmul : (e + 16 * d + 2) * (u : Int) ≤ (-7 : Int) * (u : Int) :=
        Int.mul_le_mul_of_nonneg_right hcoef ((by omega : (0 : Int) ≤ (u : Int)))
      have hneg7 : (-7 : Int) * (u : Int) < (-4 : Int) * (u : Int) := by
        apply Int.mul_lt_mul_of_pos_right (by omega : (-7 : Int) < -4) hUpos
      omega
    have hdnonneg : 0 ≤ d := by omega
    have hcoef : 0 ≤ e + 16 * d := by omega
    have hmul : (0 : Int) ≤ (e + 16 * d) * (u : Int) :=
      Int.mul_nonneg hcoef ((by omega : (0 : Int) ≤ (u : Int)))
    omega
  · constructor
    · intro helt
      have hd : ¬ 1 ≤ d := by
        intro hdge
        have hcoef : 8 ≤ e + 16 * d := by omega
        have hmul : (8 : Int) * (u : Int) ≤ (e + 16 * d) * (u : Int) :=
          Int.mul_le_mul_of_nonneg_right hcoef ((by omega : (0 : Int) ≤ (u : Int)))
        have h8gt4 : (4 : Int) * (u : Int) < (8 : Int) * (u : Int) := by
          apply Int.mul_lt_mul_of_pos_right (by omega : (4 : Int) < 8) hUpos
        omega
      have hdnonpos : d ≤ 0 := by omega
      have hcoef : e + 16 * d + 2 ≤ 0 := by omega
      have hmul : (e + 16 * d + 2) * (u : Int) ≤ (0 : Int) * (u : Int) :=
        Int.mul_le_mul_of_nonneg_right hcoef ((by omega : (0 : Int) ≤ (u : Int)))
      omega
    · intro heq
      have heq' : e = -1 := heq
      have hd1 : ¬ 1 ≤ d := by
        intro hdge
        have hcoef : 15 ≤ e + 16 * d := by omega
        have hmul : (15 : Int) * (u : Int) ≤ (e + 16 * d) * (u : Int) :=
          Int.mul_le_mul_of_nonneg_right hcoef ((by omega : (0 : Int) ≤ (u : Int)))
        have h15gt4 : (4 : Int) * (u : Int) < (15 : Int) * (u : Int) := by
          apply Int.mul_lt_mul_of_pos_right (by omega : (4 : Int) < 15) hUpos
        omega
      have hd2 : ¬ d ≤ -1 := by
        intro hdle
        have hcoef : e + 16 * d + 2 ≤ -15 := by omega
        have hmul : (e + 16 * d + 2) * (u : Int) ≤ (-15 : Int) * (u : Int) :=
          Int.mul_le_mul_of_nonneg_right hcoef ((by omega : (0 : Int) ≤ (u : Int)))
        have hneg15 : (-15 : Int) * (u : Int) < (-4 : Int) * (u : Int) := by
          apply Int.mul_lt_mul_of_pos_right (by omega : (-15 : Int) < -4) hUpos
        omega
      have hd0 : d = 0 := by omega
      have hlow' : (-1 : Int) * (u : Int) ≤ r := by
        have := hlow
        rw [heq', hd0] at this
        simpa using this
      have hhigh' : r < (1 : Int) * (u : Int) := by
        have := hhigh
        rw [heq', hd0] at this
        simpa using this
      constructor
      · simpa using hlow'
      · simpa using hhigh'



/-- The radix-2 digit selected from the hardware high-bit estimate keeps the
residual inside `[-B, B)`. -/
theorem FDivV7.estimate_digit_legal (u M B : Nat) (hupos : 0 < u)
    (hM : M = 16 * u) (hB2 : 2 * u ≤ B) (hB4 : B < 4 * u)
    (S C : Nat) (r : Int)
    (hS : S < M) (hC : 2 * C < M)
    (hcong : ∃ k : Int, (S : Int) + 2 * (C : Int) = r + k * (M : Int))
    (hlo : -((B : Nat) : Int) ≤ r) (hhi : r < (B : Int)) :
    let e := FDivV7.signed4 (((S / u) % 16 + ((2 * C) / u) % 16) % 16)
    let q := FDivV7.digitFromEstimate e
    (-((B : Nat) : Int) ≤ 2 * r - q * (B : Int)
      ∧ 2 * r - q * (B : Int) < (B : Int)) := by
  intro e q
  have hsign := FDivV7.estimate_sign u M B hupos hM hB4 S C r hS hC hcong hlo hhi
  have hB2I : (2 * (u : Int)) ≤ (B : Int) := by exact_mod_cast hB2
  unfold q FDivV7.digitFromEstimate
  by_cases hpos : 0 ≤ e
  · simp [hpos]
    have hr0 : 0 ≤ r := hsign.1 hpos
    omega
  · by_cases hneg : e < -1
    · simp [hpos, hneg]
      have hrneg : r < 0 := hsign.2.1 hneg
      omega
    · have heq : e = -1 := by omega
      simp [hpos, hneg]
      have hr := hsign.2.2 heq
      omega

namespace FDivV7

theorem xor_mod_two_eq (a b : Nat) :
    (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h : ((a ^^^ b) % 2 ≠ 1) := by
      intro h1
      have := (Nat.xor_mod_two_eq_one (a := a) (b := b)).mp h1
      omega
    have hlt := Nat.mod_lt (a ^^^ b) (by omega : 0 < 2)
    simp [ha, hb]
    omega
  · have h : ((a ^^^ b) % 2 = 1) := by
      rw [Nat.xor_mod_two_eq_one]; omega
    simp [ha, hb, h]
  · have h : ((a ^^^ b) % 2 = 1) := by
      rw [Nat.xor_mod_two_eq_one]; omega
    simp [ha, hb, h]
  · have h : ((a ^^^ b) % 2 ≠ 1) := by
      intro h1
      have := (Nat.xor_mod_two_eq_one (a := a) (b := b)).mp h1
      omega
    have hlt := Nat.mod_lt (a ^^^ b) (by omega : 0 < 2)
    simp [ha, hb]
    omega

theorem and_mod_two_eq (a b : Nat) :
    (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h : ((a &&& b) % 2 ≠ 1) := by
      intro h1
      have := (Nat.and_mod_two_eq_one (a := a) (b := b)).mp h1
      omega
    have hlt := Nat.mod_lt (a &&& b) (by omega : 0 < 2)
    simp [ha, hb]
    omega
  · have h : ((a &&& b) % 2 ≠ 1) := by
      intro h1
      have := (Nat.and_mod_two_eq_one (a := a) (b := b)).mp h1
      omega
    have hlt := Nat.mod_lt (a &&& b) (by omega : 0 < 2)
    simp [ha, hb]
    omega
  · have h : ((a &&& b) % 2 ≠ 1) := by
      intro h1
      have := (Nat.and_mod_two_eq_one (a := a) (b := b)).mp h1
      omega
    have hlt := Nat.mod_lt (a &&& b) (by omega : 0 < 2)
    simp [ha, hb]
    omega
  · have h : ((a &&& b) % 2 = 1) := by
      rw [Nat.and_mod_two_eq_one]; omega
    simp [ha, hb, h]

theorem low_add_eq (a b : Nat) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a + b = (a ^^^ b) + 2 * (a &&& b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem add_eq_xor_add_two_mul_and (a b : Nat) :
    a + b = (a ^^^ b) + 2 * (a &&& b) := by
  revert b
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b
      by_cases ha : a = 0
      · subst a; simp
      · have hdivlt : a / 2 < a :=
          Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
        have hih := ih (a / 2) hdivlt (b / 2)
        have haeq : a = 2 * (a / 2) + a % 2 := by
          have := Nat.div_add_mod a 2
          omega
        have hbeq : b = 2 * (b / 2) + b % 2 := by
          have := Nat.div_add_mod b 2
          omega
        have hxor : a ^^^ b = 2 * ((a / 2) ^^^ (b / 2)) + ((a % 2) ^^^ (b % 2)) := by
          have hdm := Nat.div_add_mod (a ^^^ b) 2
          rw [Nat.xor_div_two, xor_mod_two_eq] at hdm
          omega
        have hand : a &&& b = 2 * ((a / 2) &&& (b / 2)) + ((a % 2) &&& (b % 2)) := by
          have hdm := Nat.div_add_mod (a &&& b) 2
          rw [Nat.and_div_two, and_mod_two_eq] at hdm
          omega
        have hlow := low_add_eq (a % 2) (b % 2)
          (Nat.mod_two_eq_zero_or_one a) (Nat.mod_two_eq_zero_or_one b)
        omega

theorem xor_eq_or_of_and_eq_zero (a b : Nat) (h : (a &&& b) = 0) :
    a ^^^ b = a ||| b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_or]
  have hb : (a &&& b).testBit i = false := by rw [h]; simp
  rw [Nat.testBit_and] at hb
  cases ha : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem or_eq_add_of_and_eq_zero (a b : Nat) (h : (a &&& b) = 0) :
    a ||| b = a + b := by
  have hadd := add_eq_xor_add_two_mul_and a b
  rw [h, xor_eq_or_of_and_eq_zero a b h] at hadd
  omega

theorem and_p_and_xor_p_eq_zero (a b c : Nat) :
    ((a &&& b) &&& (((a ^^^ b) &&& c))) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> simp

theorem csaCarry_eq (a b c : Nat) :
    csaCarry a b c = (a &&& b) ||| (((a ^^^ b) &&& c)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [csaCarry, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> simp

theorem csa_correct (a b c : Nat) :
    a + b + c = csaSum a b c + 2 * csaCarry a b c := by
  let p := a &&& b
  let q := (a ^^^ b) &&& c
  have h1 := add_eq_xor_add_two_mul_and a b
  have h2 := add_eq_xor_add_two_mul_and (a ^^^ b) c
  have hpq : (p &&& q) = 0 := and_p_and_xor_p_eq_zero a b c
  have hpadd : p + q = p ||| q := (or_eq_add_of_and_eq_zero p q hpq).symm
  have hcarry : csaCarry a b c = p ||| q := csaCarry_eq a b c
  have hsum : csaSum a b c = (a ^^^ b) ^^^ c := rfl
  rw [hsum, hcarry, ← hpadd]
  omega



theorem mul_mod_drop (k x w : Nat) :
    (k * (x % 2 ^ w)) % (k * 2 ^ w) = (k * x) % (k * 2 ^ w) := by
  have hx := Nat.div_add_mod x (2 ^ w)
  have h : k * x = k * (x % 2 ^ w) + (x / 2 ^ w) * (k * 2 ^ w) := by
    calc
      k * x = k * (2 ^ w * (x / 2 ^ w) + x % 2 ^ w) := by rw [hx]
      _ = k * (2 ^ w * (x / 2 ^ w)) + k * (x % 2 ^ w) := by rw [Nat.mul_add]
      _ = k * (x % 2 ^ w) + (x / 2 ^ w) * (k * 2 ^ w) := by ac_rfl
  rw [h, Nat.add_mul_mod_self_right]

theorem csa_mod (a b c W : Nat) (hW : 1 ≤ W) :
    (csaSum a b c + 2 * (csaCarry a b c % 2 ^ (W - 1))) % 2 ^ W
      = (a + b + c) % 2 ^ W := by
  have hcorr := csa_correct a b c
  have hC := Nat.div_add_mod (csaCarry a b c) (2 ^ (W - 1))
  have hWpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
    have h := Nat.pow_succ 2 (W - 1)
    have hW' : (W - 1).succ = W := by omega
    rw [hW'] at h
    calc
      2 ^ W = 2 ^ (W - 1) * 2 := by rw [← h]
      _ = 2 * 2 ^ (W - 1) := by ac_rfl
  have hrew : a + b + c
      = (csaSum a b c + 2 * (csaCarry a b c % 2 ^ (W - 1)))
        + (csaCarry a b c / 2 ^ (W - 1)) * 2 ^ W := by
    calc
      a + b + c = csaSum a b c + 2 * csaCarry a b c := hcorr
      _ = csaSum a b c
          + 2 * (2 ^ (W - 1) * (csaCarry a b c / 2 ^ (W - 1))
            + csaCarry a b c % 2 ^ (W - 1)) := by rw [hC]
      _ = csaSum a b c + 2 * (csaCarry a b c % 2 ^ (W - 1))
          + (csaCarry a b c / 2 ^ (W - 1)) * 2 ^ W := by
            rw [hWpow, Nat.mul_add]
            ac_rfl
  rw [hrew, Nat.add_mul_mod_self_right]



end FDivV7


namespace FDivV7

theorem csa_trunc (a b c W : Nat) (hW : 1 ≤ W) :
    FDivV7.csaSum a b c
      + 2 * (FDivV7.csaCarry a b c % 2 ^ (W - 1))
      + (FDivV7.csaCarry a b c / 2 ^ (W - 1)) * 2 ^ W
      = a + b + c := by
  have hcorr := FDivV7.csa_correct a b c
  have hC := Nat.div_add_mod (FDivV7.csaCarry a b c) (2 ^ (W - 1))
  have hWpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
    have h := Nat.pow_succ 2 (W - 1)
    have hW' : (W - 1).succ = W := by omega
    rw [hW'] at h
    calc
      2 ^ W = 2 ^ (W - 1) * 2 := by rw [← h]
      _ = 2 * 2 ^ (W - 1) := by ac_rfl
  calc
    FDivV7.csaSum a b c
        + 2 * (FDivV7.csaCarry a b c % 2 ^ (W - 1))
        + (FDivV7.csaCarry a b c / 2 ^ (W - 1)) * 2 ^ W
        = FDivV7.csaSum a b c
          + 2 * (2 ^ (W - 1) * (FDivV7.csaCarry a b c / 2 ^ (W - 1))
            + FDivV7.csaCarry a b c % 2 ^ (W - 1)) := by
          rw [hWpow, Nat.mul_add]
          ac_rfl
    _ = FDivV7.csaSum a b c + 2 * FDivV7.csaCarry a b c := by rw [hC]
    _ = a + b + c := hcorr.symm

theorem csaSum_lt (a b c W : Nat) (ha : a < 2 ^ W) (hb : b < 2 ^ W)
    (hc : c < 2 ^ W) : FDivV7.csaSum a b c < 2 ^ W := by
  unfold FDivV7.csaSum
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ha hb) hc

theorem csaCarry_lt (a b c W : Nat) (_ha : a < 2 ^ W) (hb : b < 2 ^ W)
    (hc : c < 2 ^ W) : FDivV7.csaCarry a b c < 2 ^ W := by
  unfold FDivV7.csaCarry
  have hab : (a &&& b) < 2 ^ W := Nat.and_lt_two_pow a hb
  have hac : (a &&& c) < 2 ^ W := Nat.and_lt_two_pow a hc
  have hbc : (b &&& c) < 2 ^ W := Nat.and_lt_two_pow b hc
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow hab hac) hbc

end FDivV7

namespace FDivV7

theorem r2InitialRep (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    ∃ k : Int, (FDivV7.initSum f a b : Int)
      + 2 * (FDivV7.initCarry f a b : Int)
      = ((FDivV3.manActual f a : Int) - (FDivV3.manActual f b : Int))
        + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let W := FDivV7.csaWidth f
  let M := 2 ^ W
  have hm : 1 ≤ f.mBits := hf.2
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBM : B < M := by
    dsimp [M, W, FDivV7.csaWidth]
    have : 2 ^ (f.mBits + 1) ≤ 2 ^ (f.mBits + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hW1 : 1 ≤ W := by dsimp [W, FDivV7.csaWidth]; omega
  let t := FDivV7.csaCarry A (M - 1 - B) 1 / 2 ^ (W - 1)
  have htr := FDivV7.csa_trunc A (M - 1 - B) 1 W hW1
  have hAplus : A + (M - 1 - B) + 1 = A + M - B := by omega
  have htr' : FDivV7.csaSum A (M - 1 - B) 1
      + 2 * (FDivV7.csaCarry A (M - 1 - B) 1 % 2 ^ (W - 1))
      + t * M = A + M - B := by
    simpa [t, M, W] using htr.trans hAplus
  have hX : (FDivV7.initSum f a b : Int)
      + 2 * (FDivV7.initCarry f a b : Int) + (t : Int) * (M : Int)
      = (A : Int) + (M : Int) - (B : Int) := by
    have hcast : (FDivV7.csaSum A (M - 1 - B) 1 : Int)
        + 2 * ((FDivV7.csaCarry A (M - 1 - B) 1 % 2 ^ (W - 1)) : Int)
        + (t : Int) * (M : Int)
        = (A : Int) + (M : Int) - (B : Int) := by
      have hMcast : ((A + M - B : Nat) : Int)
          = (A : Int) + (M : Int) - (B : Int) := by
        rw [Int.ofNat_sub (by omega : B ≤ A + M)]
        omega
      have h := congrArg (fun x : Nat => (x : Int)) htr'
      simpa [hMcast, Int.natCast_add, Int.natCast_mul] using h
    simpa [FDivV7.initSum, FDivV7.initCarry, A, B, W, M] using hcast
  dsimp [A, B, W, M] at *
  refine ⟨1 - (t : Int), ?_⟩
  rw [Int.sub_mul, Int.one_mul]
  omega

end FDivV7
end Fpu

namespace Fpu
namespace FDivV7

theorem r2InitialRange (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    -((FDivV3.manActual f b : Nat) : Int) ≤
        (FDivV3.manActual f a : Int) - (FDivV3.manActual f b : Int)
      ∧ (FDivV3.manActual f a : Int) - (FDivV3.manActual f b : Int)
        < (FDivV3.manActual f b : Int) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  have hm : 1 ≤ f.mBits := hf.2
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2 : 2 ^ f.mBits * 2 ≤ B * 2 := Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by simpa [hp] using hA.2
    omega
  omega


end FDivV7

namespace FDivV7

theorem two_pow_csaWidth (f : Format) :
    2 ^ (FDivV7.csaWidth f) = 2 * 2 ^ (FDivV7.csaWidth f - 1) := by
  let W := FDivV7.csaWidth f
  change 2 ^ W = 2 * 2 ^ (W - 1)
  have hWpos : 1 ≤ W := by dsimp [W, FDivV7.csaWidth]; omega
  have h := Nat.pow_succ 2 (W - 1)
  have hW' : (W - 1).succ = W := by omega
  rw [hW'] at h
  calc
    2 ^ W = 2 ^ (W - 1) * 2 := by rw [← h]
    _ = 2 * 2 ^ (W - 1) := by ac_rfl

theorem sumShift_eq (f : Format) (S : Nat) :
    2 * S = FDivV7.sumShift f S
      + (S / 2 ^ (FDivV7.csaWidth f - 1)) * 2 ^ (FDivV7.csaWidth f) := by
  let W := FDivV7.csaWidth f
  have h := Nat.div_add_mod S (2 ^ (W - 1))
  unfold FDivV7.sumShift
  rw [two_pow_csaWidth f]
  calc
    2 * S = 2 * (2 ^ (W - 1) * (S / 2 ^ (W - 1)) + S % 2 ^ (W - 1)) := by rw [h]
    _ = 2 * (S % 2 ^ (W - 1)) + (S / 2 ^ (W - 1)) * (2 * 2 ^ (W - 1)) := by
      rw [Nat.mul_add]; ac_rfl

theorem two_pow_csaWidth_four (f : Format) :
    2 ^ (FDivV7.csaWidth f) = 4 * 2 ^ (FDivV7.csaWidth f - 2) := by
  let W := FDivV7.csaWidth f
  change 2 ^ W = 4 * 2 ^ (W - 2)
  have hWpos : 2 ≤ W := by dsimp [W, FDivV7.csaWidth]; omega
  have h1 := Nat.pow_succ 2 (W - 2)
  have hW1 : (W - 2).succ = W - 1 := by omega
  rw [hW1] at h1
  have h2 := Nat.pow_succ 2 (W - 1)
  have hW2 : (W - 1).succ = W := by dsimp [W]; omega
  rw [hW2] at h2
  rw [show 2 ^ W = 2 ^ (W - 1) * 2 by rw [← h2], h1]
  rw [show (4 : Nat) = 2 * 2 by rfl]
  ac_rfl

theorem carryShift_eq (f : Format) (C : Nat) :
    4 * C = FDivV7.carryShift f C
      + (C / 2 ^ (FDivV7.csaWidth f - 2)) * 2 ^ (FDivV7.csaWidth f) := by
  let W := FDivV7.csaWidth f
  have h := Nat.div_add_mod C (2 ^ (W - 2))
  unfold FDivV7.carryShift
  rw [two_pow_csaWidth_four f]
  calc
    4 * C = 4 * (2 ^ (W - 2) * (C / 2 ^ (W - 2)) + C % 2 ^ (W - 2)) := by rw [h]
    _ = 4 * (C % 2 ^ (W - 2)) + (C / 2 ^ (W - 2)) * (4 * 2 ^ (W - 2)) := by
      rw [Nat.mul_add]; ac_rfl


end FDivV7

namespace FDivV7

theorem r2Update_spec (f : Format) (hf : f.Valid) (B : Nat)
    (hBM : B < 2 ^ FDivV7.csaWidth f)
    (S C : Nat) (_hS : S < 2 ^ FDivV7.csaWidth f)
    (_hC : C < 2 ^ (FDivV7.csaWidth f - 1))
    (q : Int) (hq : q = 1 ∨ q = 0 ∨ q = -1)
    (r k : Int)
    (hrep : (S : Int) + 2 * (C : Int)
      = r + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) :
    let out := FDivV7.r2Update f B S C q
    let W := FDivV7.csaWidth f
    let M := (2 ^ W : Nat)
    out.1 < M ∧ out.2 < 2 ^ (W - 1)
      ∧ ∃ k' : Int, (out.1 : Int) + 2 * (out.2 : Int)
          = (2 * r - q * (B : Int))
            + k' * (M : Int) := by
  let W := FDivV7.csaWidth f
  let M := 2 ^ W
  let tS := S / 2 ^ (W - 1)
  let tC := C / 2 ^ (W - 2)
  let sshift := FDivV7.sumShift f S
  let cshift := FDivV7.carryShift f C
  let aNat := if q = 1 then sshift + 1 else sshift
  let bNat := if q = 1 then M - 1 - B else if q = -1 then B else 0
  let S' := FDivV7.csaSum aNat cshift bNat
  let Cfull := FDivV7.csaCarry aNat cshift bNat
  let C' := Cfull % 2 ^ (W - 1)
  let tF := Cfull / 2 ^ (W - 1)
  have hW1 : 1 ≤ W := by dsimp [W, FDivV7.csaWidth]; have := hf.2; omega
  have hW2 : 2 ≤ W := by dsimp [W, FDivV7.csaWidth]; have := hf.2; omega
  have hSsum := sumShift_eq f S
  have hCsum := carryShift_eq f C
  have hss : 2 * S = sshift + tS * M := by simpa [W, M, tS, sshift] using hSsum
  have hcc : 4 * C = cshift + tC * M := by simpa [W, M, tC, cshift] using hCsum
  have hrepM : (S : Int) + 2 * (C : Int) = r + k * (M : Int) := by
    simpa [M, W] using hrep
  have hrep2 : 2 * (S : Int) + 4 * (C : Int)
      = 2 * r + 2 * (k * (M : Int)) := by omega
  -- bounds of update operands
  have hshift_lt : sshift < M := by
    change 2 * (S % 2 ^ (FDivV7.csaWidth f - 1)) < 2 ^ (FDivV7.csaWidth f)
    rw [two_pow_csaWidth f]
    have hmod : S % 2 ^ (FDivV7.csaWidth f - 1)
        < 2 ^ (FDivV7.csaWidth f - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    omega
  have hshift_le : sshift + 2 ≤ M := by
    change 2 * (S % 2 ^ (FDivV7.csaWidth f - 1)) + 2
      ≤ 2 ^ (FDivV7.csaWidth f)
    rw [two_pow_csaWidth f]
    have hmod : S % 2 ^ (FDivV7.csaWidth f - 1)
        < 2 ^ (FDivV7.csaWidth f - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    omega
  have hMpos : 0 < M := by
    dsimp [M]; exact Nat.two_pow_pos _
  have hBM' : B < M := by simpa [M, W] using hBM
  have hBle : B ≤ M - 1 := by omega
  have hMb : ((M - 1 - B : Nat) : Int) = (M : Int) - 1 - (B : Int) := by
    rw [Int.ofNat_sub hBle]
    have hM1 : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by
      rw [Int.ofNat_sub hMpos]
      simp
    rw [hM1]
  have hcshift_lt : cshift < M := by
    change 4 * (C % 2 ^ (FDivV7.csaWidth f - 2))
      < 2 ^ (FDivV7.csaWidth f)
    rw [two_pow_csaWidth_four f]
    have hmod : C % 2 ^ (FDivV7.csaWidth f - 2)
        < 2 ^ (FDivV7.csaWidth f - 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
    omega
  have ha_lt : aNat < M := by
    dsimp [aNat]
    by_cases hq1 : q = 1
    · rw [ite_eq_left hq1]
      omega
    · rw [ite_eq_right hq1]
      exact hshift_lt
  have hb_lt : bNat < M := by
    dsimp [bNat]
    rcases hq with rfl | rfl | rfl <;> simp <;> omega
  have hS'lt : S' < M := by
    dsimp [S']
    exact FDivV7.csaSum_lt aNat cshift bNat W ha_lt hcshift_lt hb_lt
  have hC'lt : C' < 2 ^ (W - 1) := by
    dsimp [C']
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have htr := FDivV7.csa_trunc aNat cshift bNat W hW1
  -- exact output unfolds
  have hout : FDivV7.r2Update f B S C q = (S', C') := by
    dsimp [FDivV7.r2Update, S', C', aNat, bNat, cshift, sshift, FDivV7.sumShift,
      FDivV7.carryShift, W, M]
    rfl
  have htr' : (S' : Int) + 2 * (C' : Int) + (tF : Int) * (M : Int)
      = (aNat : Int) + (cshift : Int) + (bNat : Int) := by
    have := congrArg (fun x : Nat => (x : Int)) htr
    simpa [S', C', tF, M, W, Int.natCast_add, Int.natCast_mul] using this
  have hbase : (aNat : Int) + (cshift : Int) + (bNat : Int)
      = 2 * r - q * (B : Int)
        + (2 * k + (if q = 1 then (1 : Int) else 0) - (tS : Int)
            - (tC : Int)) * (M : Int) := by
    rcases hq with rfl | rfl | rfl
    · -- q = 1
      simp [bNat, aNat] at *
      have hssI : (sshift : Int) = 2 * (S : Int) - (tS : Int) * (M : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hss
        simp only [Int.natCast_add, Int.natCast_mul] at h
        omega
      have hccI : (cshift : Int) = 4 * (C : Int) - (tC : Int) * (M : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hcc
        simp only [Int.natCast_add, Int.natCast_mul] at h
        omega
      rw [hssI, hccI]
      simp only [Int.sub_mul, Int.add_mul]
      rw [show (2 : Int) * k * (M : Int) = 2 * (k * (M : Int)) by ac_rfl]
      rw [hMb, Int.one_mul]
      omega
    · -- q = 0
      simp [bNat, aNat] at *
      have hssI : (sshift : Int) = 2 * (S : Int) - (tS : Int) * (M : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hss
        simp only [Int.natCast_add, Int.natCast_mul] at h
        omega
      have hccI : (cshift : Int) = 4 * (C : Int) - (tC : Int) * (M : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hcc
        simp only [Int.natCast_add, Int.natCast_mul] at h
        omega
      rw [hssI, hccI]
      simp only [Int.sub_mul]
      rw [show (2 : Int) * k * (M : Int) = 2 * (k * (M : Int)) by ac_rfl]
      omega
    · -- q = -1
      simp [bNat, aNat] at *
      have hssI : (sshift : Int) = 2 * (S : Int) - (tS : Int) * (M : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hss
        simp only [Int.natCast_add, Int.natCast_mul] at h
        omega
      have hccI : (cshift : Int) = 4 * (C : Int) - (tC : Int) * (M : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hcc
        simp only [Int.natCast_add, Int.natCast_mul] at h
        omega
      rw [hssI, hccI]
      simp only [Int.sub_mul]
      rw [show (2 : Int) * k * (M : Int) = 2 * (k * (M : Int)) by ac_rfl]
      omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hout]; exact hS'lt
  · rw [hout]; exact hC'lt
  · refine ⟨2 * k + (if q = 1 then (1 : Int) else 0) - (tS : Int)
      - (tC : Int) - (tF : Int), ?_⟩
    rw [hout]
    -- drop tF from htr'
    have hS'C : (S' : Int) + 2 * (C' : Int)
        = (aNat : Int) + (cshift : Int) + (bNat : Int) - (tF : Int) * (M : Int) := by
      omega
    rw [hS'C]
    -- relate aNat+bNat pair to sshift+bNat? aNat = sshift + qbit; but bNat for q=1 is M-1-B
    -- use hbase plus adjust qbit M
    have haNat : (aNat : Int)
        = (sshift : Int) + (if q = 1 then (1 : Int) else 0) := by
      dsimp [aNat]
      rcases hq with rfl | rfl | rfl <;> simp
    rw [haNat]
    -- Need show extra terms combine; use hbase and distribute k'*M
    have hkexpand : (2 * k + (if q = 1 then (1 : Int) else 0) - (tS : Int)
        - (tC : Int) - (tF : Int)) * (M : Int)
        = (2 * k + (if q = 1 then (1 : Int) else 0) - (tS : Int)
            - (tC : Int)) * (M : Int) - (tF : Int) * (M : Int) := by
      rw [Int.sub_mul]
    rw [hkexpand]
    omega



end FDivV7

namespace FDivV7

theorem hwFinalResidual_raw (f : Format) (sum carry : Nat) :
    (sum % 2 ^ (f.mBits + 2)
        + 2 * (carry % 2 ^ (f.mBits + 2 - 1))) % 2 ^ (f.mBits + 2)
      = (sum + 2 * carry) % 2 ^ (f.mBits + 2) := by
  let w := f.mBits + 2
  have hw : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have h := Nat.pow_succ 2 (w - 1)
    have hw' : (w - 1).succ = w := by
      dsimp [w]
    rw [hw'] at h
    calc
      2 ^ w = 2 ^ (w - 1) * 2 := by rw [← h]
      _ = 2 * 2 ^ (w - 1) := by ac_rfl
  have hcarry : (2 * (carry % 2 ^ (w - 1))) % 2 ^ w
      = (2 * carry) % 2 ^ w := by
    simpa [hw] using FDivV7.mul_mod_drop 2 carry (w - 1)
  have h1 : (sum % 2 ^ w + 2 * (carry % 2 ^ (w - 1))) % 2 ^ w
      = (sum % 2 ^ w + (2 * (carry % 2 ^ (w - 1))) % 2 ^ w) % 2 ^ w := by
    rw [Nat.add_mod, Nat.mod_mod]
  rw [h1, hcarry]
  exact (Nat.add_mod sum (2 * carry) (2 ^ w)).symm


end FDivV7

namespace FDivV7

theorem csaWidth_pow (f : Format) (hf : f.Valid) :
    2 ^ FDivV7.csaWidth f = 16 * FDivV7.u f := by
  let m := f.mBits
  have hm : 1 ≤ m := hf.2
  dsimp [FDivV7.csaWidth, FDivV7.u, m]
  have h : f.mBits + 3 = (f.mBits - 1) + 4 := by omega
  rw [h, Nat.pow_add]
  rw [show (16 : Nat) = 2 ^ 4 by rfl]
  ac_rfl

theorem digit_mem (e : Int) :
    FDivV7.digitFromEstimate e = 1 ∨ FDivV7.digitFromEstimate e = 0
      ∨ FDivV7.digitFromEstimate e = -1 := by
  unfold FDivV7.digitFromEstimate
  by_cases h1 : 0 ≤ e
  · left; simp [h1]
  · by_cases h2 : e < -1
    · right; right; simp [h1, h2]
    · right; left; simp [h1, h2]

theorem r2Step_spec (f : Format) (hf : f.Valid) (B sum carry pos neg : Nat)
    (hBM : B < 2 ^ FDivV7.csaWidth f)
    (hB2 : 2 * FDivV7.u f ≤ B) (hB4 : B < 4 * FDivV7.u f)
    (hS : sum < 2 ^ FDivV7.csaWidth f)
    (hC : carry < 2 ^ (FDivV7.csaWidth f - 1))
    (r k : Int)
    (hrep : (sum : Int) + 2 * (carry : Int)
      = r + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int))
    (hrlo : -((B : Nat) : Int) ≤ r) (hrhi : r < (B : Int)) :
    let q := FDivV7.digitFromEstimate (FDivV7.estimate f sum carry)
    let out := FDivV7.r2Step f B sum carry pos neg
    out.1 < 2 ^ FDivV7.csaWidth f ∧
      out.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
      -((B : Nat) : Int) ≤ 2 * r - q * (B : Int) ∧
      2 * r - q * (B : Int) < (B : Int) ∧
      (∃ k' : Int, (out.1 : Int) + 2 * (out.2.1 : Int)
        = (2 * r - q * (B : Int)) + k' * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) ∧
      ((out.2.2.1 : Int) - (out.2.2.2 : Int))
        = 2 * ((pos : Int) - (neg : Int)) + q := by
  intro q out
  have hqmem := digit_mem (FDivV7.estimate f sum carry)
  have hq : q = 1 ∨ q = 0 ∨ q = -1 := by simpa [q] using hqmem
  have hC2 : 2 * carry < 2 ^ FDivV7.csaWidth f := by
    rw [two_pow_csaWidth f]
    exact Nat.mul_lt_mul_of_pos_left hC (by omega)
  have hdigit := FDivV7.estimate_digit_legal (FDivV7.u f)
    (2 ^ FDivV7.csaWidth f) B (Nat.two_pow_pos _) (csaWidth_pow f hf)
    hB2 hB4 sum carry r hS hC2 ⟨k, by simpa using hrep⟩ hrlo hrhi
  have hleg := hdigit
  have hup := FDivV7.r2Update_spec f hf B hBM sum carry hS hC q hq r k hrep
  have hout : out = ((FDivV7.r2Update f B sum carry q).1,
      ((FDivV7.r2Update f B sum carry q).2,
        (2 * pos + (if q = 1 then 1 else 0),
         2 * neg + (if q = -1 then 1 else 0)))) := by
    dsimp [out, FDivV7.r2Step, q]
  refine ⟨?_, ?_, hleg.1, hleg.2, ?_, ?_⟩
  · rw [hout]; exact hup.1
  · rw [hout]; exact hup.2.1
  · rw [hout]
    obtain ⟨k', hk'⟩ := hup.2.2
    exact ⟨k', hk'⟩
  · rw [hout]
    rcases hq with hq1 | hq0 | hqm1
    · rw [hq1]; simp; omega
    · rw [hq0]; simp; omega
    · rw [hqm1]; simp; omega


end FDivV7

namespace FDivV7

theorem signedBits_eq_bmod (w : Nat) (x : Nat) (hw : 1 ≤ w) :
    FDivV7.signedBits w x = Int.bmod (x : Int) (2 ^ w) := by
  unfold FDivV7.signedBits
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have h := Nat.pow_succ 2 (w - 1)
    have hw' : (w - 1).succ = w := by omega
    rw [hw'] at h
    calc
      2 ^ w = 2 ^ (w - 1) * 2 := by rw [← h]
      _ = 2 * 2 ^ (w - 1) := by ac_rfl
  have hpowInt : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by norm_cast
  have hpowI : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    exact_mod_cast hpow
  have hMpos : 0 < 2 ^ w := Nat.two_pow_pos _
  have hHpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have hMhalf : (((2 ^ w : Nat) : Int) / 2) = ((2 ^ (w - 1) : Nat) : Int) := by
    have h2 : (2 : Int) = ((2 : Nat) : Int) := rfl
    rw [h2, ← Int.natCast_ediv]
    congr 1
    rw [hpow]
    exact Nat.mul_div_right _ (by omega)
  have hHalfPlus : (((2 ^ w : Nat) : Int) + 1) / 2 = ((2 ^ (w - 1) : Nat) : Int) := by
    have hnum : ((2 ^ w : Nat) : Int) + 1 = ((2 ^ w + 1 : Nat) : Int) := by
      rw [Int.natCast_add]; simp
    have h2 : (2 : Int) = ((2 : Nat) : Int) := rfl
    rw [hnum, h2, ← Int.natCast_ediv]
    congr 1
    apply Nat.div_eq_of_lt_le
    · rw [hpow]; omega
    · rw [hpow]; omega
  symm
  apply (Int.bmod_eq_iff hMpos).mpr
  rw [hMhalf, hHalfPlus]
  by_cases hraw : x % 2 ^ w < 2 ^ (w - 1)
  · simp only [hraw, ite_true]
    constructor
    · have hpos : (0 : Int) ≤ ((x % 2 ^ w : Nat) : Int) := by exact_mod_cast Nat.zero_le _
      have hHnonneg : (0 : Int) ≤ ((2 ^ (w - 1) : Nat) : Int) := by exact_mod_cast Nat.zero_le _
      omega
    constructor
    · exact_mod_cast hraw
    · have hdvd := (Int.dvd_emod_sub_self (x := (x : Int)) (m := ((2 ^ w : Nat) : Int)))
      simpa [Int.natCast_emod] using hdvd
  · simp only [hraw, ite_false]
    rw [hpowInt]
    constructor
    · have hge : 2 ^ (w - 1) ≤ x % 2 ^ w := by omega
      have hcast : ((2 ^ (w - 1) : Nat) : Int) ≤ ((x % 2 ^ w : Nat) : Int) := by exact_mod_cast hge
      omega
    constructor
    · have hlt : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ hMpos
      have hcast : ((x % 2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast hlt
      have hHnonneg : (0 : Int) ≤ ((2 ^ (w - 1) : Nat) : Int) := by exact_mod_cast Nat.zero_le _
      omega
    · have hdvd := (Int.dvd_emod_sub_self (x := (x : Int)) (m := ((2 ^ w : Nat) : Int)))
      have hdvd' : ((2 ^ w : Nat) : Int) ∣ ((x % 2 ^ w : Nat) : Int) - (x : Int) := by
        simpa [Int.natCast_emod] using hdvd
      have hdvdM : ((2 ^ w : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) := Int.dvd_refl _
      have hsub := Int.dvd_sub hdvd' hdvdM
      have heq : ((x % 2 ^ w : Nat) : Int) - ((2 ^ w : Nat) : Int) - (x : Int)
          = ((x % 2 ^ w : Nat) : Int) - (x : Int) - ((2 ^ w : Nat) : Int) := by omega
      rwa [heq]


end FDivV7

namespace FDivV7

theorem hwFinalResidual_eq (f : Format) (hf : f.Valid)
    (B sum carry : Nat) (r k : Int)
    (hB4 : B < 4 * FDivV7.u f)
    (_hS : sum < 2 ^ FDivV7.csaWidth f)
    (_hC : carry < 2 ^ (FDivV7.csaWidth f - 1))
    (hrlo : -((B : Nat) : Int) ≤ r) (hrhi : r < (B : Int))
    (hrep : (sum : Int) + 2 * (carry : Int)
      = r + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) :
    FDivV7.hwFinalResidual f sum carry = r := by
  let w := f.mBits + 2
  let M2 := 2 ^ w
  have hm : 1 ≤ f.mBits := hf.2
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hM2pos : 0 < M2 := Nat.two_pow_pos _
  have hraw := FDivV7.hwFinalResidual_raw f sum carry
  have hM2eq : M2 = 2 * 2 ^ (f.mBits + 1) := by
    dsimp [M2, w]
    rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
    ac_rfl
  have hM2half : M2 / 2 = 2 ^ (f.mBits + 1) := by
    rw [hM2eq, Nat.mul_div_right _ (by omega)]
  have hM2halfPlus : (M2 + 1) / 2 = 2 ^ (f.mBits + 1) := by
    apply Nat.div_eq_of_lt_le
    · rw [hM2eq]; omega
    · rw [hM2eq]; omega
  have hu4 : 4 * FDivV7.u f = 2 ^ (f.mBits + 1) := by
    dsimp [FDivV7.u]
    have h : f.mBits + 1 = (f.mBits - 1) + 2 := by omega
    rw [h, Nat.pow_add]
    rw [show (4 : Nat) = 2 ^ 2 by rfl]
    ac_rfl
  have hBhalf : B < 2 ^ (f.mBits + 1) := by omega
  have hM : ((2 ^ FDivV7.csaWidth f : Nat) : Int)
      = 2 * (M2 : Int) := by
    dsimp [M2, w]
    have hnat : 2 ^ FDivV7.csaWidth f = 2 * 2 ^ (f.mBits + 2) := by
      dsimp [FDivV7.csaWidth]
      rw [show f.mBits + 3 = (f.mBits + 2) + 1 by omega, Nat.pow_succ]
      ac_rfl
    exact_mod_cast hnat
  have hX : ((sum + 2 * carry : Nat) : Int)
      = r + (2 * k) * (M2 : Int) := by
    have hXint : ((sum + 2 * carry : Nat) : Int)
        = (sum : Int) + 2 * (carry : Int) := by
      rw [Int.natCast_add, Int.natCast_mul]
      norm_cast
    rw [hXint, hrep, hM]
    rw [← Int.mul_assoc k 2 (M2 : Int), Int.mul_comm k 2]

  change FDivV7.signedBits (f.mBits + 2)
    ((sum % 2 ^ (f.mBits + 2)
        + 2 * (carry % 2 ^ (f.mBits + 2 - 1))) % 2 ^ (f.mBits + 2)) = r
  rw [FDivV7.hwFinalResidual_raw f sum carry]
  change FDivV7.signedBits w ((sum + 2 * carry) % M2) = r
  rw [FDivV7.signedBits_eq_bmod w ((sum + 2 * carry) % M2) hw]
  rw [Int.natCast_emod (sum + 2 * carry) M2]
  rw [Int.emod_bmod]
  rw [hX]
  rw [Int.add_mul_bmod_self_right]
  have hrange1 : -((M2 / 2 : Nat) : Int) ≤ r := by
    have h2 : ((M2 / 2 : Nat) : Int) = ((2 ^ (f.mBits + 1) : Nat) : Int) := by
      rw [hM2half]
    have hB : (B : Int) < ((2 ^ (f.mBits + 1) : Nat) : Int) := by exact_mod_cast hBhalf
    omega
  have hrange2 : r < (((M2 + 1) / 2 : Nat) : Int) := by
    have h2 : (((M2 + 1) / 2 : Nat) : Int) = ((2 ^ (f.mBits + 1) : Nat) : Int) := by
      rw [hM2halfPlus]
    have hB : (B : Int) < ((2 ^ (f.mBits + 1) : Nat) : Int) := by exact_mod_cast hBhalf
    omega
  exact Int.bmod_eq_of_le hrange1 hrange2


end FDivV7

namespace FDivV7

theorem accum_step (P B r S S1 q r1 : Int)
    (hP : P = S * B + r) (hpos : S1 = 2 * S + q)
    (hq : q = 1 ∨ q = 0 ∨ q = -1) (hr1 : r1 = 2 * r - q * B) :
    2 * P = S1 * B + r1 := by
  rcases hq with rfl | rfl | rfl <;> rw [hP, hpos, hr1] <;>
    simp only [Int.add_mul, Int.mul_assoc, Int.one_mul, Int.zero_mul,
      Int.add_zero] <;> omega

theorem r2Loop_spec (f : Format) (hf : f.Valid) (B : Nat)
    (hBM : B < 2 ^ FDivV7.csaWidth f)
    (hB2 : 2 * FDivV7.u f ≤ B) (hB4 : B < 4 * FDivV7.u f) :
    ∀ (n : Nat) (sum carry pos neg : Nat) (P r k : Int),
    sum < 2 ^ FDivV7.csaWidth f →
    carry < 2 ^ (FDivV7.csaWidth f - 1) →
    (sum : Int) + 2 * (carry : Int)
      = r + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int) →
    -((B : Nat) : Int) ≤ r → r < (B : Int) →
    P = ((pos : Int) - (neg : Int)) * (B : Int) + r →
    1 ≤ (pos : Int) - (neg : Int) →
    let out := FDivV7.r2Loop f B n (sum, carry, pos, neg)
    out.1 < 2 ^ FDivV7.csaWidth f ∧
      out.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
      ∃ r' k' : Int,
        -((B : Nat) : Int) ≤ r' ∧ r' < (B : Int) ∧
        (out.1 : Int) + 2 * (out.2.1 : Int)
          = r' + k' * ((2 ^ FDivV7.csaWidth f : Nat) : Int) ∧
        1 ≤ (out.2.2.1 : Int) - (out.2.2.2 : Int) ∧
        P * ((2 ^ n : Nat) : Int)
          = ((out.2.2.1 : Int) - (out.2.2.2 : Int)) * (B : Int) + r' := by
  intro n
  induction n with
  | zero =>
      intro sum carry pos neg P r k hS hC hrep hrlo hrhi hP hSacc
      refine ⟨hS, hC, r, k, hrlo, hrhi, hrep, hSacc, ?_⟩
      simpa [FDivV7.r2Loop] using hP
  | succ n ih =>
      intro sum carry pos neg P r k hS hC hrep hrlo hrhi hP hSacc
      let q := FDivV7.digitFromEstimate (FDivV7.estimate f sum carry)
      let st1 := FDivV7.r2Step f B sum carry pos neg
      let r1 := 2 * r - q * (B : Int)
      have hstep := FDivV7.r2Step_spec f hf B sum carry pos neg hBM hB2 hB4
        hS hC r k hrep hrlo hrhi
      have hspec : st1.1 < 2 ^ FDivV7.csaWidth f ∧
          st1.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
          -((B : Nat) : Int) ≤ r1 ∧ r1 < (B : Int) ∧
          (∃ k' : Int, (st1.1 : Int) + 2 * (st1.2.1 : Int)
            = r1 + k' * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) ∧
          ((st1.2.2.1 : Int) - (st1.2.2.2 : Int))
            = 2 * ((pos : Int) - (neg : Int)) + q := by
        simpa [st1, r1] using hstep
      obtain ⟨hS1, hC1, hr1lo, hr1hi, hrep1, hpos1⟩ := hspec
      obtain ⟨k1, hrep1'⟩ := hrep1
      have hqmem : q = 1 ∨ q = 0 ∨ q = -1 := by
        simpa [q] using FDivV7.digit_mem (FDivV7.estimate f sum carry)
      have hSacc1 : 1 ≤ (st1.2.2.1 : Int) - (st1.2.2.2 : Int) := by
        rcases hqmem with hq | hq | hq <;> rw [hpos1, hq] <;> omega
      have hP1 : 2 * P = ((st1.2.2.1 : Int) - (st1.2.2.2 : Int)) * (B : Int) + r1 := by
        exact accum_step P (B : Int) r ((pos : Int) - (neg : Int))
          ((st1.2.2.1 : Int) - (st1.2.2.2 : Int)) q r1 hP hpos1 hqmem rfl
      have hIH := ih st1.1 st1.2.1 st1.2.2.1 st1.2.2.2 (2 * P) r1 k1
        hS1 hC1 hrep1' hr1lo hr1hi hP1 hSacc1
      -- unfold r2Loop one step and use IH
      simpa [FDivV7.r2Loop, st1, Nat.pow_succ, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hIH


end FDivV7

namespace FDivV7

theorem four_u_eq (f : Format) (hf : f.Valid) :
    4 * FDivV7.u f = 2 ^ (f.mBits + 1) := by
  dsimp [FDivV7.u]
  have h : f.mBits + 1 = (f.mBits - 1) + 2 := by have := hf.2; omega
  rw [h, Nat.pow_add]
  rw [show (4 : Nat) = 2 ^ 2 by rfl]
  ac_rfl

theorem hwComputed (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV7.hwWordNat f a b = FDivV3.quotient f a b
      ∧ FDivV7.hwRemainderNonZero f a b =
        decide (FDivV3.manActual f a * 2 ^ (f.mBits + 2)
          % FDivV3.manActual f b ≠ 0) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let N := FDivV7.digitCount f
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
  have hBM : B < M := by
    dsimp [M, W, FDivV7.csaWidth]
    have : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 3) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2' : 2 ^ f.mBits * 2 ≤ B * 2 := Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by simpa [hp] using hA.2
    omega
  have hAM : A < M := by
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
  let st := FDivV7.r2Loop f B N
    (FDivV7.initSum f a b, FDivV7.initCarry f a b, 1, 0)
  have hloop := FDivV7.r2Loop_spec f hf B hBM hB2 hB4 N
    (FDivV7.initSum f a b) (FDivV7.initCarry f a b) 1 0 (A : Int)
    ((A : Int) - (B : Int)) k0 hS0 hC0 (by simpa [A, B, M, W] using hk0)
    hr0.1 hr0.2 hP0 hSacc0
  have hloop' : st.1 < M ∧ st.2.1 < 2 ^ (W - 1) ∧
      ∃ r' k' : Int, -((B : Nat) : Int) ≤ r' ∧ r' < (B : Int) ∧
        (st.1 : Int) + 2 * (st.2.1 : Int) = r' + k' * (M : Int) ∧
        1 ≤ (st.2.2.1 : Int) - (st.2.2.2 : Int) ∧
        (A : Int) * ((2 ^ N : Nat) : Int)
          = ((st.2.2.1 : Int) - (st.2.2.2 : Int)) * (B : Int) + r' := by
    simpa [st, W, M] using hloop
  obtain ⟨hSout, hCout, r', k', hrlo, hrhi, hrep, hSacc, hP⟩ := hloop'
  have hfinal := FDivV7.hwFinalResidual_eq f hf B st.1 st.2.1 r' k' hB4 hSout hCout
    hrlo hrhi hrep
  have hconv := FDivV7.word_from_invariant A B N r'
    ((st.2.2.1 : Int) - (st.2.2.2 : Int)) hBpos hrlo hrhi hSacc hP.symm
  constructor
  · have hhw : FDivV7.hwWordNat f a b
        = Int.toNat (((st.2.2.1 : Int) - (st.2.2.2 : Int))
          - (if FDivV7.hwFinalResidual f st.1 st.2.1 < 0 then (1 : Int) else 0)) := by
      rfl
    rw [hhw, hfinal, hconv.1]
    rw [FDivV3.quotient_eq f hf a b ha hb]
    simp [A, B, N, FDivV7.digitCount]
  · have hrem : FDivV7.hwRemainderNonZero f a b
        = (decide (FDivV7.hwFinalResidual f st.1 st.2.1 ≠ 0)
          && decide (FDivV7.hwFinalResidual f st.1 st.2.1 ≠ -(B : Int))) := by
      rfl
    rw [hrem, hfinal, hconv.2]
    simp [A, B, N, FDivV7.digitCount]


theorem hwWordNat_eq_wordNat (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV7.hwWordNat f a b = FDivV7.wordNat f a b
      ∧ FDivV7.hwRemainderNonZero f a b = FDivV7.remainderNonZero f a b := by
  have h1 := FDivV7.hwComputed f hf a b ha hb
  have h2 := FDivV7.step2_eq f hf a b ha hb
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩



theorem hwWordNat_eq_v6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV7.hwWordNat f a b = FDivV6.wordNat f a b
      ∧ FDivV7.hwRemainderNonZero f a b = FDivV6.remainderNonZero f a b := by
  have h1 := FDivV7.hwComputed f hf a b ha hb
  have h2 := FDivV6.step2_eq f hf a b ha hb
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

theorem hwModel_finiteResult_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV7.finiteResult f a b rm = FDivV6.finiteResult f a b rm := by
  have hword : FDivV7.hwWord f a b = FDivV6.word f a b := by
    unfold FDivV7.hwWord FDivV6.word
    rw [(FDivV7.hwWordNat_eq_v6 f hf a b ha hb).1]
  have hrem : FDivV7.hwRemainderNonZero f a b = FDivV6.remainderNonZero f a b :=
    (FDivV7.hwWordNat_eq_v6 f hf a b ha hb).2
  simp [FDivV7.finiteResult, FDivV6.finiteResult,
    FDivV7.overflowOf, FDivV6.overflowOf,
    FDivV7.expDivAdjAfterPlus, FDivV6.expDivAdjAfterPlus,
    FDivV7.resExpOf, FDivV6.resExpOf,
    FDivV7.resManFinalOf, FDivV6.resManFinalOf,
    FDivV7.carryAfterPlusOf, FDivV6.carryAfterPlusOf,
    FDivV7.incrementOf, FDivV6.incrementOf,
    FDivV7.resManAfterShift, FDivV6.resManAfterShift,
    FDivV7.roundBitAfterShift, FDivV6.roundBitAfterShift,
    FDivV7.stickyBitAfterShift, FDivV6.stickyBitAfterShift,
    FDivV7.expDivAdjAfterShift, FDivV6.expDivAdjAfterShift,
    FDivV7.expAdj, FDivV6.expAdj,
    FDivV7.outputSubnormal, FDivV6.outputSubnormal,
    FDivV7.rightShift, FDivV6.rightShift,
    FDivV7.normalizedQ, FDivV6.normalizedQ,
    FDivV7.step3Man, FDivV6.step3Man,
    FDivV7.oldRoundBit, FDivV6.oldRoundBit,
    FDivV7.oldStickyBit, FDivV6.oldStickyBit,
    FDivV7.msb, FDivV6.msb,
    hword, hrem]


theorem hwModel_flags_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FDivV7.flags f a b rm tm = FDivV6.flags f a b rm tm := by
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · have hfinA : f.isFiniteNonzeroB a = true := (Bool.and_eq_true_iff.mp hfin).1
    have hfinB : f.isFiniteNonzeroB b = true := (Bool.and_eq_true_iff.mp hfin).2
    have ha : f.isFiniteNonzero a := (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
    have hb : f.isFiniteNonzero b := (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
    have hword : FDivV7.hwWord f a b = FDivV6.word f a b := by
      unfold FDivV7.hwWord FDivV6.word
      rw [(FDivV7.hwWordNat_eq_v6 f hf a b ha hb).1]
    have hrem : FDivV7.hwRemainderNonZero f a b = FDivV6.remainderNonZero f a b :=
      (FDivV7.hwWordNat_eq_v6 f hf a b ha hb).2
    have hmsb : FDivV7.msb f a b = FDivV6.msb f a b := by
      simp [FDivV7.msb, FDivV6.msb, hword]
    have hstep3 : FDivV7.step3Man f a b = FDivV6.step3Man f a b := by
      simp [FDivV7.step3Man, FDivV6.step3Man, hword]
    have hnorm : FDivV7.normalizedQ f a b = FDivV6.normalizedQ f a b := by
      simp [FDivV7.normalizedQ, FDivV6.normalizedQ, hstep3]
    have holdRound : FDivV7.oldRoundBit f a b = FDivV6.oldRoundBit f a b := by
      simp [FDivV7.oldRoundBit, FDivV6.oldRoundBit, hword]
    have holdSticky : FDivV7.oldStickyBit f a b = FDivV6.oldStickyBit f a b := by
      simp [FDivV7.oldStickyBit, FDivV6.oldStickyBit, hword, hrem, hmsb]
    have hexpAdj : FDivV7.expAdj f a b = FDivV6.expAdj f a b := by
      simp [FDivV7.expAdj, FDivV6.expAdj, hmsb]
    have houtSub : FDivV7.outputSubnormal f a b = FDivV6.outputSubnormal f a b := by
      simp [FDivV7.outputSubnormal, FDivV6.outputSubnormal, hexpAdj]
    have hrshift : FDivV7.rightShift f a b = FDivV6.rightShift f a b := by
      simp [FDivV7.rightShift, FDivV6.rightShift, houtSub, hexpAdj]
    have hresManShift : FDivV7.resManAfterShift f a b = FDivV6.resManAfterShift f a b := by
      simp [FDivV7.resManAfterShift, FDivV6.resManAfterShift, houtSub, hnorm, hrshift, hstep3]
    have hroundShift : FDivV7.roundBitAfterShift f a b = FDivV6.roundBitAfterShift f a b := by
      simp [FDivV7.roundBitAfterShift, FDivV6.roundBitAfterShift, houtSub, hnorm, hrshift, holdRound]
    have hstickyShift : FDivV7.stickyBitAfterShift f a b = FDivV6.stickyBitAfterShift f a b := by
      simp [FDivV7.stickyBitAfterShift, FDivV6.stickyBitAfterShift, houtSub, hnorm,
        hrshift, holdRound, holdSticky]
    have hexpAdjust : FDivV7.expDivAdjAfterShift f a b = FDivV6.expDivAdjAfterShift f a b := by
      simp [FDivV7.expDivAdjAfterShift, FDivV6.expDivAdjAfterShift, houtSub, hexpAdj]
    have hinc : FDivV7.incrementOf f a b rm = FDivV6.incrementOf f a b rm := by
      simp [FDivV7.incrementOf, FDivV6.incrementOf, hroundShift, hstickyShift, hresManShift]
    have hcarry : FDivV7.carryAfterPlusOf f a b rm = FDivV6.carryAfterPlusOf f a b rm := by
      simp [FDivV7.carryAfterPlusOf, FDivV6.carryAfterPlusOf, hresManShift, hinc]
    have hresManFinal : FDivV7.resManFinalOf f a b rm = FDivV6.resManFinalOf f a b rm := by
      simp [FDivV7.resManFinalOf, FDivV6.resManFinalOf, hcarry, hresManShift, hinc]
    have hexpPlus : FDivV7.expDivAdjAfterPlus f a b rm = FDivV6.expDivAdjAfterPlus f a b rm := by
      simp [FDivV7.expDivAdjAfterPlus, FDivV6.expDivAdjAfterPlus, hexpAdjust, hcarry]
    have hresExp : FDivV7.resExpOf f a b rm = FDivV6.resExpOf f a b rm := by
      simp [FDivV7.resExpOf, FDivV6.resExpOf, hexpPlus]
    have hover : FDivV7.overflowOf f a b rm = FDivV6.overflowOf f a b rm := by
      simp [FDivV7.overflowOf, FDivV6.overflowOf, hexpPlus]
    have htRnd : FDivV7.tinyAfterRound f a b rm = FDivV6.tinyAfterRound f a b rm := by
      simp [FDivV7.tinyAfterRound, FDivV6.tinyAfterRound, hexpAdj, hstep3,
        holdRound, holdSticky]
    simp [FDivV7.flags, FDivV6.flags, hfin, houtSub, hroundShift, hstickyShift,
      htRnd, hover]
    rfl
  · have hfinF : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false := by
      cases h : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) <;> simp_all
    simp [FDivV7.flags, FDivV6.flags, hfinF]

theorem hwModel_select_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) :
    FDivV4.select f a b rm (FDivV7.finiteResult f a b rm)
      = FDivV4.select f a b rm (FDivV6.finiteResult f a b rm) := by
  unfold FDivV4.select
  by_cases hza : f.isZero a = true
  · simp [hza]
  · by_cases hia : f.isInf a = true
    · simp [hza, hia]
    · by_cases hna : f.isNaN a = true
      · simp [hza, hia, hna]
      · by_cases hzb : f.isZero b = true
        · simp [hza, hia, hna, hzb]
        · by_cases hib : f.isInf b = true
          · simp [hza, hia, hna, hzb, hib]
          · by_cases hnb : f.isNaN b = true
            · simp [hza, hia, hna, hzb, hib, hnb]
            · have hfinA : f.isFiniteNonzeroB a = true := by
                simp [Format.isFiniteNonzeroB, hza, hia, hna]
              have hfinB : f.isFiniteNonzeroB b = true := by
                simp [Format.isFiniteNonzeroB, hzb, hib, hnb]
              have ha : f.isFiniteNonzero a :=
                (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
              have hb : f.isFiniteNonzero b :=
                (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
              simp [hza, hia, hna, hzb, hib, hnb,
                FDivV7.hwModel_finiteResult_eq f hf a b ha hb rm]

theorem hwModel_eq_v6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FDivV7.hwModel f a b rm tm = FDivV6 f a b rm tm := by
  unfold FDivV7.hwModel FDivV6
  rw [FDivV7.hwModel_flags_eq f hf a b rm tm]
  rw [FDivV7.hwModel_select_eq f hf a b rm]

/-- V7 has the same model result as V6; steps 3-6 are identical. -/
theorem eq_v6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FDivV7 f a b rm tm = FDivV6 f a b rm tm := by
  change FDivV7.hwModel f a b rm tm = FDivV6 f a b rm tm
  exact FDivV7.hwModel_eq_v6 f hf a b rm tm

end FDivV7

/-- FDivV7 produces the V5/V6 specification. -/
theorem FDivV7_correct : FDivV7_correct_statement := by
  unfold FDivV7_correct_statement
  intro f hf a b rm tm
  rw [FDivV7.eq_v6 f hf a b rm tm]
  exact FDivV6_correct f hf a b rm tm



end Fpu
