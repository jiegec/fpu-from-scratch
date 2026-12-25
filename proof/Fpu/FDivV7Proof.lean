import Fpu.FDivV7
import Fpu.FDivV7Spec
import Fpu.FDivV6Proof
import Fpu.FDivV5Proof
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

/-- V7 has the same model result as V6; steps 3-6 are identical. -/
theorem FDivV7.eq_v6 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) :
    FDivV7 f a b rm tm = FDivV6 f a b rm tm := rfl

/-- FDivV7 produces the V5/V6 specification. -/
theorem FDivV7_correct : FDivV7_correct_statement := by
  unfold FDivV7_correct_statement
  intro f hf a b rm tm
  rw [FDivV7.eq_v6 f a b rm tm]
  exact FDivV6_correct f hf a b rm tm

end Fpu
