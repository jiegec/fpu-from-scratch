import Fpu.FAdd.Spec.FAddV9Spec
import Fpu.FAdd.Proof.FAddV8Proof

/-!
# FAddV9 correctness proof

FAddV9 keeps V8's step 1, close path, and step 4.  The proof reduces the new
integrated far path to the V8 far path, then reuses the V8 correctness theorem.
-/

namespace Fpu

set_option linter.unusedSimpArgs false

/-- The low-bit mask identity used by V9's sticky calculation. -/
private theorem div_two_pow_sub_one (d W : Nat) (hd : d ≤ W) :
    (2 ^ W - 1) / 2 ^ (W - d) = 2 ^ d - 1 := by
  have hW : 2 ^ d * 2 ^ (W - d) = 2 ^ W := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hprod : (2 ^ d - 1) * 2 ^ (W - d) = 2 ^ W - 2 ^ (W - d) := by
    rw [Nat.sub_mul, Nat.one_mul, hW]
  have hpos : 0 < 2 ^ (W - d) := Nat.two_pow_pos _
  have hlo : (2 ^ d - 1) * 2 ^ (W - d) ≤ 2 ^ W - 1 := by
    rw [hprod]
    omega
  have hhi : 2 ^ W - 1 < ((2 ^ d - 1) + 1) * 2 ^ (W - d) := by
    have hsucc : (2 ^ d - 1) + 1 = 2 ^ d := by
      have hle : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    rw [hsucc, hW]
    have hpow : 0 < 2 ^ W := Nat.two_pow_pos W
    omega
  exact Nat.div_eq_of_lt_le hlo hhi

private theorem FAddV9.stickyMask_toNat (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.stickyMask f s).toNat =
      2 ^ (Nat.min s.expDiff.toNat (f.mBits + 4)) - 1 := by
  unfold FAddV9.stickyMask FAddV9.maskShift
  by_cases h : f.mBits + 4 ≤ s.expDiff.toNat
  · have hS : FAddV9.shiftExceedsWidth f s = true := by
      unfold FAddV9.shiftExceedsWidth
      exact decide_eq_true h
    have hmin : Nat.min s.expDiff.toNat (f.mBits + 4) = f.mBits + 4 :=
      Nat.min_eq_right h
    simp [hS, hmin]
  · have hS : FAddV9.shiftExceedsWidth f s = false := by
      unfold FAddV9.shiftExceedsWidth
      exact decide_eq_false h
    have hdlt : s.expDiff.toNat < f.mBits + 4 := by omega
    have hmin : Nat.min s.expDiff.toNat (f.mBits + 4) = s.expDiff.toNat :=
      Nat.min_eq_left (by omega)
    simp [hS, hmin]
    rw [Nat.shiftRight_eq_div_pow]
    exact div_two_pow_sub_one s.expDiff.toNat (f.mBits + 4) (by omega)

theorem FAddV9.stickyBitOrig_eq_farStickyBit (f : Format) (s : FAddV9.Step1 f) :
    FAddV9.stickyBitOrig f s =
      FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual false)
        s.expDiff.toNat := by
  have hmasked : (FAddV9.manYPad f s &&& FAddV9.stickyMask f s).toNat =
      (s.manYActual.toNat * 4) %
        2 ^ (Nat.min s.expDiff.toNat (f.mBits + 4)) := by
    unfold FAddV9.manYPad
    rw [BitVec.toNat_and, FAddV9.stickyMask_toNat, Nat.and_two_pow_sub_one_eq_mod,
      FAddV8.farManYPad_toNat]
  unfold FAddV9.stickyBitOrig FAddV8.orR
  rw [hmasked, FAddV3.farStickyBit_pos_v8]
  by_cases hd2 : s.expDiff.toNat < 2
  · rw [ite_eq_left hd2]
    have hd01 : s.expDiff.toNat = 0 ∨ s.expDiff.toNat = 1 := by omega
    have hkW : Nat.min s.expDiff.toNat (f.mBits + 4) = s.expDiff.toNat :=
      Nat.min_eq_left (by omega)
    rw [hkW]
    rcases hd01 with h0 | h1
    · rw [h0, Nat.mod_one]
      simp
    · rw [h1]
      have hmod : (s.manYActual.toNat * 4) % 2 = 0 := by
        rw [show s.manYActual.toNat * 4 = 2 * (s.manYActual.toNat * 2) by omega]
        exact Nat.mul_mod_right 2 (s.manYActual.toNat * 2)
      simp [hmod]
  · rw [ite_eq_right hd2]
    have hd2' : 2 ≤ s.expDiff.toNat := by omega
    by_cases hdW : s.expDiff.toNat < f.mBits + 4
    · have hkW : Nat.min s.expDiff.toNat (f.mBits + 4) = s.expDiff.toNat :=
        Nat.min_eq_left (by omega)
      rw [hkW]
      have hmodd : (s.manYActual.toNat % 2 ^ s.expDiff.toNat) %
          2 ^ (s.expDiff.toNat - 2) = s.manYActual.toNat % 2 ^ (s.expDiff.toNat - 2) := by
        rw [Nat.mod_mod_of_dvd (s.manYActual.toNat)
          (Nat.pow_dvd_pow 2 (by omega : s.expDiff.toNat - 2 ≤ s.expDiff.toNat))]
      rw [hmodd]
      have hiff := mul_two_pow_mod_ne_zero_iff (s.manYActual.toNat) 2
        s.expDiff.toNat (by omega : 2 ≤ s.expDiff.toNat)
      have hfour : s.manYActual.toNat * 4 = s.manYActual.toNat * 2 ^ 2 := by rfl
      rw [hfour]
      exact decide_eq_decide.mpr hiff
    · have hkW : Nat.min s.expDiff.toNat (f.mBits + 4) = f.mBits + 4 :=
        Nat.min_eq_right (by omega)
      rw [hkW]
      have hYlt := s.manYActual.isLt
      have hltW : s.manYActual.toNat * 4 < 2 ^ (f.mBits + 4) := by
        have hmul : s.manYActual.toNat * 4 < 2 ^ (f.mBits + 1) * 4 :=
          Nat.mul_lt_mul_of_pos_right hYlt (by omega)
        have hpow : 2 ^ (f.mBits + 1) * 4 < 2 ^ (f.mBits + 4) := by
          have h4 : (2 : Nat) ^ 2 = 4 := by decide
          have hpow2 : 2 ^ (f.mBits + 1) * 4 = 2 ^ (f.mBits + 3) := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]
          rw [hpow2]
          exact Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : f.mBits + 3 < f.mBits + 4)
        exact Nat.lt_trans hmul hpow
      have hYd : s.manYActual.toNat < 2 ^ s.expDiff.toNat := by
        have hpow : 2 ^ (f.mBits + 1) ≤ 2 ^ s.expDiff.toNat :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.mBits + 1 ≤ s.expDiff.toNat)
        omega
      have hYd2 : s.manYActual.toNat < 2 ^ (s.expDiff.toNat - 2) := by
        have hpow : 2 ^ (f.mBits + 1) ≤ 2 ^ (s.expDiff.toNat - 2) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.mBits + 1 ≤ s.expDiff.toNat - 2)
        omega
      rw [Nat.mod_eq_of_lt hltW, Nat.mod_eq_of_lt hYd, Nat.mod_eq_of_lt hYd2]
      have hiff : (s.manYActual.toNat * 4 ≠ 0) ↔ (s.manYActual.toNat ≠ 0) := by omega
      exact decide_eq_decide.mpr hiff

theorem FAddV9.stickyBitOrig_eq_v8 (f : Format) (s : FAddV9.Step1 f) :
    FAddV9.stickyBitOrig f s = FAddV8.farStickyBitOrig f s := by
  rw [FAddV9.stickyBitOrig_eq_farStickyBit, ← FAddV8.farStickyBitOrig_eq_farStickyBit]

theorem FAddV9.manYCat_eq_v8 (f : Format) (s : FAddV9.Step1 f) :
    FAddV9.manYCat f s = FAddV8.farManYCat f s := by
  unfold FAddV9.manYCat FAddV8.farManYCat FAddV9.manYAfterShift
  rw [FAddV9.stickyBitOrig_eq_v8]

theorem FAddV9.manYFinal_eq_v8 (f : Format) (s : FAddV9.Step1 f) :
    FAddV9.manYFinal f s = FAddV8.farManYFinal f s := by
  unfold FAddV9.manYFinal FAddV8.farManYFinal
  rw [FAddV9.manYCat_eq_v8]

def FAddV9.low3 {w : Nat} (x : BitVec w) : Nat :=
  (if x.getLsbD 2 then 4 else 0) + (if x.getLsbD 1 then 2 else 0) +
    (if x.getLsbD 0 then 1 else 0)

private theorem low3_lt_eight {w : Nat} (x : BitVec w) : FAddV9.low3 x < 8 := by
  unfold FAddV9.low3
  have h2 : (if x.getLsbD 2 then 4 else 0) ≤ 4 := by split <;> omega
  have h1 : (if x.getLsbD 1 then 2 else 0) ≤ 2 := by split <;> omega
  have h0 : (if x.getLsbD 0 then 1 else 0) ≤ 1 := by split <;> omega
  omega

private theorem low3_eq_mod {w : Nat} (x : BitVec w) :
    FAddV9.low3 x = x.toNat % 8 := by
  unfold FAddV9.low3
  rw [getLsbD_eq_decide_mod (x := x) (i := 2),
    getLsbD_eq_decide_mod (x := x) (i := 1),
    getLsbD_eq_decide_mod (x := x) (i := 0)]
  simp only [show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ (2 + 1) = 8 by decide,
    show (2 : Nat) ^ 1 = 2 by decide, show (2 : Nat) ^ (1 + 1) = 4 by decide,
    show (2 : Nat) ^ 0 = 1 by decide, show (2 : Nat) ^ (0 + 1) = 2 by decide]
  let r := x.toNat % 8
  let r4 := x.toNat % 4
  let r2 := x.toNat % 2
  change (((if decide (4 ≤ r) then 4 else 0) +
      (if decide (2 ≤ r4) then 2 else 0)) +
      (if decide (1 ≤ r2) then 1 else 0)) = r
  have hr4 : r4 = r % 4 := by
    dsimp [r4, r]
    exact (Nat.mod_mod_of_dvd x.toNat (by decide : 4 ∣ 8)).symm
  have hr2 : r2 = r % 2 := by
    dsimp [r2, r]
    exact (Nat.mod_mod_of_dvd x.toNat (by decide : 2 ∣ 8)).symm
  have hrlt : r < 8 := by
    dsimp [r]
    exact Nat.mod_lt _ (by omega : 0 < 8)
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by
    omega
  rcases hcases with h0 | h1 | h2c | h3 | h4c | h5 | h6 | h7
  · rw [h0] at hr4 hr2 ⊢
    rw [hr4, hr2]
    simp
  · rw [h1] at hr4 hr2 ⊢
    rw [hr4, hr2]
    simp
  · rw [h2c] at hr4 hr2 ⊢
    rw [hr4, hr2]
    simp
  · rw [h3] at hr4 hr2 ⊢
    rw [hr4, hr2]
    simp
  · rw [h4c] at hr4 hr2 ⊢
    rw [hr4, hr2]
    simp
  · rw [h5] at hr4 hr2 ⊢
    rw [hr4, hr2]
    simp
  · rw [h6] at hr4 hr2 ⊢
    rw [hr4, hr2]
    simp
  · rw [h7] at hr4 hr2 ⊢
    rw [hr4, hr2]
    simp

private theorem extract3_toNat_eq_div {m : Nat} (x : BitVec (m + 5)) :
    (x.extractLsb' 3 (m + 2)).toNat = x.toNat / 8 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 3 = 8 by decide]
  apply Nat.mod_eq_of_lt
  have hx := x.isLt
  have hpow : 2 ^ (m + 5) = 2 ^ (m + 2) * 8 := by
    rw [show m + 5 = (m + 2) + 3 by omega]
    rw [Nat.pow_add 2 (m + 2) 3]
  have hmul : x.toNat < 2 ^ (m + 2) * 8 := by
    rw [← hpow]
    exact hx
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 8)]
  exact hmul

private theorem bitvec_toNat_eq_extract3_mul8_add_low3 {m : Nat} (x : BitVec (m + 5)) :
    x.toNat = (x.extractLsb' 3 (m + 2)).toNat * 8 + FAddV9.low3 x := by
  have hlow := low3_eq_mod x
  have hdiv : x.toNat = (x.toNat / 8) * 8 + x.toNat % 8 := by
    have h := Nat.div_add_mod x.toNat 8
    rw [Nat.mul_comm 8 (x.toNat / 8)] at h
    exact h.symm
  rw [hdiv, extract3_toNat_eq_div, hlow]

private theorem mul8_add_mod (A B L N : Nat) (hN : 0 < N) (hL : L < 8) :
    ((A + B) * 8 + L) % (8 * N) = ((A + B) % N) * 8 + L := by
  let q := (A + B) / N
  let r := (A + B) % N
  have hdecomp : A + B = N * q + r := by
    dsimp [q, r]
    exact (Nat.div_add_mod (A + B) N).symm
  have hrlt : r < N := Nat.mod_lt _ hN
  have hEq1 : (N * q + r) * 8 + L = (r * 8 + L) + (8 * N) * q := by
    rw [Nat.add_mul]
    ac_rfl
  rw [hdecomp, hEq1, Nat.add_mul_mod_self_left]
  have hmod : (N * q + r) % N = r := by
    rw [Nat.add_comm (N * q) r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
  rw [hmod]
  change (r * 8 + L) % (8 * N) = r * 8 + L
  apply Nat.mod_eq_of_lt
  omega

private theorem FAddV9.manXAdder_toNat (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.manXAdder f s).toNat = (FAddV8.farManXPad f s).toNat * 8 := by
  unfold FAddV9.manXAdder
  change ((FAddV8.farManXPad f s) ++ (BitVec.ofNat 3 0)).toNat = _
  rw [BitVec.toNat_append]
  have hzero : (BitVec.ofNat 3 0).toNat = 0 := by
    simp [BitVec.toNat_ofNat]
  rw [hzero, Nat.or_zero, Nat.shiftLeft_eq]

theorem FAddV9.adderResult_toNat (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.adderResult f s).toNat =
      (FAddV8.farSum f s).toNat * 8 + FAddV9.low3 (FAddV8.farManYFinal f s) := by
  have hX := FAddV9.manXAdder_toNat f s
  have hY : (FAddV9.manYFinal f s).toNat =
      (FAddV8.farManYDrop f s).toNat * 8 + FAddV9.low3 (FAddV8.farManYFinal f s) := by
    rw [FAddV9.manYFinal_eq_v8]
    unfold FAddV8.farManYDrop
    exact bitvec_toNat_eq_extract3_mul8_add_low3 (m := f.mBits)
      (FAddV8.farManYFinal f s)
  unfold FAddV9.adderResult
  rw [BitVec.toNat_add, hX, hY]
  have hnum : (FAddV8.farManXPad f s).toNat * 8 +
      ((FAddV8.farManYDrop f s).toNat * 8 + FAddV9.low3 (FAddV8.farManYFinal f s)) =
      ((FAddV8.farManXPad f s).toNat + (FAddV8.farManYDrop f s).toNat) * 8 +
        FAddV9.low3 (FAddV8.farManYFinal f s) := by
    rw [Nat.add_mul]
    ac_rfl
  have hSum : (FAddV8.farSum f s).toNat =
      ((FAddV8.farManXPad f s).toNat + (FAddV8.farManYDrop f s).toNat) %
        2 ^ (f.mBits + 2) := by
    unfold FAddV8.farSum
    rw [BitVec.toNat_add]
  have hpow : 2 ^ (f.mBits + 5) = 8 * 2 ^ (f.mBits + 2) := by
    rw [show f.mBits + 5 = (f.mBits + 2) + 3 by omega]
    rw [Nat.pow_add 2 (f.mBits + 2) 3]
    rw [show (2 : Nat) ^ 3 = 8 by decide]
    rw [Nat.mul_comm]
  rw [hnum, hpow, hSum]
  exact mul8_add_mod (FAddV8.farManXPad f s).toNat (FAddV8.farManYDrop f s).toNat
    (FAddV9.low3 (FAddV8.farManYFinal f s)) (2 ^ (f.mBits + 2))
    (Nat.two_pow_pos _) (low3_lt_eight _)

private theorem getLsbD_eq_of_mod_eq {w1 w2 : Nat} (x : BitVec w1) (y : BitVec w2)
    (i : Nat) (h : x.toNat % 2 ^ (i + 1) = y.toNat % 2 ^ (i + 1)) :
    x.getLsbD i = y.getLsbD i := by
  rw [getLsbD_eq_decide_mod (x := x) (i := i),
    getLsbD_eq_decide_mod (x := y) (i := i), h]

private theorem div_pow_of_mul8_add_low3 (FS L j : Nat) (hL : L < 8) (hj : 3 ≤ j) :
    (FS * 8 + L) / 2 ^ j = FS / 2 ^ (j - 3) := by
  have h8div : (FS * 8 + L) / 8 = FS := by
    rw [Nat.mul_comm FS 8, Nat.add_comm (8 * FS) L,
      Nat.add_mul_div_left L FS (by omega : 0 < 8)]
    rw [Nat.div_eq_of_lt hL]
    simp
  have hpow : 2 ^ j = 8 * 2 ^ (j - 3) := by
    have h := Nat.pow_sub_mul_pow 2 (by omega : 3 ≤ j)
    rw [← h]
    rw [show (2 : Nat) ^ 3 = 8 by decide]
    rw [Nat.mul_comm]
  rw [hpow]
  rw [← Nat.div_div_eq_div_mul (FS * 8 + L) 8 (2 ^ (j - 3))]
  rw [h8div]

private theorem FAddV9.adderResult_mod8 (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.adderResult f s).toNat % 8 =
      (FAddV8.farManYFinal f s).toNat % 8 := by
  rw [FAddV9.adderResult_toNat, low3_eq_mod]
  rw [Nat.add_comm ((FAddV8.farSum f s).toNat * 8)
    ((FAddV8.farManYFinal f s).toNat % 8)]
  rw [Nat.mul_comm (FAddV8.farSum f s).toNat 8,
    Nat.add_mul_mod_self_left, Nat.mod_mod]

private theorem FAddV9.adderResult_low_bit (f : Format) (s : FAddV9.Step1 f)
    (i : Nat) (hi : i < 3) :
    (FAddV9.adderResult f s).getLsbD i = (FAddV8.farManYFinal f s).getLsbD i := by
  apply getLsbD_eq_of_mod_eq
  have hdiv : 2 ^ (i + 1) ∣ 8 := Nat.pow_dvd_pow 2 (by omega : i + 1 ≤ 3)
  calc
    (FAddV9.adderResult f s).toNat % 2 ^ (i + 1) =
        ((FAddV9.adderResult f s).toNat % 8) % 2 ^ (i + 1) :=
      (Nat.mod_mod_of_dvd _ hdiv).symm
    _ = ((FAddV8.farManYFinal f s).toNat % 8) % 2 ^ (i + 1) := by
      rw [FAddV9.adderResult_mod8]
    _ = (FAddV8.farManYFinal f s).toNat % 2 ^ (i + 1) :=
      Nat.mod_mod_of_dvd _ hdiv

private theorem FAddV9.adderResult_bit0 (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.adderResult f s).getLsbD 0 = FAddV8.farStickyBit f s := by
  rw [FAddV9.adderResult_low_bit f s 0 (by omega)]
  rfl

private theorem FAddV9.adderResult_bit1 (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.adderResult f s).getLsbD 1 = FAddV8.farRoundBit f s := by
  rw [FAddV9.adderResult_low_bit f s 1 (by omega)]
  rfl

private theorem FAddV9.adderResult_bit2 (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.adderResult f s).getLsbD 2 = FAddV8.farGuardBit f s := by
  rw [FAddV9.adderResult_low_bit f s 2 (by omega)]
  rfl

theorem FAddV9.adderResult_high_bit (f : Format) (s : FAddV9.Step1 f)
    (j : Nat) (hj : 3 ≤ j) :
    (FAddV9.adderResult f s).getLsbD j = (FAddV8.farSum f s).getLsbD (j - 3) := by
  have hdiv : (FAddV9.adderResult f s).toNat / 2 ^ j =
      (FAddV8.farSum f s).toNat / 2 ^ (j - 3) := by
    rw [FAddV9.adderResult_toNat,
      div_pow_of_mul8_add_low3 (FAddV8.farSum f s).toNat
        (FAddV9.low3 (FAddV8.farManYFinal f s)) j (low3_lt_eight _) hj]
  rw [BitVec.getLsbD, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem two_bit_case2 (v : BitVec 2) :
    decide (v.toNat = 1) = (!v.getLsbD 1 && v.getLsbD 0) := by
  have hlt := v.isLt
  rw [getLsbD_eq_decide_mod (x := v) (i := 1),
    getLsbD_eq_decide_mod (x := v) (i := 0)]
  simp only [show (2 : Nat) ^ 1 = 2 by decide, show (2 : Nat) ^ (1 + 1) = 4 by decide,
    show (2 : Nat) ^ 0 = 1 by decide, show (2 : Nat) ^ (0 + 1) = 2 by decide]
  have hcases : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3 <;> simp_all

private theorem two_bit_case3 (v : BitVec 2) :
    decide (v.toNat = 0) = (!v.getLsbD 1 && !v.getLsbD 0) := by
  have hlt := v.isLt
  rw [getLsbD_eq_decide_mod (x := v) (i := 1),
    getLsbD_eq_decide_mod (x := v) (i := 0)]
  simp only [show (2 : Nat) ^ 1 = 2 by decide, show (2 : Nat) ^ (1 + 1) = 4 by decide,
    show (2 : Nat) ^ 0 = 1 by decide, show (2 : Nat) ^ (0 + 1) = 2 by decide]
  have hcases : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3 <;> simp_all

private theorem extract2_getLsbD1 {m : Nat} (x : BitVec (m + 2)) :
    (BitVec.extractLsb' m 2 x).getLsbD 1 = x.getLsbD (m + 1) := by
  rw [BitVec.getLsbD_extractLsb']
  simp

private theorem extract2_getLsbD0 {m : Nat} (x : BitVec (m + 2)) :
    (BitVec.extractLsb' m 2 x).getLsbD 0 = x.getLsbD m := by
  rw [BitVec.getLsbD_extractLsb']
  simp

theorem FAddV9.case1_eq_farSum (f : Format) (s : FAddV9.Step1 f) :
    FAddV9.case1 f s = (FAddV8.farSum f s).getLsbD (f.mBits + 1) := by
  unfold FAddV9.case1
  have h := FAddV9.adderResult_high_bit f s (f.mBits + 4) (by omega)
  rw [show f.mBits + 4 - 3 = f.mBits + 1 by omega] at h
  exact h

theorem FAddV9.caseSlice_eq_farSum (f : Format) (s : FAddV9.Step1 f) :
    BitVec.extractLsb' (f.mBits + 3) 2 (FAddV9.adderResult f s) =
      BitVec.extractLsb' f.mBits 2 (FAddV8.farSum f s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  have hdec : decide (i < 2) = true := decide_eq_true hi
  rw [hdec]
  simp only [Bool.true_and]
  rw [FAddV9.adderResult_high_bit f s (f.mBits + 3 + i) (by omega)]
  rw [show f.mBits + 3 + i - 3 = f.mBits + i by omega]

theorem FAddV9.case2_eq_farSum (f : Format) (s : FAddV9.Step1 f) :
    FAddV9.case2 f s =
      (!(FAddV8.farSum f s).getLsbD (f.mBits + 1) &&
        (FAddV8.farSum f s).getLsbD f.mBits) := by
  unfold FAddV9.case2
  rw [FAddV9.caseSlice_eq_farSum, two_bit_case2]
  rw [extract2_getLsbD1, extract2_getLsbD0]

theorem FAddV9.case3_eq_farSum (f : Format) (s : FAddV9.Step1 f) :
    FAddV9.case3 f s =
      (!(FAddV8.farSum f s).getLsbD (f.mBits + 1) &&
        !(FAddV8.farSum f s).getLsbD f.mBits) := by
  unfold FAddV9.case3
  rw [FAddV9.caseSlice_eq_farSum, two_bit_case3]
  rw [extract2_getLsbD1, extract2_getLsbD0]


private theorem getLsbD_append_eq {n m i : Nat} {x : BitVec n} {y : BitVec m} :
    (x.append y).getLsbD i = if i < m then y.getLsbD i else x.getLsbD (i - m) := by
  change (x ++ y).getLsbD i = _
  exact BitVec.getLsbD_append

private theorem ofBool_getLsbD0 (b : Bool) :
    (BitVec.ofBool b).getLsbD 0 = b := by
  cases b <;> simp [BitVec.ofBool]

theorem FAddV9.case1Man_getLsbD (f : Format) (s : FAddV9.Step1 f)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j < f.mBits + 4) :
    (FAddV9.case1Man f s).getLsbD j = (FAddV9.adderResult f s).getLsbD (j + 1) := by
  unfold FAddV9.case1Man
  rw [getLsbD_append_eq]
  have hnot : ¬ j < 1 := by omega
  rw [ite_eq_right hnot]
  rw [BitVec.getLsbD_extractLsb']
  have hjlt : j - 1 < f.mBits + 3 := by omega
  rw [decide_eq_true hjlt, Bool.true_and]
  rw [show 2 + (j - 1) = j + 1 by omega]

private theorem FAddV9.case1Man_getLsbD0 (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.case1Man f s).getLsbD 0 =
      ((FAddV9.adderResult f s).getLsbD 1 || (FAddV9.adderResult f s).getLsbD 0) := by
  unfold FAddV9.case1Man
  rw [getLsbD_append_eq]
  simp [ofBool_getLsbD0]

theorem FAddV9.case2Man_getLsbD (f : Format) (s : FAddV9.Step1 f)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j < f.mBits + 4) :
    (FAddV9.case2Man f s).getLsbD j = (FAddV9.adderResult f s).getLsbD j := by
  unfold FAddV9.case2Man
  rw [getLsbD_append_eq]
  have hnot : ¬ j < 1 := by omega
  rw [ite_eq_right hnot]
  rw [BitVec.getLsbD_extractLsb']
  have hjlt : j - 1 < f.mBits + 3 := by omega
  rw [decide_eq_true hjlt, Bool.true_and]
  rw [show 1 + (j - 1) = j by omega]

private theorem FAddV9.case2Man_getLsbD0 (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.case2Man f s).getLsbD 0 = (FAddV9.adderResult f s).getLsbD 0 := by
  unfold FAddV9.case2Man
  rw [getLsbD_append_eq]
  simp [ofBool_getLsbD0]

theorem FAddV9.case3Man_getLsbD (f : Format) (s : FAddV9.Step1 f)
    (j : Nat) (hj1 : 1 ≤ j) (hj : j < f.mBits + 4) :
    (FAddV9.case3Man f s).getLsbD j =
      (FAddV9.adderResult f s).getLsbD (j - 1) := by
  unfold FAddV9.case3Man
  rw [getLsbD_append_eq]
  have hnot : ¬ j < 1 := by omega
  rw [ite_eq_right hnot]
  rw [BitVec.getLsbD_extractLsb']
  have hjlt : j - 1 < f.mBits + 3 := by omega
  rw [decide_eq_true hjlt, Bool.true_and]
  rw [show 0 + (j - 1) = j - 1 by omega]

private theorem FAddV9.case3Man_getLsbD0 (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.case3Man f s).getLsbD 0 = false := by
  unfold FAddV9.case3Man
  rw [getLsbD_append_eq]
  simp [ofBool_getLsbD0]

theorem FAddV9.case1Man_mantissa (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.case1Man f s).extractLsb' 3 f.mBits =
      (FAddV8.farSum f s).extractLsb' 1 f.mBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [decide_eq_true hi, Bool.true_and]
  rw [FAddV9.case1Man_getLsbD f s (3 + i) (by omega) (by omega)]
  rw [show 3 + i + 1 = i + 4 by omega]
  rw [FAddV9.adderResult_high_bit f s (i + 4) (by omega)]
  rw [show i + 4 - 3 = 1 + i by omega]

theorem FAddV9.case1Man_round (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.case1Man f s).getLsbD 2 = (FAddV8.farSum f s).getLsbD 0 := by
  rw [FAddV9.case1Man_getLsbD f s 2 (by omega) (by omega)]
  rw [show 2 + 1 = 3 by omega]
  rw [FAddV9.adderResult_high_bit f s 3 (by omega)]

theorem FAddV9.case1Man_sticky (f : Format) (s : FAddV9.Step1 f) :
    ((FAddV9.case1Man f s).getLsbD 1 || (FAddV9.case1Man f s).getLsbD 0) =
      ((FAddV8.farStickyBit f s || FAddV8.farRoundBit f s) || FAddV8.farGuardBit f s) := by
  rw [FAddV9.case1Man_getLsbD f s 1 (by omega) (by omega),
    FAddV9.case1Man_getLsbD0]
  rw [show 1 + 1 = 2 by omega]
  rw [FAddV9.adderResult_bit2, FAddV9.adderResult_bit1, FAddV9.adderResult_bit0]
  ac_rfl

theorem FAddV9.case2Man_mantissa (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.case2Man f s).extractLsb' 3 f.mBits =
      (FAddV8.farSum f s).extractLsb' 0 f.mBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [decide_eq_true hi, Bool.true_and]
  rw [FAddV9.case2Man_getLsbD f s (3 + i) (by omega) (by omega)]
  rw [FAddV9.adderResult_high_bit f s (3 + i) (by omega)]
  rw [show 3 + i - 3 = i by omega, Nat.zero_add]

theorem FAddV9.case2Man_round (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.case2Man f s).getLsbD 2 = FAddV8.farGuardBit f s := by
  rw [FAddV9.case2Man_getLsbD f s 2 (by omega) (by omega)]
  rw [FAddV9.adderResult_bit2]

theorem FAddV9.case2Man_sticky (f : Format) (s : FAddV9.Step1 f) :
    ((FAddV9.case2Man f s).getLsbD 1 || (FAddV9.case2Man f s).getLsbD 0) =
      (FAddV8.farStickyBit f s || FAddV8.farRoundBit f s) := by
  rw [FAddV9.case2Man_getLsbD f s 1 (by omega) (by omega),
    FAddV9.case2Man_getLsbD0]
  rw [FAddV9.adderResult_bit1, FAddV9.adderResult_bit0]
  ac_rfl

private theorem append_bool_toNat {n : Nat} (x : BitVec n) (b : Bool) :
    (@BitVec.append n 1 x (BitVec.ofBool b)).toNat =
      2 * x.toNat + (if b then 1 else 0) := by
  change (x ++ BitVec.ofBool b).toNat = 2 * x.toNat + (if b then 1 else 0)
  rw [BitVec.toNat_append]
  have hof : (BitVec.ofBool b).toNat = (if b then 1 else 0) := by
    cases b <;> simp [BitVec.ofBool]
  rw [hof]
  exact shiftLeft_one_or_bit x.toNat b

theorem FAddV9.case3Man_mantissa (f : Format) (s : FAddV9.Step1 f)
    (hm : 1 ≤ f.mBits) :
    (FAddV9.case3Man f s).extractLsb' 3 f.mBits =
      BitVec.cast (by omega : f.mBits - 1 + 1 = f.mBits)
        (@BitVec.append (f.mBits - 1) 1
          ((FAddV8.farSum f s).extractLsb' 0 (f.mBits - 1))
          (BitVec.ofBool (FAddV8.farGuardBit f s))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_extractLsb', getLsbD_append_eq]
  by_cases hi0 : i = 0
  · subst i
    rw [decide_eq_true hi, Bool.true_and]
    have h01 : (0 : Nat) < 1 := by omega
    rw [ite_eq_left h01, ofBool_getLsbD0]
    rw [show (3 : Nat) + 0 = 3 by omega]
    rw [FAddV9.case3Man_getLsbD f s 3 (by omega) (by omega)]
    rw [FAddV9.adderResult_bit2]
  · have hi1 : 1 ≤ i := by omega
    rw [decide_eq_true hi, Bool.true_and]
    have hnot : ¬ i < 1 := by omega
    rw [ite_eq_right hnot]
    rw [BitVec.getLsbD_extractLsb']
    have hlt : i - 1 < f.mBits - 1 := by omega
    rw [decide_eq_true hlt, Bool.true_and]
    rw [FAddV9.case3Man_getLsbD f s (3 + i) (by omega) (by omega)]
    rw [show 3 + i - 1 = i + 2 by omega]
    rw [FAddV9.adderResult_high_bit f s (i + 2) (by omega)]
    rw [show i + 2 - 3 = i - 1 by omega]
    rw [Nat.zero_add]

theorem FAddV9.case3Man_round (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.case3Man f s).getLsbD 2 = FAddV8.farRoundBit f s := by
  rw [FAddV9.case3Man_getLsbD f s 2 (by omega) (by omega)]
  rw [show 2 - 1 = 1 by omega]
  rw [FAddV9.adderResult_bit1]

theorem FAddV9.case3Man_sticky (f : Format) (s : FAddV9.Step1 f) :
    ((FAddV9.case3Man f s).getLsbD 1 || (FAddV9.case3Man f s).getLsbD 0) =
      FAddV8.farStickyBit f s := by
  rw [FAddV9.case3Man_getLsbD f s 1 (by omega) (by omega),
    FAddV9.case3Man_getLsbD0]
  rw [show 1 - 1 = 0 by omega]
  rw [FAddV9.adderResult_bit0]
  simp

theorem FAddV8.far_case3_mantissa_eq_append (f : Format) (s : FAddV8.Step1 f)
    (hm : 1 ≤ f.mBits) :
    BitVec.ofNat f.mBits
      (((FAddV8.farSum f s).toNat % 2 ^ (f.mBits - 1)) * 2 +
        (if FAddV8.farGuardBit f s then 1 else 0))
      = BitVec.cast (by omega : f.mBits - 1 + 1 = f.mBits)
          (@BitVec.append (f.mBits - 1) 1
            ((FAddV8.farSum f s).extractLsb' 0 (f.mBits - 1))
            (BitVec.ofBool (FAddV8.farGuardBit f s))) := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ofNat, BitVec.toNat_cast, append_bool_toNat,
    BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hmodlt : (FAddV8.farSum f s).toNat % 2 ^ (f.mBits - 1) <
      2 ^ (f.mBits - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hg : (if FAddV8.farGuardBit f s then 1 else 0) < 2 := by
    split <;> omega
  have hpow : 2 ^ f.mBits = 2 ^ (f.mBits - 1) * 2 := by
    have h := Nat.pow_succ 2 (f.mBits - 1)
    have hsucc : (f.mBits - 1).succ = f.mBits := by omega
    rw [hsucc] at h
    exact h
  have hlt : ((FAddV8.farSum f s).toNat % 2 ^ (f.mBits - 1)) * 2 +
      (if FAddV8.farGuardBit f s then 1 else 0) < 2 ^ f.mBits := by
    omega
  rw [Nat.mod_eq_of_lt hlt]
  rw [Nat.mul_comm ((FAddV8.farSum f s).toNat % 2 ^ (f.mBits - 1)) 2]

private theorem signExtend_comp_of_le {w v u : Nat} (h1 : 1 ≤ w) (h2 : w ≤ v) (h3 : v ≤ u)
    (x : BitVec w) :
    BitVec.signExtend u x = BitVec.signExtend u (BitVec.signExtend v x) := by
  apply BitVec.eq_of_toInt_eq
  rw [toInt_signExtend_of_le h1 (by omega : w ≤ u) x,
    toInt_signExtend_of_le (by omega : 1 ≤ v) h3 (BitVec.signExtend v x),
    toInt_signExtend_of_le h1 h2 x]

private theorem toInt_signExtend_sub_one {w : Nat} (hw : 1 ≤ w) (x : BitVec w) :
    (BitVec.signExtend (w + 1) x - BitVec.ofNat (w + 1) 1).toInt = x.toInt - 1 := by
  have hse : (BitVec.signExtend (w + 1) x).toInt = x.toInt :=
    toInt_signExtend_of_le hw (by omega) x
  have hof : (BitVec.ofNat (w + 1) 1).toInt = 1 :=
    FAddV4.ofNat_one_toInt (w + 1) (by omega)
  rw [BitVec.toInt_sub, hse, hof]
  have hpow : (2 : Int) ^ (w + 1) = 2 * (2 : Int) ^ w := by
    rw [Int.pow_succ, Int.mul_comm]
  have hpoww : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    have h := pow_two_eq_two_mul_pred w hw
    exact_mod_cast h
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (w + 1))
  · rw [Int.natCast_pow]
    change -((2 : Int) ^ (w + 1)) ≤ (x.toInt - 1) * 2
    rw [hpow, hpoww]
    have hle := x.le_toInt
    have hcpos : (0 : Int) < (2 : Int) ^ (w - 1) := by
      exact_mod_cast Nat.two_pow_pos (w - 1)
    omega
  · rw [Int.natCast_pow]
    change (x.toInt - 1) * 2 < ((2 : Int) ^ (w + 1))
    rw [hpow, hpoww]
    have hlt := x.toInt_lt
    have hcpos : (0 : Int) < (2 : Int) ^ (w - 1) := by
      exact_mod_cast Nat.two_pow_pos (w - 1)
    omega

private theorem toInt_signExtend2_add_one (f : Format) (he : 1 ≤ f.eBits)
    (x : BitVec f.eBits) :
    (BitVec.signExtend (f.eBits + 2) x + BitVec.ofNat (f.eBits + 2) 1).toInt =
      x.toInt + 1 := by
  have hcomp := signExtend_comp_of_le (w := f.eBits) (v := f.eBits + 1) (u := f.eBits + 2)
    he (by omega) (by omega) x
  rw [hcomp]
  rw [FAddV6.signExtend_add_one_toInt f (BitVec.signExtend (f.eBits + 1) x)]
  rw [toInt_signExtend_of_le he (by omega : f.eBits ≤ f.eBits + 1) x]

private theorem toInt_signExtend2_sub_one (f : Format) (he : 1 ≤ f.eBits)
    (x : BitVec f.eBits) :
    (BitVec.signExtend (f.eBits + 2) x - BitVec.ofNat (f.eBits + 2) 1).toInt =
      x.toInt - 1 := by
  have hcomp := signExtend_comp_of_le (w := f.eBits) (v := f.eBits + 1) (u := f.eBits + 2)
    he (by omega) (by omega) x
  rw [hcomp]
  rw [toInt_signExtend_sub_one (w := f.eBits + 1) (by omega)
    (BitVec.signExtend (f.eBits + 1) x)]
  rw [toInt_signExtend_of_le he (by omega : f.eBits ≤ f.eBits + 1) x]

theorem FAddV9.expBase_case1_eq (f : Format) (s : FAddV9.Step1 f) (he : 1 ≤ f.eBits) :
    FAddV9.expXWide f s + BitVec.ofNat (f.eBits + 2) 1 =
      BitVec.signExtend (f.eBits + 2)
        (BitVec.signExtend (f.eBits + 1) s.expXActual +
          BitVec.ofNat (f.eBits + 1) 1) := by
  apply BitVec.eq_of_toInt_eq
  unfold FAddV9.expXWide
  rw [toInt_signExtend2_add_one f he s.expXActual]
  rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
    (by omega : f.eBits + 1 ≤ f.eBits + 2)
    (BitVec.signExtend (f.eBits + 1) s.expXActual + BitVec.ofNat (f.eBits + 1) 1)]
  rw [FAddV6.toInt_signExtend_add_one (w := f.eBits) he s.expXActual]

theorem FAddV9.expBase_case2_eq (f : Format) (s : FAddV9.Step1 f) (he : 1 ≤ f.eBits) :
    FAddV9.expXWide f s =
      BitVec.signExtend (f.eBits + 2)
        (BitVec.signExtend (f.eBits + 1) s.expXActual) := by
  unfold FAddV9.expXWide
  exact signExtend_comp_of_le (w := f.eBits) (v := f.eBits + 1) (u := f.eBits + 2)
    he (by omega) (by omega) s.expXActual

theorem FAddV9.expBase_case3_eq (f : Format) (s : FAddV9.Step1 f) (he : 1 ≤ f.eBits) :
    FAddV9.expXWide f s - BitVec.ofNat (f.eBits + 2) 1 =
      BitVec.signExtend (f.eBits + 2)
        (BitVec.signExtend (f.eBits + 1) s.expXActual -
          BitVec.ofNat (f.eBits + 1) 1) := by
  apply BitVec.eq_of_toInt_eq
  unfold FAddV9.expXWide
  rw [toInt_signExtend2_sub_one f he s.expXActual]
  rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
    (by omega : f.eBits + 1 ≤ f.eBits + 2)
    (BitVec.signExtend (f.eBits + 1) s.expXActual - BitVec.ofNat (f.eBits + 1) 1)]
  rw [toInt_signExtend_sub_one (w := f.eBits) he s.expXActual]

private theorem FAddV9.carry_eq_andR {m : Nat} (x : BitVec m) (inc : Bool) :
    (BitVec.zeroExtend (m + 1) x + BitVec.ofNat (m + 1) (if inc then 1 else 0)).getLsbD m =
      (inc && FAddV9.andR x) := by
  have hx := x.isLt
  have hpow : 2 ^ m ≤ 2 ^ (m + 1) :=
    Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m ≤ m + 1)
  have hxext : (BitVec.zeroExtend (m + 1) x).toNat = x.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    omega
  have hinc : (BitVec.ofNat (m + 1) (if inc then 1 else 0)).toNat =
      (if inc then 1 else 0) := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have hpos := Nat.two_pow_pos (m + 1)
    split <;> omega
  have hsum : (BitVec.zeroExtend (m + 1) x +
      BitVec.ofNat (m + 1) (if inc then 1 else 0)).toNat =
      x.toNat + (if inc then 1 else 0) := by
    rw [BitVec.toNat_add, hxext, hinc]
    apply Nat.mod_eq_of_lt
    split <;> omega
  have hsumlt : x.toNat + (if inc then 1 else 0) < 2 ^ (m + 1) := by
    split <;> omega
  rw [getLsbD_eq_decide_mod, hsum, Nat.mod_eq_of_lt hsumlt]
  cases inc
  · simp [FAddV9.andR]
    exact hx
  · simp [FAddV9.andR]
    constructor <;> intro hh <;> omega

private theorem extractLsb'_zeroExtend_low {m : Nat} (x : BitVec m) :
    (BitVec.zeroExtend (m + 1) x).extractLsb' 0 m = x := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hxext : (BitVec.zeroExtend (m + 1) x).toNat = x.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hle : 2 ^ m ≤ 2 ^ (m + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m ≤ m + 1)
    omega
  rw [hxext, Nat.mod_eq_of_lt x.isLt]

private theorem FAddV9.rounded_all_ones {m : Nat} (hm : 1 ≤ m) (x : BitVec m)
    (hxall : x.toNat = 2 ^ m - 1) :
    x + BitVec.ofNat m 1 = BitVec.ofNat m 0 := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hxall]
  have h2m : 2 ≤ 2 ^ m := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2) hm
    simpa using h
  have h1 : (1 : Nat) % 2 ^ m = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, show 2 ^ m - 1 + 1 = 2 ^ m by omega, Nat.mod_self]
  simp

private theorem extract_low_add_one {m : Nat} (hm : 1 ≤ m) (x : BitVec m)
    (hne : x.toNat ≠ 2 ^ m - 1) :
    (BitVec.zeroExtend (m + 1) x + BitVec.ofNat (m + 1) 1).extractLsb' 0 m =
      x + BitVec.ofNat m 1 := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx := x.isLt
  have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
  have hlt : x.toNat + 1 < 2 ^ m := by omega
  have hlt2 : x.toNat + 1 < 2 ^ (m + 1) := by
    have hle : 2 ^ m ≤ 2 ^ (m + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m ≤ m + 1)
    omega
  have hxext : (BitVec.zeroExtend (m + 1) x).toNat = x.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hle : 2 ^ m ≤ 2 ^ (m + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m ≤ m + 1)
    omega
  have h2m : 2 ≤ 2 ^ m := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2) hm
    simpa using h
  have h1m : (1 : Nat) % 2 ^ m = 1 := Nat.mod_eq_of_lt (by omega)
  have h1m1 : (1 : Nat) % 2 ^ (m + 1) = 1 := by
    apply Nat.mod_eq_of_lt
    have hpos := Nat.two_pow_pos (m + 1)
    omega
  rw [h1m, h1m1, hxext, Nat.mod_eq_of_lt hlt2]

private theorem FAddV9.roundedMan_eq {m : Nat} (hm : 1 ≤ m) (x : BitVec m) (inc : Bool) :
    x + BitVec.ofNat m (if inc then 1 else 0) =
      if (inc && FAddV9.andR x) then BitVec.ofNat m 0
      else (BitVec.zeroExtend (m + 1) x +
        BitVec.ofNat (m + 1) (if inc then 1 else 0)).extractLsb' 0 m := by
  cases inc
  · simp [extractLsb'_zeroExtend_low]
  · simp
    by_cases h : FAddV9.andR x = true
    · simp [h]
      have hxall : x.toNat = 2 ^ m - 1 := of_decide_eq_true h
      exact FAddV9.rounded_all_ones hm x hxall
    · have hfalse : FAddV9.andR x = false := by
        cases h' : FAddV9.andR x <;> simp_all
      have hne : x.toNat ≠ 2 ^ m - 1 := by
        intro heq
        have htrue : FAddV9.andR x = true := by
          unfold FAddV9.andR
          exact decide_eq_true heq
        rw [hfalse] at htrue
        cases htrue
      simp [hfalse]
      exact (extract_low_add_one hm x hne).symm

private theorem FAddV8.farExpAdj_eq_add (f : Format) (s : FAddV8.Step1 f) (rm : RoundingMode) :
    FAddV8.farExpAdj f s rm =
      BitVec.signExtend (f.eBits + 2) (FAddV8.farResExp f s) +
        BitVec.ofNat (f.eBits + 2)
          (if FAddV8.farCarryAfterPlus f s rm then 1 else 0) := by
  unfold FAddV8.farExpAdj
  cases h : FAddV8.farCarryAfterPlus f s rm <;> simp [h]

private theorem FAddV9.roundIncrement_eq_far (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (man : BitVec (f.mBits + 4))
    (hMan : man.extractLsb' 3 f.mBits = FAddV8.farResMan f s)
    (hRound : man.getLsbD 2 = FAddV8.farRoundBitAfterShift f s)
    (hSticky : (man.getLsbD 1 || man.getLsbD 0) =
      FAddV8.farStickyBitAfterShift f s) :
    FAddV2.roundingLogic rm s.signX (man.getLsbD 2)
        (man.getLsbD 1 || man.getLsbD 0)
        ((man.extractLsb' 3 f.mBits).getLsbD 0) =
      FAddV8.farIncrement f s rm := by
  have hRoundE : man[2] = FAddV8.farRoundBitAfterShift f s := by
    rw [← BitVec.getLsbD_eq_getElem (x := man) (i := 2) (by omega : 2 < f.mBits + 4)]
    exact hRound
  have hStickyE : (man[1] || man[0]) = FAddV8.farStickyBitAfterShift f s := by
    rw [← BitVec.getLsbD_eq_getElem (x := man) (i := 1) (by omega : 1 < f.mBits + 4),
      ← BitVec.getLsbD_eq_getElem (x := man) (i := 0) (by omega : 0 < f.mBits + 4)]
    exact hSticky
  simp [FAddV8.farIncrement, FAddV8.farResSign, hMan, hRoundE, hStickyE]

private theorem FAddV9.roundCarry_eq_far (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (man : BitVec (f.mBits + 4))
    (hMan : man.extractLsb' 3 f.mBits = FAddV8.farResMan f s)
    (hRound : man.getLsbD 2 = FAddV8.farRoundBitAfterShift f s)
    (hSticky : (man.getLsbD 1 || man.getLsbD 0) =
      FAddV8.farStickyBitAfterShift f s) :
    (FAddV2.roundingLogic rm s.signX (man.getLsbD 2)
        (man.getLsbD 1 || man.getLsbD 0)
        ((man.extractLsb' 3 f.mBits).getLsbD 0) &&
      FAddV9.andR (man.extractLsb' 3 f.mBits)) =
        FAddV8.farCarryAfterPlus f s rm := by
  unfold FAddV8.farCarryAfterPlus FAddV8.farResManAfterPlus
  rw [FAddV9.roundIncrement_eq_far f s rm man hMan hRound hSticky]
  rw [hMan.symm]
  exact (FAddV9.carry_eq_andR (man.extractLsb' 3 f.mBits)
    (FAddV8.farIncrement f s rm)).symm

private theorem FAddV9.roundCase_mantissa_eq (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (hm : 1 ≤ f.mBits) (man : BitVec (f.mBits + 4))
    (baseExp : BitVec (f.eBits + 2))
    (hMan : man.extractLsb' 3 f.mBits = FAddV8.farResMan f s)
    (hRound : man.getLsbD 2 = FAddV8.farRoundBitAfterShift f s)
    (hSticky : (man.getLsbD 1 || man.getLsbD 0) =
      FAddV8.farStickyBitAfterShift f s) :
    (FAddV9.roundCase f s rm man baseExp).1 = FAddV8.farResManFinal f s rm := by
  unfold FAddV9.roundCase
  dsimp only
  have hInc := FAddV9.roundIncrement_eq_far f s rm man hMan hRound hSticky
  have hCarry := FAddV9.roundCarry_eq_far f s rm man hMan hRound hSticky
  have hCarry' : FAddV8.farCarryAfterPlus f s rm =
      (FAddV8.farIncrement f s rm && FAddV9.andR (man.extractLsb' 3 f.mBits)) := by
    rw [← hCarry, hInc]
  unfold FAddV8.farResManFinal FAddV8.farResManAfterPlus
  rw [hInc, hMan.symm, hCarry']
  exact FAddV9.roundedMan_eq hm (man.extractLsb' 3 f.mBits) (FAddV8.farIncrement f s rm)

private theorem FAddV9.roundCase_exp_eq (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (man : BitVec (f.mBits + 4))
    (baseExp : BitVec (f.eBits + 2))
    (hMan : man.extractLsb' 3 f.mBits = FAddV8.farResMan f s)
    (hRound : man.getLsbD 2 = FAddV8.farRoundBitAfterShift f s)
    (hSticky : (man.getLsbD 1 || man.getLsbD 0) =
      FAddV8.farStickyBitAfterShift f s)
    (hExp : baseExp = BitVec.signExtend (f.eBits + 2) (FAddV8.farResExp f s)) :
    (FAddV9.roundCase f s rm man baseExp).2.1 = FAddV8.farExpAdj f s rm := by
  unfold FAddV9.roundCase
  dsimp only
  have hInc := FAddV9.roundIncrement_eq_far f s rm man hMan hRound hSticky
  have hCarry := FAddV9.roundCarry_eq_far f s rm man hMan hRound hSticky
  have hCarry' : FAddV8.farCarryAfterPlus f s rm =
      (FAddV8.farIncrement f s rm && FAddV9.andR (man.extractLsb' 3 f.mBits)) := by
    rw [← hCarry, hInc]
  rw [hInc, FAddV8.farExpAdj_eq_add, hExp, hCarry']

private theorem FAddV9.roundCase_roundBit (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (man : BitVec (f.mBits + 4))
    (baseExp : BitVec (f.eBits + 2)) :
    (FAddV9.roundCase f s rm man baseExp).2.2.1 = man.getLsbD 2 := by
  unfold FAddV9.roundCase
  rfl

private theorem FAddV9.roundCase_stickyBit (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (man : BitVec (f.mBits + 4))
    (baseExp : BitVec (f.eBits + 2)) :
    (FAddV9.roundCase f s rm man baseExp).2.2.2 =
      (man.getLsbD 1 || man.getLsbD 0) := by
  unfold FAddV9.roundCase
  rfl

private theorem FAddV9.far_case1_eq (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (hm : 1 ≤ f.mBits) (he : 1 ≤ f.eBits)
    (h1 : (FAddV8.farSum f s).getLsbD (f.mBits + 1) = true)
    (hBoth : FAddV8.farBothSubnormal f s = false) :
    (FAddV9.step2Far f s rm).resManFinal = FAddV8.farResManFinal f s rm ∧
    (FAddV9.step2Far f s rm).expAdj = FAddV8.farExpAdj f s rm ∧
    (FAddV9.step2Far f s rm).roundBitAfterShift = FAddV8.farRoundBitAfterShift f s ∧
    (FAddV9.step2Far f s rm).stickyBitAfterShift = FAddV8.farStickyBitAfterShift f s := by
  have hResMan : FAddV8.farResMan f s = FAddV8.farNormResMan f s := by
    simp [FAddV8.farResMan, hBoth]
  have hResExp : FAddV8.farResExp f s = FAddV8.farNormResExp f s := by
    simp [FAddV8.farResExp, hBoth]
  have hRoundAfter : FAddV8.farRoundBitAfterShift f s = FAddV8.farNormRound f s := by
    simp [FAddV8.farRoundBitAfterShift, hBoth]
  have hStickyAfter : FAddV8.farStickyBitAfterShift f s = FAddV8.farNormSticky f s := by
    simp [FAddV8.farStickyBitAfterShift, hBoth]
  have hNormMan : FAddV8.farNormResMan f s = (FAddV8.farSum f s).extractLsb' 1 f.mBits := by
    simp [FAddV8.farNormResMan, h1]
  have hNormExp : FAddV8.farNormResExp f s =
      BitVec.signExtend (f.eBits + 1) s.expXActual + BitVec.ofNat (f.eBits + 1) 1 := by
    simp [FAddV8.farNormResExp, h1]
  have hNormRound : FAddV8.farNormRound f s = (FAddV8.farSum f s).getLsbD 0 := by
    simp [FAddV8.farNormRound, h1]
  have hNormSticky : FAddV8.farNormSticky f s =
      ((FAddV8.farStickyBit f s || FAddV8.farRoundBit f s) || FAddV8.farGuardBit f s) := by
    simp [FAddV8.farNormSticky, h1]
  have hMan : (FAddV9.case1Man f s).extractLsb' 3 f.mBits = FAddV8.farResMan f s := by
    rw [hResMan, hNormMan]
    exact FAddV9.case1Man_mantissa f s
  have hRound : (FAddV9.case1Man f s).getLsbD 2 = FAddV8.farRoundBitAfterShift f s := by
    rw [hRoundAfter, hNormRound]
    exact FAddV9.case1Man_round f s
  have hSticky : ((FAddV9.case1Man f s).getLsbD 1 || (FAddV9.case1Man f s).getLsbD 0) =
      FAddV8.farStickyBitAfterShift f s := by
    rw [hStickyAfter, hNormSticky]
    exact FAddV9.case1Man_sticky f s
  have hExp : FAddV9.expXWide f s + BitVec.ofNat (f.eBits + 2) 1 =
      BitVec.signExtend (f.eBits + 2) (FAddV8.farResExp f s) := by
    rw [hResExp, hNormExp]
    exact FAddV9.expBase_case1_eq f s he
  have hCase : FAddV9.case1 f s = true := by
    rw [FAddV9.case1_eq_farSum, h1]
  have hR := FAddV9.roundCase_mantissa_eq f s rm hm (FAddV9.case1Man f s)
    (FAddV9.expXWide f s + BitVec.ofNat (f.eBits + 2) 1) hMan hRound hSticky
  have hE := FAddV9.roundCase_exp_eq f s rm (FAddV9.case1Man f s)
    (FAddV9.expXWide f s + BitVec.ofNat (f.eBits + 2) 1) hMan hRound hSticky hExp
  have hRoundBit := FAddV9.roundCase_roundBit f s rm (FAddV9.case1Man f s)
    (FAddV9.expXWide f s + BitVec.ofNat (f.eBits + 2) 1)
  have hStickyBit := FAddV9.roundCase_stickyBit f s rm (FAddV9.case1Man f s)
    (FAddV9.expXWide f s + BitVec.ofNat (f.eBits + 2) 1)
  unfold FAddV9.step2Far
  dsimp only
  rw [hBoth, hCase]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  exact ⟨hR, hE, hRoundBit.trans hRound, hStickyBit.trans hSticky⟩

private theorem FAddV9.far_case2_eq (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (hm : 1 ≤ f.mBits) (he : 1 ≤ f.eBits)
    (h1 : (FAddV8.farSum f s).getLsbD (f.mBits + 1) = false)
    (h2 : (FAddV8.farSum f s).getLsbD f.mBits = true)
    (hBoth : FAddV8.farBothSubnormal f s = false) :
    (FAddV9.step2Far f s rm).resManFinal = FAddV8.farResManFinal f s rm ∧
    (FAddV9.step2Far f s rm).expAdj = FAddV8.farExpAdj f s rm ∧
    (FAddV9.step2Far f s rm).roundBitAfterShift = FAddV8.farRoundBitAfterShift f s ∧
    (FAddV9.step2Far f s rm).stickyBitAfterShift = FAddV8.farStickyBitAfterShift f s := by
  have hResMan : FAddV8.farResMan f s = FAddV8.farNormResMan f s := by
    simp [FAddV8.farResMan, hBoth]
  have hResExp : FAddV8.farResExp f s = FAddV8.farNormResExp f s := by
    simp [FAddV8.farResExp, hBoth]
  have hRoundAfter : FAddV8.farRoundBitAfterShift f s = FAddV8.farNormRound f s := by
    simp [FAddV8.farRoundBitAfterShift, hBoth]
  have hStickyAfter : FAddV8.farStickyBitAfterShift f s = FAddV8.farNormSticky f s := by
    simp [FAddV8.farStickyBitAfterShift, hBoth]
  have hNormMan : FAddV8.farNormResMan f s =
      (FAddV8.farSum f s).extractLsb' 0 f.mBits := by
    unfold FAddV8.farNormResMan
    dsimp only
    rw [h1, h2]
    simp
  have hNormExp : FAddV8.farNormResExp f s =
      BitVec.signExtend (f.eBits + 1) s.expXActual := by
    unfold FAddV8.farNormResExp
    dsimp only
    rw [h1, h2]
    simp
  have hNormRound : FAddV8.farNormRound f s = FAddV8.farGuardBit f s := by
    unfold FAddV8.farNormRound
    dsimp only
    rw [h1, h2]
    simp
  have hNormSticky : FAddV8.farNormSticky f s =
      (FAddV8.farStickyBit f s || FAddV8.farRoundBit f s) := by
    unfold FAddV8.farNormSticky
    dsimp only
    rw [h1, h2]
    simp
  have hMan : (FAddV9.case2Man f s).extractLsb' 3 f.mBits = FAddV8.farResMan f s := by
    rw [hResMan, hNormMan]
    exact FAddV9.case2Man_mantissa f s
  have hRound : (FAddV9.case2Man f s).getLsbD 2 = FAddV8.farRoundBitAfterShift f s := by
    rw [hRoundAfter, hNormRound]
    exact FAddV9.case2Man_round f s
  have hSticky : ((FAddV9.case2Man f s).getLsbD 1 || (FAddV9.case2Man f s).getLsbD 0) =
      FAddV8.farStickyBitAfterShift f s := by
    rw [hStickyAfter, hNormSticky]
    exact FAddV9.case2Man_sticky f s
  have hExp : FAddV9.expXWide f s =
      BitVec.signExtend (f.eBits + 2) (FAddV8.farResExp f s) := by
    rw [hResExp, hNormExp]
    exact FAddV9.expBase_case2_eq f s he
  have hCase1 : FAddV9.case1 f s = false := by
    rw [FAddV9.case1_eq_farSum, h1]
  have hCase2 : FAddV9.case2 f s = true := by
    rw [FAddV9.case2_eq_farSum, h1, h2]
    simp
  have hR := FAddV9.roundCase_mantissa_eq f s rm hm (FAddV9.case2Man f s)
    (FAddV9.expXWide f s) hMan hRound hSticky
  have hE := FAddV9.roundCase_exp_eq f s rm (FAddV9.case2Man f s)
    (FAddV9.expXWide f s) hMan hRound hSticky hExp
  have hRoundBit := FAddV9.roundCase_roundBit f s rm (FAddV9.case2Man f s)
    (FAddV9.expXWide f s)
  have hStickyBit := FAddV9.roundCase_stickyBit f s rm (FAddV9.case2Man f s)
    (FAddV9.expXWide f s)
  unfold FAddV9.step2Far
  dsimp only
  rw [hBoth, hCase1, hCase2]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  exact ⟨hR, hE, hRoundBit.trans hRound, hStickyBit.trans hSticky⟩

private theorem FAddV9.far_case3_eq (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (hm : 1 ≤ f.mBits)
    (h1 : (FAddV8.farSum f s).getLsbD (f.mBits + 1) = false)
    (h2 : (FAddV8.farSum f s).getLsbD f.mBits = false)
    (hBoth : FAddV8.farBothSubnormal f s = false) :
    (FAddV9.step2Far f s rm).resManFinal = FAddV8.farResManFinal f s rm ∧
    (FAddV9.step2Far f s rm).expAdj = FAddV8.farExpAdj f s rm ∧
    (FAddV9.step2Far f s rm).roundBitAfterShift = FAddV8.farRoundBitAfterShift f s ∧
    (FAddV9.step2Far f s rm).stickyBitAfterShift = FAddV8.farStickyBitAfterShift f s := by
  have hResMan : FAddV8.farResMan f s = FAddV8.farNormResMan f s := by
    simp [FAddV8.farResMan, hBoth]
  have hResExp : FAddV8.farResExp f s = FAddV8.farNormResExp f s := by
    simp [FAddV8.farResExp, hBoth]
  have hRoundAfter : FAddV8.farRoundBitAfterShift f s = FAddV8.farNormRound f s := by
    simp [FAddV8.farRoundBitAfterShift, hBoth]
  have hStickyAfter : FAddV8.farStickyBitAfterShift f s = FAddV8.farNormSticky f s := by
    simp [FAddV8.farStickyBitAfterShift, hBoth]
  have hNormMan : FAddV8.farNormResMan f s =
      BitVec.ofNat f.mBits
        (((FAddV8.farSum f s).toNat % 2 ^ (f.mBits - 1)) * 2 +
          (if FAddV8.farGuardBit f s then 1 else 0)) := by
    unfold FAddV8.farNormResMan
    dsimp only
    rw [h1, h2]
    simp
  have hNormExp : FAddV8.farNormResExp f s =
      BitVec.signExtend (f.eBits + 1) (s.expXActual - BitVec.ofNat f.eBits 1) := by
    unfold FAddV8.farNormResExp
    dsimp only
    rw [h1, h2]
    simp
  have hNormRound : FAddV8.farNormRound f s = FAddV8.farRoundBit f s := by
    unfold FAddV8.farNormRound
    dsimp only
    rw [h1, h2]
    simp
  have hNormSticky : FAddV8.farNormSticky f s = FAddV8.farStickyBit f s := by
    unfold FAddV8.farNormSticky
    dsimp only
    rw [h1, h2]
    simp
  have hMan : (FAddV9.case3Man f s).extractLsb' 3 f.mBits = FAddV8.farResMan f s := by
    rw [hResMan, hNormMan, FAddV8.far_case3_mantissa_eq_append f s hm]
    exact FAddV9.case3Man_mantissa f s hm
  have hRound : (FAddV9.case3Man f s).getLsbD 2 = FAddV8.farRoundBitAfterShift f s := by
    rw [hRoundAfter, hNormRound]
    exact FAddV9.case3Man_round f s
  have hSticky : ((FAddV9.case3Man f s).getLsbD 1 || (FAddV9.case3Man f s).getLsbD 0) =
      FAddV8.farStickyBitAfterShift f s := by
    rw [hStickyAfter, hNormSticky]
    exact FAddV9.case3Man_sticky f s
  have hExp : FAddV9.expBaseCase3 f s =
      BitVec.signExtend (f.eBits + 2) (FAddV8.farResExp f s) := by
    rw [hResExp, hNormExp]
    rfl
  have hCase1 : FAddV9.case1 f s = false := by
    rw [FAddV9.case1_eq_farSum, h1]
  have hCase2 : FAddV9.case2 f s = false := by
    rw [FAddV9.case2_eq_farSum, h1, h2]
    simp
  have hR := FAddV9.roundCase_mantissa_eq f s rm hm (FAddV9.case3Man f s)
    (FAddV9.expBaseCase3 f s) hMan hRound hSticky
  have hE := FAddV9.roundCase_exp_eq f s rm (FAddV9.case3Man f s)
    (FAddV9.expBaseCase3 f s) hMan hRound hSticky hExp
  have hRoundBit := FAddV9.roundCase_roundBit f s rm (FAddV9.case3Man f s)
    (FAddV9.expBaseCase3 f s)
  have hStickyBit := FAddV9.roundCase_stickyBit f s rm (FAddV9.case3Man f s)
    (FAddV9.expBaseCase3 f s)
  unfold FAddV9.step2Far
  dsimp only
  rw [hBoth, hCase1, hCase2]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  exact ⟨hR, hE, hRoundBit.trans hRound, hStickyBit.trans hSticky⟩

private theorem FAddV9.adderResult_extract_eq_farSum (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.adderResult f s).extractLsb' 3 f.mBits =
      (FAddV8.farSum f s).extractLsb' 0 f.mBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [decide_eq_true hi, Bool.true_and]
  rw [FAddV9.adderResult_high_bit f s (3 + i) (by omega)]
  rw [show 3 + i - 3 = i by omega, Nat.zero_add]

private theorem FAddV9.adderResult_bit_m3 (f : Format) (s : FAddV9.Step1 f) :
    (FAddV9.adderResult f s).getLsbD (f.mBits + 3) =
      (FAddV8.farSum f s).getLsbD f.mBits := by
  rw [FAddV9.adderResult_high_bit f s (f.mBits + 3) (by omega)]
  rw [show f.mBits + 3 - 3 = f.mBits by omega]

private theorem FAddV9.roundingLogic_false_false (rm : RoundingMode) (sign lsb : Bool) :
    FAddV2.roundingLogic rm sign false false lsb = false := by
  cases rm <;> simp [FAddV2.roundingLogic]



private theorem bitvec_add_ofNat_zero {n : Nat} (x : BitVec n) :
    x + BitVec.ofNat n 0 = x := by
  change x + 0#n = x
  exact BitVec.add_zero x

private theorem ite_signExtend {v u : Nat} (b : Prop) [Decidable b]
    (x y : BitVec v) :
    (if b then BitVec.signExtend u x else BitVec.signExtend u y) =
      BitVec.signExtend u (if b then x else y) := by
  by_cases h : b <;> simp [h]

private theorem FAddV9.far_bothSubnormal_eq (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (hBoth : FAddV8.farBothSubnormal f s = true) :
    (FAddV9.step2Far f s rm).resManFinal = FAddV8.farResManFinal f s rm ∧
    (FAddV9.step2Far f s rm).expAdj = FAddV8.farExpAdj f s rm ∧
    (FAddV9.step2Far f s rm).roundBitAfterShift = FAddV8.farRoundBitAfterShift f s ∧
    (FAddV9.step2Far f s rm).stickyBitAfterShift = FAddV8.farStickyBitAfterShift f s := by
  have hIncFalse : FAddV8.farIncrement f s rm = false := by
    unfold FAddV8.farIncrement FAddV8.farRoundBitAfterShift FAddV8.farStickyBitAfterShift
    simp [hBoth, FAddV9.roundingLogic_false_false]
  have hCarryFalse : FAddV8.farCarryAfterPlus f s rm = false := by
    unfold FAddV8.farCarryAfterPlus FAddV8.farResManAfterPlus
    rw [hIncFalse]
    simp
  have hFinal : FAddV8.farResManFinal f s rm = FAddV8.farResMan f s := by
    unfold FAddV8.farResManFinal FAddV8.farResManAfterPlus
    rw [hCarryFalse, hIncFalse]
    simp only [Bool.false_eq_true, ite_false]
    rw [bitvec_add_ofNat_zero]
    exact extractLsb'_zeroExtend_low (FAddV8.farResMan f s)
  have hResManBoth : FAddV8.farResMan f s = (FAddV8.farSum f s).extractLsb' 0 f.mBits := by
    simp [FAddV8.farResMan, hBoth]
  have hExpAdj : FAddV8.farExpAdj f s rm =
      BitVec.signExtend (f.eBits + 2)
        (if (FAddV8.farSum f s).getLsbD f.mBits then
           BitVec.ofInt (f.eBits + 1) f.eMin
         else BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))) := by
    rw [FAddV8.farExpAdj_eq_add, hCarryFalse]
    simp only [Bool.false_eq_true, ite_false]
    rw [bitvec_add_ofNat_zero]
    unfold FAddV8.farResExp
    rw [hBoth]
    simp only [ite_true]
  have hRoundFalse : FAddV8.farRoundBitAfterShift f s = false := by
    simp [FAddV8.farRoundBitAfterShift, hBoth]
  have hStickyFalse : FAddV8.farStickyBitAfterShift f s = false := by
    simp [FAddV8.farStickyBitAfterShift, hBoth]
  have hManEq : (FAddV9.adderResult f s).extractLsb' 3 f.mBits =
      (FAddV8.farSum f s).extractLsb' 0 f.mBits :=
    FAddV9.adderResult_extract_eq_farSum f s
  unfold FAddV9.step2Far
  dsimp only
  rw [hBoth]
  simp only [ite_true]
  rw [hFinal, hResManBoth, hExpAdj, hRoundFalse, hStickyFalse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hManEq
  · rw [FAddV9.adderResult_bit_m3 f s]
    exact ite_signExtend (v := f.eBits + 1) (u := f.eBits + 2) _ _ _
  · rfl
  · rfl

private theorem FAddV9.far_fields_eq_v8 (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (hm : 1 ≤ f.mBits) (he : 1 ≤ f.eBits) :
    (FAddV9.step2Far f s rm).resSign = FAddV8.farResSign f s ∧
    (FAddV9.step2Far f s rm).resManFinal = FAddV8.farResManFinal f s rm ∧
    (FAddV9.step2Far f s rm).expAdj = FAddV8.farExpAdj f s rm ∧
    (FAddV9.step2Far f s rm).roundBitAfterShift = FAddV8.farRoundBitAfterShift f s ∧
    (FAddV9.step2Far f s rm).stickyBitAfterShift = FAddV8.farStickyBitAfterShift f s := by
  have hSign : (FAddV9.step2Far f s rm).resSign = FAddV8.farResSign f s := by
    rfl
  by_cases hBoth : FAddV8.farBothSubnormal f s = true
  · have h := FAddV9.far_bothSubnormal_eq f s rm hBoth
    rcases h with ⟨hMan, hExp, hRound, hSticky⟩
    exact ⟨hSign, hMan, hExp, hRound, hSticky⟩
  · have hBothFalse : FAddV8.farBothSubnormal f s = false := by
      cases h : FAddV8.farBothSubnormal f s <;> simp_all
    by_cases h1 : (FAddV8.farSum f s).getLsbD (f.mBits + 1) = true
    · have h := FAddV9.far_case1_eq f s rm hm he h1 hBothFalse
      rcases h with ⟨hMan, hExp, hRound, hSticky⟩
      exact ⟨hSign, hMan, hExp, hRound, hSticky⟩
    · have h1False : (FAddV8.farSum f s).getLsbD (f.mBits + 1) = false := by
        cases h : (FAddV8.farSum f s).getLsbD (f.mBits + 1) <;> simp_all
      by_cases h2 : (FAddV8.farSum f s).getLsbD f.mBits = true
      · have h := FAddV9.far_case2_eq f s rm hm he h1False h2 hBothFalse
        rcases h with ⟨hMan, hExp, hRound, hSticky⟩
        exact ⟨hSign, hMan, hExp, hRound, hSticky⟩
      · have h2False : (FAddV8.farSum f s).getLsbD f.mBits = false := by
          cases h : (FAddV8.farSum f s).getLsbD f.mBits <;> simp_all
        have h := FAddV9.far_case3_eq f s rm hm h1False h2False hBothFalse
        rcases h with ⟨hMan, hExp, hRound, hSticky⟩
        exact ⟨hSign, hMan, hExp, hRound, hSticky⟩

private theorem FAddV9.step3_eq_v8 (f : Format) (s : FAddV9.Step1 f)
    (far9 : FAddV9.Far f) (far8 : FAddV8.Far f) (close : FAddV9.Close f)
    (hSign : far9.resSign = far8.resSign)
    (hMan : far9.resManFinal = far8.resManFinal)
    (hExp : far9.expAdj = far8.expAdj)
    (hRound : far9.roundBitAfterShift = far8.roundBitAfterShift)
    (hSticky : far9.stickyBitAfterShift = far8.stickyBitAfterShift) :
    FAddV9.step3 f s far9 close = FAddV8.step3 f s far8 close := by
  unfold FAddV9.step3 FAddV8.step3
  dsimp only
  simp [hSign, hMan, hExp, hRound, hSticky]

private theorem FAddV9.step3_step2_eq_v8 (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (hm : 1 ≤ f.mBits) (he : 1 ≤ f.eBits) :
    FAddV9.step3 f s (FAddV9.step2Far f s rm) (FAddV9.step2Close f s rm) =
      FAddV8.step3 f s (FAddV8.step2Far f s rm) (FAddV8.step2Close f s rm) := by
  have h := FAddV9.far_fields_eq_v8 f s rm hm he
  rcases h with ⟨hSign, hMan, hExp, hRound, hSticky⟩
  exact FAddV9.step3_eq_v8 f s (FAddV9.step2Far f s rm)
    (FAddV8.step2Far f s rm) (FAddV9.step2Close f s rm)
    hSign hMan hExp hRound hSticky

theorem FAddV9_eq_FAddV8 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FAddV9 f a b rm tm = FAddV8 f a b rm tm := by
  have hm : 1 ≤ f.mBits := hf.2
  have he : 1 ≤ f.eBits := by
    have h := hf.1
    omega
  unfold FAddV9 FAddV8
  simp only [FAddV9.step1, FAddV9.step4]
  rw [FAddV9.step3_step2_eq_v8 f (FAddV8.step1 f a b) rm hm he]

theorem FAddV9_correct : FAddV9_correct_statement := by
  unfold FAddV9_correct_statement
  intro f hf a b rm tm
  have heq := FAddV9_eq_FAddV8 f hf a b rm tm
  have h8 := FAddV8_correct f hf a b rm tm
  rw [heq, h8]
  rfl

end Fpu
