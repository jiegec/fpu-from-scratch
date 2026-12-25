import Fpu.FAdd.Impl.FAddV11
import Fpu.FAdd.Spec.FAddV11Spec
import Fpu.FAdd.Proof.FAddV10Proof

/-!
# FAddV11 correctness proof

FAddV11 rounds the far and close paths by injecting mode-dependent constants
and truncating.  The proof first establishes the injection arithmetic, then
shows that the selected far-path candidate has its hidden bit set, and finally
reduces the far and close paths to V10 so that V10's correctness theorem
applies.
-/

namespace Fpu

/-! ### Rounding-injection arithmetic -/

private theorem FAddV11.zeroExtend_toNat {w v : Nat} (x : BitVec w) (h : w ≤ v) :
    (BitVec.zeroExtend v x).toNat = x.toNat := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  have hx := x.isLt
  have hpow : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by omega : 0 < 2) h
  omega

private theorem FAddV11.add_toNat_eq (m : Nat) (man : BitVec (m + 4))
    (inj : BitVec 3) :
    (BitVec.zeroExtend (m + 5) man + BitVec.zeroExtend (m + 5) inj).toNat =
      man.toNat + inj.toNat := by
  have hman : (BitVec.zeroExtend (m + 5) man).toNat = man.toNat :=
    FAddV11.zeroExtend_toNat man (by omega)
  have hinj : (BitVec.zeroExtend (m + 5) inj).toNat = inj.toNat :=
    FAddV11.zeroExtend_toNat inj (by omega)
  have hsumlt : man.toNat + inj.toNat < 2 ^ (m + 5) := by
    have h1 := man.isLt
    have h2 := inj.isLt
    have h2' : inj.toNat < 8 := by
      have h8 : (2 : Nat) ^ 3 = 8 := by decide
      rw [h8] at h2
      exact h2
    have hpow2 : 8 ≤ 2 ^ (m + 4) := by
      have h : (2 : Nat) ^ 3 ≤ 2 ^ (m + 4) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 3 ≤ m + 4)
      simpa using h
    have hpowbig : 2 ^ (m + 5) = 2 * 2 ^ (m + 4) := by
      rw [show m + 5 = (m + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  rw [BitVec.toNat_add, hman, hinj]
  exact Nat.mod_eq_of_lt hsumlt

private theorem FAddV11.div8_carry (low inj : Nat) (hl : low < 8) (hi : inj < 8) :
    (low + inj) / 8 = (if 8 ≤ low + inj then 1 else 0) := by
  by_cases h : 8 ≤ low + inj
  · have hdiv : (low + inj) / 8 = 1 := by
      apply Nat.div_eq_of_lt_le (k := 1) (n := 8) <;> omega
    simp [h, hdiv]
  · have hlt : low + inj < 8 := by omega
    have hdiv : (low + inj) / 8 = 0 := Nat.div_eq_of_lt hlt
    simp [h, hdiv]

private theorem FAddV11.roundedBase_eq (f : Format) (hf : f.Valid)
    (man : BitVec (f.mBits + 4)) (inj : BitVec 3) :
    (BitVec.zeroExtend (f.mBits + 5) man +
        BitVec.zeroExtend (f.mBits + 5) inj).extractLsb' 3 f.mBits =
      man.extractLsb' 3 f.mBits +
        BitVec.ofNat f.mBits
          (if 8 ≤ (man.extractLsb' 0 3).toNat + inj.toNat then 1 else 0) := by
  let m := f.mBits
  let low := (man.extractLsb' 0 3).toNat
  let q := man.toNat / 8
  let mant := (man.extractLsb' 3 m).toNat
  let c := if 8 ≤ low + inj.toNat then 1 else 0
  have hm1 : 1 ≤ m := hf.2
  have hlowmax : low < 8 := by
    dsimp [low]
    exact Nat.mod_lt _ (by omega)
  have hinjmax : inj.toNat < 8 := by
    have h := inj.isLt
    have h8 : (2 : Nat) ^ 3 = 8 := by decide
    rw [h8] at h
    exact h
  have hlow : low = man.toNat % 8 := by
    dsimp [low]
  have hmant : mant = q % 2 ^ m := by
    dsimp [mant, q, m]
    rw [Nat.shiftRight_eq_div_pow]
  have hman_eq : man.toNat = 8 * q + low := by
    dsimp [q]
    rw [hlow]
    exact (Nat.div_add_mod man.toNat 8).symm
  have hsum : (BitVec.zeroExtend (f.mBits + 5) man +
      BitVec.zeroExtend (f.mBits + 5) inj).toNat = man.toNat + inj.toNat :=
    FAddV11.add_toNat_eq f.mBits man inj
  have h2 : 2 ≤ 2 ^ m := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) hm1
    simpa using h
  have hc_lt : c < 2 ^ m := by
    dsimp [c]
    by_cases h : 8 ≤ low + inj.toNat
    · simp [h]
      omega
    · simp [h]
      omega
  have hcmod : c % 2 ^ m = c := Nat.mod_eq_of_lt hc_lt
  have hcdef : c = (if 8 ≤ low + inj.toNat then 1 else 0) := rfl
  apply BitVec.toNat_inj.mp
  rw [BitVec.extractLsb'_toNat, hsum, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have h8 : (2 : Nat) ^ 3 = 8 := by decide
  rw [h8]
  change ((man.toNat + inj.toNat) / 8) % 2 ^ m = (mant + c % 2 ^ m) % 2 ^ m
  rw [hcmod, hman_eq]
  have hdiv : ((8 * q + low) + inj.toNat) / 8 = q + c := by
    rw [show (8 * q + low) + inj.toNat = 8 * q + (low + inj.toNat) by omega]
    rw [Nat.mul_add_div (m := 8) (by omega) q (low + inj.toNat)]
    rw [FAddV11.div8_carry low inj.toNat hlowmax hinjmax]
  have hqmod : q % 2 ^ m = mant := hmant.symm
  have hmant_lt : mant < 2 ^ m := by
    dsimp [mant]
    exact (man.extractLsb' 3 m).isLt
  have hmantmod : mant % 2 ^ m = mant := Nat.mod_eq_of_lt hmant_lt
  rw [hdiv, Nat.add_mod, Nat.add_mod, hcmod]
  rw [hqmod, hmantmod, hcmod]

private theorem FAddV11.bitvec3_toNat_eq (x : BitVec 3) :
    x.toNat =
      4 * (if x.getLsbD 2 then 1 else 0) +
      2 * (if x.getLsbD 1 then 1 else 0) +
      (if x.getLsbD 0 then 1 else 0) := by
  have hx := x.isLt
  have hcases : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
      x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 := by omega
  have h0 := getLsbD_eq_decide_mod x 0
  have h1 := getLsbD_eq_decide_mod x 1
  have h2 := getLsbD_eq_decide_mod x 2
  rcases hcases with h | h | h | h | h | h | h | h <;>
    rw [h] at h0 h1 h2 ⊢ <;>
    rw [h0, h1, h2] <;>
    decide

private theorem FAddV11.extractLsb_low_getLsbD {m : Nat} (man : BitVec (m + 4))
    (i : Nat) (hi : i < 3) :
    (man.extractLsb' 0 3).getLsbD i = man.getLsbD i := by
  rw [getLsbD_eq_decide_mod, getLsbD_eq_decide_mod]
  have hlow : (man.extractLsb' 0 3).toNat = man.toNat % 8 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rw [hlow]
  have hdiv : (2 : Nat) ^ (i + 1) ∣ 8 := by
    have h3 : i + 1 ≤ 3 := by omega
    have h := Nat.pow_dvd_pow 2 h3
    have h8 : (2 : Nat) ^ 3 = 8 := by decide
    rw [h8] at h
    exact h
  rw [Nat.mod_mod_of_dvd man.toNat hdiv]

private theorem FAddV11.low_toNat_bits {m : Nat} (man : BitVec (m + 4)) :
    (man.extractLsb' 0 3).toNat =
      4 * (if man.getLsbD 2 then 1 else 0) +
      2 * (if man.getLsbD 1 then 1 else 0) +
      (if man.getLsbD 0 then 1 else 0) := by
  have h := FAddV11.bitvec3_toNat_eq (man.extractLsb' 0 3)
  rw [FAddV11.extractLsb_low_getLsbD man 2 (by omega),
    FAddV11.extractLsb_low_getLsbD man 1 (by omega),
    FAddV11.extractLsb_low_getLsbD man 0 (by omega)] at h
  exact h

private theorem FAddV11.low_ge4_decide {m : Nat} (man : BitVec (m + 4)) :
    decide (4 ≤ (man.extractLsb' 0 3).toNat) = man.getLsbD 2 := by
  have hlow := FAddV11.low_toNat_bits man
  cases h2 : man.getLsbD 2 <;> cases h1 : man.getLsbD 1 <;>
    cases h0 : man.getLsbD 0 <;>
    rw [hlow, h2, h1, h0] <;> decide

private theorem FAddV11.low_ge1_decide {m : Nat} (man : BitVec (m + 4)) :
    decide (1 ≤ (man.extractLsb' 0 3).toNat) =
      (man.getLsbD 2 || (man.getLsbD 1 || man.getLsbD 0)) := by
  have hlow := FAddV11.low_toNat_bits man
  cases h2 : man.getLsbD 2 <;> cases h1 : man.getLsbD 1 <;>
    cases h0 : man.getLsbD 0 <;>
    rw [hlow, h2, h1, h0] <;> decide

private theorem FAddV11.decide_congr {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) : decide p = decide q := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

private theorem FAddV11.decide_ge8_add4 (m : Nat) (man : BitVec (m + 4)) :
    decide (8 ≤ (man.extractLsb' 0 3).toNat + 4) = man.getLsbD 2 := by
  have hiff : (8 ≤ (man.extractLsb' 0 3).toNat + 4) ↔
      (4 ≤ (man.extractLsb' 0 3).toNat) := by omega
  rw [FAddV11.decide_congr hiff, FAddV11.low_ge4_decide]

private theorem FAddV11.decide_ge8_add7 (m : Nat) (man : BitVec (m + 4)) :
    decide (8 ≤ (man.extractLsb' 0 3).toNat + 7) =
      (man.getLsbD 2 || (man.getLsbD 1 || man.getLsbD 0)) := by
  have hiff : (8 ≤ (man.extractLsb' 0 3).toNat + 7) ↔
      (1 ≤ (man.extractLsb' 0 3).toNat) := by omega
  rw [FAddV11.decide_congr hiff, FAddV11.low_ge1_decide]

private theorem FAddV11.decide_ge8_add0 (m : Nat) (man : BitVec (m + 4)) :
    decide (8 ≤ (man.extractLsb' 0 3).toNat) = false := by
  have hlt : (man.extractLsb' 0 3).toNat < 8 := (man.extractLsb' 0 3).isLt
  exact decide_eq_false_iff_not.mpr (by omega)

private theorem FAddV11.injection_carry_eq (m : Nat) (rm : RoundingMode)
    (sign : Bool) (man : BitVec (m + 4)) :
    decide (8 ≤ (man.extractLsb' 0 3).toNat +
        (FAddV11.injection rm sign).toNat) =
      (if rm = RoundingMode.RNE then man.getLsbD 2
       else FAddV2.roundingLogic rm sign (man.getLsbD 2)
         (man.getLsbD 1 || man.getLsbD 0)
         ((man.extractLsb' 3 m).getLsbD 0)) := by
  by_cases hrm : rm = RoundingMode.RNE
  · subst hrm
    have hinj : (FAddV11.injection RoundingMode.RNE sign).toNat = 4 := by
      simp [FAddV11.injection, BitVec.toNat_ofNat]
    change decide (8 ≤ (man.extractLsb' 0 3).toNat +
      (FAddV11.injection RoundingMode.RNE sign).toNat) = man.getLsbD 2
    rw [hinj, FAddV11.decide_ge8_add4]
  · have hif : (if rm = RoundingMode.RNE then man.getLsbD 2
        else FAddV2.roundingLogic rm sign (man.getLsbD 2)
          (man.getLsbD 1 || man.getLsbD 0)
          ((man.extractLsb' 3 m).getLsbD 0)) =
        FAddV2.roundingLogic rm sign (man.getLsbD 2)
          (man.getLsbD 1 || man.getLsbD 0)
          ((man.extractLsb' 3 m).getLsbD 0) := ite_eq_right hrm
    rw [hif]
    cases rm
    · exact absurd rfl hrm
    · -- RTZ
      have hinj : (FAddV11.injection RoundingMode.RTZ sign).toNat = 0 := by
        simp [FAddV11.injection, BitVec.toNat_ofNat]
      rw [hinj, Nat.add_zero, FAddV11.decide_ge8_add0]
      simp [FAddV2.roundingLogic]
    · -- RUP
      cases sign
      · have hinj : (FAddV11.injection RoundingMode.RUP false).toNat = 7 := by
          simp [FAddV11.injection, BitVec.toNat_ofNat]
        rw [hinj, FAddV11.decide_ge8_add7]
        simp [FAddV2.roundingLogic]
      · have hinj : (FAddV11.injection RoundingMode.RUP true).toNat = 0 := by
          simp [FAddV11.injection, BitVec.toNat_ofNat]
        rw [hinj, Nat.add_zero, FAddV11.decide_ge8_add0]
        simp [FAddV2.roundingLogic]
    · -- RDN
      cases sign
      · have hinj : (FAddV11.injection RoundingMode.RDN false).toNat = 0 := by
          simp [FAddV11.injection, BitVec.toNat_ofNat]
        rw [hinj, Nat.add_zero, FAddV11.decide_ge8_add0]
        simp [FAddV2.roundingLogic]
      · have hinj : (FAddV11.injection RoundingMode.RDN true).toNat = 7 := by
          simp [FAddV11.injection, BitVec.toNat_ofNat]
        rw [hinj, FAddV11.decide_ge8_add7]
        simp [FAddV2.roundingLogic]
    · -- RNA
      have hinj : (FAddV11.injection RoundingMode.RNA sign).toNat = 4 := by
        simp [FAddV11.injection, BitVec.toNat_ofNat]
      rw [hinj, FAddV11.decide_ge8_add4]
      simp [FAddV2.roundingLogic]

private theorem FAddV11.low3_sum_toNat (m : Nat) (man : BitVec (m + 4))
    (inj : BitVec 3) :
    ((BitVec.zeroExtend (m + 5) man +
        BitVec.zeroExtend (m + 5) inj).extractLsb' 0 3).toNat =
      ((man.extractLsb' 0 3).toNat + inj.toNat) % 8 := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, FAddV11.add_toNat_eq]
  have hman : man.toNat % 8 = (man.extractLsb' 0 3).toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hinjlt : inj.toNat < 8 := by
    have h := inj.isLt
    have h8 : (2 : Nat) ^ 3 = 8 := by decide
    rw [h8] at h
    exact h
  have h8 : (2 : Nat) ^ 3 = 8 := by decide
  rw [h8, Nat.add_mod, Nat.mod_eq_of_lt hinjlt, hman]

private theorem FAddV11.rne_low3Zero (m : Nat) (sign : Bool)
    (man : BitVec (m + 4)) :
    decide (((BitVec.zeroExtend (m + 5) man +
        BitVec.zeroExtend (m + 5)
          (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 0 3).toNat = 0) =
      (man.getLsbD 2 && !(man.getLsbD 1 || man.getLsbD 0)) := by
  have hinj : (FAddV11.injection RoundingMode.RNE sign).toNat = 4 := by
    simp [FAddV11.injection, BitVec.toNat_ofNat]
  rw [FAddV11.low3_sum_toNat, hinj]
  have hlow := FAddV11.low_toNat_bits man
  cases h2 : man.getLsbD 2 <;> cases h1 : man.getLsbD 1 <;>
    cases h0 : man.getLsbD 0 <;>
    rw [hlow, h2, h1, h0] <;> decide

private theorem FAddV11.clearLsb_toNat {w : Nat} (x : BitVec w) :
    (FAddV11.clearLsb x).toNat = x.toNat - x.toNat % 2 := by
  unfold FAddV11.clearLsb
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hx := x.isLt
  have hmodle : x.toNat % 2 ≤ x.toNat := Nat.mod_le x.toNat 2
  omega

private theorem FAddV11.two_pow_sub_one_mod_two {m : Nat} (hm : 1 ≤ m) :
    (2 ^ m - 1) % 2 = 1 := by
  have h1 : 2 ^ m = 2 ^ ((m - 1) + 1) := by
    congr 1
    omega
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc
      2 ^ m = 2 ^ ((m - 1) + 1) := h1
      _ = 2 ^ (m - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (m - 1) := Nat.mul_comm _ _
  have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have hsub : 2 ^ m - 1 = 1 + 2 * (2 ^ (m - 1) - 1) := by omega
  rw [hsub, Nat.add_mul_mod_self_left]

private theorem FAddV11.clearLsb_add_one_eq {m : Nat} (hm : 1 ≤ m) (x : BitVec m) :
    FAddV11.clearLsb (x + BitVec.ofNat m 1) =
      x + BitVec.ofNat m (if x.getLsbD 0 then 1 else 0) := by
  let y := x + BitVec.ofNat m 1
  apply BitVec.toNat_inj.mp
  have hxlt := x.isLt
  have hpow2 : 2 ∣ 2 ^ m := Nat.pow_dvd_pow 2 hm
  have hpar := Nat.mod_two_eq_zero_or_one x.toNat
  rcases hpar with h0 | h1
  · have hbit : x.getLsbD 0 = false := by
      rw [getLsbD_eq_decide_mod]
      have h20 : (2 : Nat) ^ 0 = 1 := by decide
      have h21 : 0 + 1 = 1 := by decide
      rw [h20, h21, h0]
      decide
    have hne : x.toNat ≠ 2 ^ m - 1 := by
      intro heq
      have hmod := FAddV11.two_pow_sub_one_mod_two hm
      rw [← heq] at hmod
      omega
    have hx1lt : x.toNat + 1 < 2 ^ m := by omega
    have hR : x + BitVec.ofNat m (if x.getLsbD 0 then 1 else 0) = x := by
      rw [hbit]
      simp
    rw [hR]
    change (FAddV11.clearLsb y).toNat = x.toNat
    have hy : y.toNat = x.toNat + 1 := by
      dsimp [y]
      have h1n : (1#m).toNat = 1 := by
        change (BitVec.ofNat m 1).toNat = 1
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos m; omega)
      rw [h1n]
      exact Nat.mod_eq_of_lt hx1lt
    have hxm1 : (x.toNat + 1) % 2 = 1 := by
      rw [Nat.add_mod, h0]
    rw [FAddV11.clearLsb_toNat, hy, hxm1]
    omega
  · have hbit : x.getLsbD 0 = true := by
      rw [getLsbD_eq_decide_mod]
      have h20 : (2 : Nat) ^ 0 = 1 := by decide
      have h21 : 0 + 1 = 1 := by decide
      rw [h20, h21, h1]
      decide
    have hparity : ((x.toNat + 1) % 2 ^ m) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd (x.toNat + 1) hpow2, Nat.add_mod, h1]
    have hR : x + BitVec.ofNat m (if x.getLsbD 0 then 1 else 0) = y := by
      rw [hbit]
      simp [y]
    rw [hR]
    change (FAddV11.clearLsb y).toNat = y.toNat
    have hy : y.toNat = (x.toNat + 1) % 2 ^ m := by
      dsimp [y]
      have h1n : (1#m).toNat = 1 := by
        change (BitVec.ofNat m 1).toNat = 1
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos m; omega)
      rw [h1n]
    rw [FAddV11.clearLsb_toNat, hy, hparity]
    omega

private theorem FAddV11.ite_one_zero_of_decide (p : Prop) [Decidable p] :
    (if p then (1 : Nat) else 0) = (if decide p then 1 else 0) := by
  by_cases h : p <;> simp [h]

private theorem FAddV11.roundedBase_rne_eq (f : Format) (hf : f.Valid)
    (sign : Bool) (man : BitVec (f.mBits + 4)) :
    (BitVec.zeroExtend (f.mBits + 5) man +
        BitVec.zeroExtend (f.mBits + 5)
          (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 3 f.mBits =
      man.extractLsb' 3 f.mBits +
        BitVec.ofNat f.mBits (if man.getLsbD 2 then 1 else 0) := by
  rw [FAddV11.roundedBase_eq f hf man (FAddV11.injection RoundingMode.RNE sign)]
  have hinj : (FAddV11.injection RoundingMode.RNE sign).toNat = 4 := by
    simp [FAddV11.injection, BitVec.toNat_ofNat]
  rw [hinj]
  rw [FAddV11.ite_one_zero_of_decide (8 ≤ (man.extractLsb' 0 3).toNat + 4)]
  rw [FAddV11.decide_ge8_add4]

private theorem FAddV11.roundedBase_inc_eq (f : Format) (hf : f.Valid)
    (sign : Bool) (rm : RoundingMode) (man : BitVec (f.mBits + 4))
    (hrm : rm ≠ RoundingMode.RNE) :
    (BitVec.zeroExtend (f.mBits + 5) man +
        BitVec.zeroExtend (f.mBits + 5)
          (FAddV11.injection rm sign)).extractLsb' 3 f.mBits =
      man.extractLsb' 3 f.mBits + BitVec.ofNat f.mBits
        (if FAddV2.roundingLogic rm sign (man.getLsbD 2)
            (man.getLsbD 1 || man.getLsbD 0)
            ((man.extractLsb' 3 f.mBits).getLsbD 0) then 1 else 0) := by
  rw [FAddV11.roundedBase_eq f hf man (FAddV11.injection rm sign)]
  rw [FAddV11.ite_one_zero_of_decide
    (8 ≤ (man.extractLsb' 0 3).toNat + (FAddV11.injection rm sign).toNat)]
  have hdec := FAddV11.injection_carry_eq f.mBits rm sign man
  rw [ite_eq_right hrm] at hdec
  rw [hdec]

private theorem FAddV11.rne_low3Zero_iff (m : Nat) (sign : Bool)
    (man : BitVec (m + 4)) :
    (((BitVec.zeroExtend (m + 5) man +
        BitVec.zeroExtend (m + 5)
          (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 0 3).toNat = 0) ↔
      (man.getLsbD 2 && !(man.getLsbD 1 || man.getLsbD 0)) = true := by
  have h := FAddV11.rne_low3Zero m sign man
  constructor
  · intro hp
    have hd : decide (((BitVec.zeroExtend (m + 5) man +
        BitVec.zeroExtend (m + 5)
          (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 0 3).toNat = 0) =
        true := by simp [hp]
    rw [h] at hd
    exact hd
  · intro hb
    have hd : decide (((BitVec.zeroExtend (m + 5) man +
        BitVec.zeroExtend (m + 5)
          (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 0 3).toNat = 0) =
        true := by
      rw [h, hb]
    exact of_decide_eq_true hd

private theorem FAddV11.rne_roundedMan_eq (f : Format) (hf : f.Valid)
    (sign : Bool) (man : BitVec (f.mBits + 4)) :
    (if (((BitVec.zeroExtend (f.mBits + 5) man +
        BitVec.zeroExtend (f.mBits + 5)
          (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 0 3).toNat = 0)
      then FAddV11.clearLsb
        ((BitVec.zeroExtend (f.mBits + 5) man +
          BitVec.zeroExtend (f.mBits + 5)
            (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 3 f.mBits)
      else
        ((BitVec.zeroExtend (f.mBits + 5) man +
          BitVec.zeroExtend (f.mBits + 5)
            (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 3 f.mBits)) =
      man.extractLsb' 3 f.mBits + BitVec.ofNat f.mBits
        (if FAddV2.roundingLogic RoundingMode.RNE sign (man.getLsbD 2)
            (man.getLsbD 1 || man.getLsbD 0)
            ((man.extractLsb' 3 f.mBits).getLsbD 0) then 1 else 0) := by
  have hbase := FAddV11.roundedBase_rne_eq f hf sign man
  have hiff := FAddV11.rne_low3Zero_iff f.mBits sign man
  cases h2 : man.getLsbD 2
  · have hP : ¬ (((BitVec.zeroExtend (f.mBits + 5) man +
        BitVec.zeroExtend (f.mBits + 5)
          (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 0 3).toNat = 0) := by
      rw [hiff, h2]
      simp
    rw [ite_eq_right hP, hbase, h2]
    have hlogic : FAddV2.roundingLogic RoundingMode.RNE sign false
        (man.getLsbD 1 || man.getLsbD 0)
        ((man.extractLsb' 3 f.mBits).getLsbD 0) = false := by
      simp [FAddV2.roundingLogic]
    rw [hlogic]
  · cases hs : (man.getLsbD 1 || man.getLsbD 0)
    · have hP : (((BitVec.zeroExtend (f.mBits + 5) man +
          BitVec.zeroExtend (f.mBits + 5)
            (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 0 3).toNat = 0) := by
        rw [hiff, h2, hs]
        simp
      rw [ite_eq_left hP, hbase, h2]
      have hlogic : FAddV2.roundingLogic RoundingMode.RNE sign true false
          ((man.extractLsb' 3 f.mBits).getLsbD 0) =
            ((man.extractLsb' 3 f.mBits).getLsbD 0) := by
        simp [FAddV2.roundingLogic]
      rw [hlogic]
      change FAddV11.clearLsb
          (man.extractLsb' 3 f.mBits + BitVec.ofNat f.mBits 1) =
        man.extractLsb' 3 f.mBits + BitVec.ofNat f.mBits
          (if (man.extractLsb' 3 f.mBits).getLsbD 0 then 1 else 0)
      rw [FAddV11.clearLsb_add_one_eq hf.2]
    · have hP : ¬ (((BitVec.zeroExtend (f.mBits + 5) man +
          BitVec.zeroExtend (f.mBits + 5)
            (FAddV11.injection RoundingMode.RNE sign)).extractLsb' 0 3).toNat = 0) := by
        rw [hiff, h2, hs]
        simp
      rw [ite_eq_right hP, hbase, h2]
      have hlogic : FAddV2.roundingLogic RoundingMode.RNE sign true true
          ((man.extractLsb' 3 f.mBits).getLsbD 0) = true := by
        simp [FAddV2.roundingLogic]
      rw [hlogic]

private theorem FAddV11.roundCase_man_eq_v9 (f : Format) (hf : f.Valid)
    (s : FAddV10.Step1 f) (rm : RoundingMode)
    (man : BitVec (f.mBits + 4)) (baseExp : BitVec (f.eBits + 2)) :
    (FAddV11.roundCaseInjection f s rm man baseExp).1 =
      (FAddV9.roundCase f (FAddV10.toV9Step1 f s) rm man baseExp).1 := by
  unfold FAddV11.roundCaseInjection FAddV9.roundCase
  dsimp only
  rw [show (FAddV10.toV9Step1 f s).signX = s.signX from rfl]
  by_cases hrm : rm = RoundingMode.RNE
  · subst hrm
    simp only [true_and]
    rw [FAddV11.rne_roundedMan_eq f hf s.signX man]
  · have hsel :
        (if (rm = RoundingMode.RNE ∧
            ((BitVec.zeroExtend (f.mBits + 5) man +
              BitVec.zeroExtend (f.mBits + 5)
                (FAddV11.injection rm s.signX)).extractLsb' 0 3).toNat = 0)
          then FAddV11.clearLsb
            ((BitVec.zeroExtend (f.mBits + 5) man +
              BitVec.zeroExtend (f.mBits + 5)
                (FAddV11.injection rm s.signX)).extractLsb' 3 f.mBits)
          else
            ((BitVec.zeroExtend (f.mBits + 5) man +
              BitVec.zeroExtend (f.mBits + 5)
                (FAddV11.injection rm s.signX)).extractLsb' 3 f.mBits)) =
          ((BitVec.zeroExtend (f.mBits + 5) man +
            BitVec.zeroExtend (f.mBits + 5)
              (FAddV11.injection rm s.signX)).extractLsb' 3 f.mBits) :=
      ite_eq_right (fun h => hrm h.1)
    rw [hsel]
    rw [FAddV11.roundedBase_inc_eq f hf s.signX rm man hrm]

private theorem FAddV11.bool_eq_false_of_ne_true {b : Bool} (h : ¬ b = true) :
    b = false := by
  cases b <;> simp_all

private theorem FAddV11.man_toNat_decomp (m : Nat) (man : BitVec (m + 4)) :
    man.toNat =
      (if man.getLsbD (m + 3) then 1 else 0) * 2 ^ (m + 3) +
      (man.extractLsb' 3 m).toNat * 8 +
      (man.extractLsb' 0 3).toNat := by
  let n := man.toNat
  let low := (man.extractLsb' 0 3).toNat
  let q := n / 8
  let mid := (man.extractLsb' 3 m).toNat
  let top := man.getLsbD (m + 3)
  have hnlt : n < 2 ^ (m + 4) := man.isLt
  have hlowlt : low < 8 := (man.extractLsb' 0 3).isLt
  have hlow : low = n % 8 := by
    dsimp [low, n]
  have hnq : n = 8 * q + low := by
    dsimp [q]
    rw [hlow]
    exact (Nat.div_add_mod n 8).symm
  have hmid : mid = q % 2 ^ m := by
    dsimp [mid, q, n]
    rw [Nat.shiftRight_eq_div_pow]
  have hqlt : q < 2 ^ (m + 1) := by
    have hpow4 : 2 ^ (m + 4) = 8 * 2 ^ (m + 1) := by
      rw [show m + 4 = 3 + (m + 1) by omega, Nat.pow_add]
    omega
  have hpow3 : 2 ^ (m + 3) = 8 * 2 ^ m := by
    rw [show m + 3 = 3 + m by omega, Nat.pow_add]
  have htop_iff : top = true ↔ 2 ^ (m + 3) ≤ n := by
    dsimp [top, n]
    exact getLsbD_eq_true_iff_two_pow_le man (m + 3) man.isLt
  have hqequiv : 2 ^ m ≤ q ↔ 2 ^ (m + 3) ≤ n := by
    constructor
    · intro hq
      have : 8 * 2 ^ m ≤ 8 * q := Nat.mul_le_mul_left 8 hq
      omega
    · intro hn
      by_cases hq : 2 ^ m ≤ q
      · exact hq
      · exfalso
        omega
  have hd : q / 2 ^ m = if top then 1 else 0 := by
    by_cases ht : top = true
    · have hle : 2 ^ m ≤ q := hqequiv.mpr (htop_iff.mp ht)
      have hdiv : q / 2 ^ m = 1 := by
        apply Nat.div_eq_of_lt_le (k := 1) (n := 2 ^ m)
        · simpa using hle
        · have hpow : (1 + 1) * 2 ^ m = 2 ^ (m + 1) := by
            rw [show (1 + 1 : Nat) = 2 by decide, Nat.pow_succ, Nat.mul_comm]
          rw [hpow]
          exact hqlt
      rw [hdiv, ite_eq_left ht]
    · have htopF : top = false := FAddV11.bool_eq_false_of_ne_true ht
      have hq_lt : q < 2 ^ m := by
        by_cases hq : 2 ^ m ≤ q
        · have hnge := hqequiv.mp hq
          have htopT := htop_iff.mpr hnge
          rw [htopF] at htopT
          cases htopT
        · omega
      have hdiv : q / 2 ^ m = 0 := Nat.div_eq_of_lt hq_lt
      have hnot : ¬ top = true := by
        rw [htopF]
        simp
      rw [hdiv, ite_eq_right hnot]
  have hqeq : q = 2 ^ m * (q / 2 ^ m) + mid := by
    have h := Nat.div_add_mod q (2 ^ m)
    rw [← hmid] at h
    exact h.symm
  have hqeq' : q = 2 ^ m * (if top then 1 else 0) + mid := by
    rw [← hd]
    exact hqeq
  change n =
    (if top then 1 else 0) * 2 ^ (m + 3) + mid * 8 + low
  rw [hnq, hqeq']
  by_cases ht : top = true
  · rw [ite_eq_left ht]
    omega
  · rw [ite_eq_right ht]
    omega

private theorem FAddV11.decide_and_eq (a b c : Bool) :
    decide (a = true ∧ b = true ∧ c = true) = (a && (b && c)) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem FAddV11.andR_true_iff {m : Nat} (x : BitVec m) :
    FAddV9.andR x = true ↔ x.toNat = 2 ^ m - 1 := by
  unfold FAddV9.andR
  constructor
  · intro h
    exact of_decide_eq_true h
  · intro h
    rw [decide_eq_true_eq]
    exact h

private theorem FAddV11.carry_eq_top_and (m : Nat) (man : BitVec (m + 4))
    (inj : BitVec 3) :
    (BitVec.zeroExtend (m + 5) man + BitVec.zeroExtend (m + 5) inj).getLsbD (m + 4) =
      (man.getLsbD (m + 3) &&
        (decide (8 ≤ (man.extractLsb' 0 3).toNat + inj.toNat) &&
          FAddV9.andR (man.extractLsb' 3 m))) := by
  let n := man.toNat
  let low := (man.extractLsb' 0 3).toNat
  let mid := (man.extractLsb' 3 m).toNat
  let top := man.getLsbD (m + 3)
  let c3 := decide (8 ≤ low + inj.toNat)
  let topN := if top then 1 else 0
  let c3n := if c3 then 1 else 0
  let lowmod := (low + inj.toNat) % 8
  let sum := BitVec.zeroExtend (m + 5) man + BitVec.zeroExtend (m + 5) inj
  have hlowlt : low < 8 := (man.extractLsb' 0 3).isLt
  have hinjlt : inj.toNat < 8 := by
    have h := inj.isLt
    have h8 : (2 : Nat) ^ 3 = 8 := by decide
    rw [h8] at h
    exact h
  have hmidlt : mid < 2 ^ m := (man.extractLsb' 3 m).isLt
  have hlowmodlt : lowmod < 8 := Nat.mod_lt _ (by omega)
  have hpow3 : 2 ^ (m + 3) = 8 * 2 ^ m := by
    rw [show m + 3 = 3 + m by omega, Nat.pow_add]
  have hpow4 : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by
    have h1 : 2 ^ (m + 4) = 2 ^ ((m + 3) + 1) := by
      congr 1
    calc
      2 ^ (m + 4) = 2 ^ ((m + 3) + 1) := h1
      _ = 2 ^ (m + 3) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (m + 3) := Nat.mul_comm _ _
  have hn : n = topN * 2 ^ (m + 3) + mid * 8 + low := by
    dsimp [n, topN, mid, low, top]
    exact FAddV11.man_toNat_decomp m man
  have hsum_toNat : sum.toNat = n + inj.toNat := by
    dsimp [sum, n]
    exact FAddV11.add_toNat_eq m man inj
  have hdiv_carry := FAddV11.div8_carry low inj.toNat hlowlt hinjlt
  have hc3n_eq : (low + inj.toNat) / 8 = c3n := by
    rw [hdiv_carry]
    dsimp [c3n, c3]
    by_cases h : 8 ≤ low + inj.toNat <;> simp [h]
  have hdiv : low + inj.toNat = 8 * c3n + lowmod := by
    have h := Nat.div_add_mod (low + inj.toNat) 8
    rw [hc3n_eq] at h
    dsimp [lowmod]
    exact h.symm
  have hsumN : sum.toNat = topN * 2 ^ (m + 3) + 8 * (mid + c3n) + lowmod := by
    have hreassoc : topN * 2 ^ (m + 3) + mid * 8 + low + inj.toNat =
        topN * 2 ^ (m + 3) + mid * 8 + (low + inj.toNat) := by omega
    rw [hsum_toNat, hn, hreassoc, hdiv]
    omega
  have hsummod : sum.toNat % 2 ^ (m + 4 + 1) = sum.toNat :=
    Nat.mod_eq_of_lt sum.isLt
  have hdec : sum.getLsbD (m + 4) = decide (2 ^ (m + 4) ≤ sum.toNat) := by
    rw [getLsbD_eq_decide_mod, hsummod]
  have hiff : 2 ^ (m + 4) ≤ sum.toNat ↔
      (top = true ∧ c3 = true ∧ FAddV9.andR (man.extractLsb' 3 m) = true) := by
    by_cases ht : top = true
    · by_cases hc : c3 = true
      · by_cases ha : FAddV9.andR (man.extractLsb' 3 m) = true
        · have htopN : topN = 1 := by
            dsimp [topN]
            rw [ite_eq_left ht]
          have hc3n : c3n = 1 := by
            dsimp [c3n]
            rw [ite_eq_left hc]
          have hmid_eq : mid = 2 ^ m - 1 := by
            dsimp [mid]
            exact (FAddV11.andR_true_iff (man.extractLsb' 3 m)).mp ha
          have hS := hsumN
          rw [htopN, hc3n] at hS
          have hge : 2 ^ (m + 4) ≤ sum.toNat := by omega
          constructor
          · intro _; exact ⟨ht, hc, ha⟩
          · intro _; exact hge
        · have hmid_ne : mid ≠ 2 ^ m - 1 := by
            intro h
            apply ha
            dsimp [mid] at h
            exact (FAddV11.andR_true_iff (man.extractLsb' 3 m)).mpr h
          have htopN : topN = 1 := by
            dsimp [topN]
            rw [ite_eq_left ht]
          have hc3n : c3n = 1 := by
            dsimp [c3n]
            rw [ite_eq_left hc]
          have hS := hsumN
          rw [htopN, hc3n] at hS
          have hlt : sum.toNat < 2 ^ (m + 4) := by omega
          constructor
          · intro hP; exfalso; omega
          · intro hQ; exact absurd hQ.2.2 ha
      · have hc3n : c3n = 0 := by
          dsimp [c3n]
          rw [ite_eq_right hc]
        have htopN : topN = 1 := by
          dsimp [topN]
          rw [ite_eq_left ht]
        have hS := hsumN
        rw [htopN, hc3n] at hS
        have hlt : sum.toNat < 2 ^ (m + 4) := by omega
        constructor
        · intro hP; exfalso; omega
        · intro hQ; exact absurd hQ.2.1 hc
    · have htopN : topN = 0 := by
        dsimp [topN]
        rw [ite_eq_right ht]
      have hc3n_le : c3n ≤ 1 := by
        dsimp [c3n]
        cases c3 <;> simp
      have hS := hsumN
      rw [htopN] at hS
      have hlt : sum.toNat < 2 ^ (m + 4) := by omega
      constructor
      · intro hP; exfalso; omega
      · intro hQ; exact absurd hQ.1 ht
  rw [hdec, FAddV11.decide_congr hiff, FAddV11.decide_and_eq]

private theorem FAddV11.andR_true_imp_lsb {m : Nat} (hm : 1 ≤ m) (x : BitVec m)
    (h : FAddV9.andR x = true) : x.getLsbD 0 = true := by
  have hx : x.toNat = 2 ^ m - 1 := (FAddV11.andR_true_iff x).mp h
  have hmod : x.toNat % 2 = 1 := by
    rw [hx]
    exact FAddV11.two_pow_sub_one_mod_two hm
  rw [getLsbD_eq_decide_mod]
  have h20 : (2 : Nat) ^ 0 = 1 := by decide
  have h21 : 0 + 1 = 1 := by decide
  rw [h20, h21, hmod]
  decide

private theorem FAddV11.injection_increment_masked_eq (m : Nat) (hm : 1 ≤ m)
    (rm : RoundingMode) (sign : Bool) (man : BitVec (m + 4)) :
    (decide (8 ≤ (man.extractLsb' 0 3).toNat +
        (FAddV11.injection rm sign).toNat) &&
      FAddV9.andR (man.extractLsb' 3 m)) =
    (FAddV2.roundingLogic rm sign (man.getLsbD 2)
        (man.getLsbD 1 || man.getLsbD 0)
        ((man.extractLsb' 3 m).getLsbD 0) &&
      FAddV9.andR (man.extractLsb' 3 m)) := by
  by_cases hA : FAddV9.andR (man.extractLsb' 3 m) = true
  · have hlsb := FAddV11.andR_true_imp_lsb hm (man.extractLsb' 3 m) hA
    rw [hA, Bool.and_true, Bool.and_true]
    have hcarry := FAddV11.injection_carry_eq m rm sign man
    by_cases hrm : rm = RoundingMode.RNE
    · subst hrm
      rw [ite_eq_left rfl] at hcarry
      rw [hcarry]
      cases h2 : man.getLsbD 2 <;>
        cases hs : (man.getLsbD 1 || man.getLsbD 0) <;>
        simp only [FAddV2.roundingLogic, hlsb] <;>
        decide
    · rw [ite_eq_right hrm] at hcarry
      rw [hcarry]
  · have hAf : FAddV9.andR (man.extractLsb' 3 m) = false :=
      FAddV11.bool_eq_false_of_ne_true hA
    rw [hAf]
    simp

private theorem FAddV11.roundCase_carry_eq_v9 (f : Format) (hf : f.Valid)
    (s : FAddV10.Step1 f) (rm : RoundingMode)
    (man : BitVec (f.mBits + 4)) (hTop : man.getLsbD (f.mBits + 3) = true) :
    (BitVec.zeroExtend (f.mBits + 5) man +
        BitVec.zeroExtend (f.mBits + 5)
          (FAddV11.injection rm s.signX)).getLsbD (f.mBits + 4) =
      (FAddV2.roundingLogic rm s.signX (man.getLsbD 2)
          (man.getLsbD 1 || man.getLsbD 0)
          ((man.extractLsb' 3 f.mBits).getLsbD 0) &&
        FAddV9.andR (man.extractLsb' 3 f.mBits)) := by
  rw [FAddV11.carry_eq_top_and f.mBits man (FAddV11.injection rm s.signX)]
  rw [hTop]
  simp only [Bool.true_and]
  rw [FAddV11.injection_increment_masked_eq f.mBits hf.2 rm s.signX man]

private theorem FAddV11.decide_add_one_ne {w : Nat} (hw : 1 ≤ w) (x : BitVec w)
    (c : Bool) :
    decide ((x + BitVec.ofNat w (if c then 1 else 0)) ≠ x) = c := by
  cases c
  · simp
  · have hne : x + BitVec.ofNat w 1 ≠ x := by
      intro h
      have hto := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hto
      have hxlt := x.isLt
      have hpowpos : 0 < 2 ^ w := Nat.two_pow_pos w
      have hpow2 : 2 ≤ 2 ^ w := by
        have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) hw
        simpa using h
      have h1mod : (1 : Nat) % 2 ^ w = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod] at hto
      by_cases hlt : x.toNat + 1 < 2 ^ w
      · rw [Nat.mod_eq_of_lt hlt] at hto
        omega
      · have heq : x.toNat + 1 = 2 ^ w := by omega
        rw [heq, Nat.mod_self] at hto
        omega
    simp [hne]

private theorem FAddV11.roundCaseInjection_eq_v10
    (f : Format) (hf : f.Valid) (s : FAddV10.Step1 f) (rm : RoundingMode)
    (man : BitVec (f.mBits + 4)) (baseExp : BitVec (f.eBits + 2))
    (hTop : man.getLsbD (f.mBits + 3) = true) :
    FAddV11.roundCaseInjection f s rm man baseExp =
      FAddV10.roundCase f s rm man baseExp := by
  have hMan : (FAddV11.roundCaseInjection f s rm man baseExp).1 =
      (FAddV10.roundCase f s rm man baseExp).1 := by
    unfold FAddV10.roundCase
    dsimp only
    exact FAddV11.roundCase_man_eq_v9 f hf s rm man baseExp
  have hExp : (FAddV11.roundCaseInjection f s rm man baseExp).2.1 =
      (FAddV10.roundCase f s rm man baseExp).2.1 := by
    unfold FAddV11.roundCaseInjection FAddV10.roundCase FAddV9.roundCase
    dsimp only
    rw [show (FAddV10.toV9Step1 f s).signX = s.signX from rfl]
    rw [FAddV11.roundCase_carry_eq_v9 f hf s rm man hTop]
  have hRound : (FAddV11.roundCaseInjection f s rm man baseExp).2.2.1 =
      (FAddV10.roundCase f s rm man baseExp).2.2.1 := by
    unfold FAddV11.roundCaseInjection FAddV10.roundCase FAddV9.roundCase
    dsimp only
  have hSticky : (FAddV11.roundCaseInjection f s rm man baseExp).2.2.2.1 =
      (FAddV10.roundCase f s rm man baseExp).2.2.2.1 := by
    unfold FAddV11.roundCaseInjection FAddV10.roundCase FAddV9.roundCase
    dsimp only
  have hOv : (FAddV11.roundCaseInjection f s rm man baseExp).2.2.2.2 =
      (FAddV10.roundCase f s rm man baseExp).2.2.2.2 := by
    unfold FAddV11.roundCaseInjection FAddV10.roundCase FAddV9.roundCase
    dsimp only
    rw [show (FAddV10.toV9Step1 f s).signX = s.signX from rfl]
    rw [FAddV11.roundCase_carry_eq_v9 f hf s rm man hTop]
    have hdec := FAddV11.decide_add_one_ne (w := f.eBits + 2) (by omega) baseExp
      (FAddV2.roundingLogic rm s.signX (man.getLsbD 2)
        (man.getLsbD 1 || man.getLsbD 0)
        ((man.extractLsb' 3 f.mBits).getLsbD 0) &&
        FAddV9.andR (man.extractLsb' 3 f.mBits))
    rw [hdec]
  refine Prod.ext hMan ?_
  refine Prod.ext hExp ?_
  refine Prod.ext hRound ?_
  refine Prod.ext hSticky ?_
  exact hOv

/-! ### Far-path candidate selection and lower bounds -/

private theorem FAddV11.case1Man_top (f : Format) (s : FAddV10.Step1 f) :
    (FAddV10.case1Man f s).getLsbD (f.mBits + 3) = FAddV10.case1 f s := by
  unfold FAddV10.case1Man FAddV10.case1 FAddV9.case1
  rw [FAddV9.case1Man_getLsbD f (FAddV10.toV9Step1 f s) (f.mBits + 3)
    (by omega) (by omega)]

private theorem FAddV11.case1Man_top_of_case1 (f : Format) (s : FAddV10.Step1 f)
    (h : FAddV10.case1 f s = true) :
    (FAddV10.case1Man f s).getLsbD (f.mBits + 3) = true := by
  rw [FAddV11.case1Man_top]
  exact h

private theorem FAddV11.case2Man_top (f : Format) (s : FAddV10.Step1 f) :
    (FAddV10.case2Man f s).getLsbD (f.mBits + 3) =
      (FAddV8.farSum f (FAddV10.toV9Step1 f s)).getLsbD f.mBits := by
  unfold FAddV10.case2Man
  rw [FAddV9.case2Man_getLsbD f (FAddV10.toV9Step1 f s) (f.mBits + 3)
    (by omega) (by omega)]
  rw [FAddV9.adderResult_high_bit f (FAddV10.toV9Step1 f s) (f.mBits + 3)
    (by omega)]
  have h : f.mBits + 3 - 3 = f.mBits := by omega
  rw [h]

private theorem FAddV11.case2Man_top_of_case2 (f : Format) (s : FAddV10.Step1 f)
    (h : FAddV10.case2 f s = true) :
    (FAddV10.case2Man f s).getLsbD (f.mBits + 3) = true := by
  rw [FAddV11.case2Man_top]
  have h2 := h
  unfold FAddV10.case2 at h2
  rw [FAddV9.case2_eq_farSum] at h2
  by_cases hb : (FAddV8.farSum f (FAddV10.toV9Step1 f s)).getLsbD f.mBits = true
  · exact hb
  · have hbf : (FAddV8.farSum f (FAddV10.toV9Step1 f s)).getLsbD f.mBits = false :=
      FAddV11.bool_eq_false_of_ne_true hb
    rw [hbf] at h2
    simp at h2

private theorem FAddV11.case3Man_top (f : Format) (hf : f.Valid)
    (s : FAddV10.Step1 f) :
    (FAddV10.case3Man f s).getLsbD (f.mBits + 3) =
      (FAddV8.farSum f (FAddV10.toV9Step1 f s)).getLsbD (f.mBits - 1) := by
  unfold FAddV10.case3Man
  rw [FAddV9.case3Man_getLsbD f (FAddV10.toV9Step1 f s) (f.mBits + 3)
    (by omega) (by omega)]
  have hsub : f.mBits + 3 - 1 = f.mBits + 2 := by omega
  rw [hsub]
  rw [FAddV9.adderResult_high_bit f (FAddV10.toV9Step1 f s) (f.mBits + 2)
    (by have := hf.2; omega)]
  have hsub2 : f.mBits + 2 - 3 = f.mBits - 1 := by have := hf.2; omega
  rw [hsub2]

private theorem swap_toV9_fields (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1) :
    let s := FAddV10.toV9Step1 f (FAddV10.step1 f a b)
    s.expDiff.toNat = 0 ∧
    s.subtract = (FAddV3.sortOperands f a b).subtract := by
  have hA0 : f.expField a = BitVec.ofNat f.eBits 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [hswap.1, BitVec.toNat_ofNat]
    rw [Nat.zero_mod]
  have hB1 : f.expField b = BitVec.ofNat f.eBits 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [hswap.2, BitVec.toNat_ofNat]
    have hgt : 1 < 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by have := hf.1; omega : 1 ≤ f.eBits)
      have : 2 ^ 1 ≤ 2 ^ f.eBits := h
      omega
    rw [Nat.mod_eq_of_lt hgt]
  dsimp only
  simp [FAddV10.toV9Step1, FAddV10.step1, FAddV10.expFieldMapped,
    FAddV7.isSubnormalOrZeroField, FAddV3.sortOperands, hA0, hB1]

private theorem swap_sort_d_zero (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1) :
    (FAddV3.sortOperands f a b).d = 0 := by
  have hfields := swap_toV9_fields f hf a b hswap
  dsimp only at hfields
  have hto0 : (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expDiff = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [hfields.1]
    simp
  have heq := FAddV10.toV9Step1_expDiff_eq f hf a b
  have h9 : (FAddV9.step1 f a b).expDiff = 0 := heq.symm.trans hto0
  have h7 : (FAddV7.step1 f a b).expDiff = 0 := by
    simpa [FAddV9.step1, FAddV8.step1] using h9
  have h7eq := FAddV7.step1_nonzero_eq f a b ha hb
  dsimp only at h7eq
  rcases h7eq with ⟨_, _, _, _, _, _, _, _, hD7, _, _⟩
  have h6 : (FAddV6.step1 f a b).expDiff = 0 := hD7.symm.trans h7
  have hd := FAddV6.step1_expDiff_toNat f a b
  rw [h6] at hd
  simp at hd
  exact hd.symm

private theorem swap_man_fields (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1) :
    let s := FAddV10.toV9Step1 f (FAddV10.step1 f a b)
    s.manXActual = (FAddV3.sortOperands f a b).manY ∧
    s.manYActual = (FAddV3.sortOperands f a b).manX := by
  have hA0 : f.expField a = BitVec.ofNat f.eBits 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [hswap.1, BitVec.toNat_ofNat]
    rw [Nat.zero_mod]
  have hB1 : f.expField b = BitVec.ofNat f.eBits 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [hswap.2, BitVec.toNat_ofNat]
    have hgt : 1 < 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by have := hf.1; omega : 1 ≤ f.eBits)
      have : 2 ^ 1 ≤ 2 ^ f.eBits := h
      omega
    rw [Nat.mod_eq_of_lt hgt]
  have hmA := FAddV7.manActualOf_eq_of_finiteNonzero f a ha
  have hmB := FAddV7.manActualOf_eq_of_finiteNonzero f b hb
  have hmA0 : FAddV7.manActualOf f (BitVec.ofNat f.eBits 0) (f.manField a) =
      FAddV3.manActualOf f (BitVec.ofNat f.eBits 0) (f.manField a) := by
    rw [← hA0]
    exact hmA
  have hmB0 : FAddV7.manActualOf f (BitVec.ofNat f.eBits 1) (f.manField b) =
      FAddV3.manActualOf f (BitVec.ofNat f.eBits 1) (f.manField b) := by
    rw [← hB1]
    exact hmB
  have hgt1 : 1 < 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by have := hf.1; omega : 1 ≤ f.eBits)
    have : 2 ^ 1 ≤ 2 ^ f.eBits := h
    omega
  have hmod1 : 1 % 2 ^ f.eBits = 1 := Nat.mod_eq_of_lt hgt1
  dsimp only
  simp [FAddV10.toV9Step1, FAddV10.step1, FAddV10.expFieldMapped,
    FAddV7.isSubnormalOrZeroField, FAddV3.sortOperands, hA0, hB1, hmod1]
  exact ⟨hmA0, hmB0⟩

private theorem swap_farSum_eq (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)
    (hsub : (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).subtract = false) :
    FAddV8.farSum f (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) =
      FAddV3.farSum f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d := by
  have hfields := swap_toV9_fields f hf a b hswap
  dsimp only at hfields
  have hman := swap_man_fields f hf a b ha hb hswap
  dsimp only at hman
  rcases hman with ⟨hMX, hMY⟩
  have hd0 := swap_sort_d_zero f hf a b ha hb hswap
  have hsubS : (FAddV3.sortOperands f a b).subtract = false := hfields.2.symm.trans hsub
  rw [FAddV8.farSum_eq_of_not_subtract f
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) hsub]
  rw [hMX, hMY, hfields.1, hsubS, hd0]
  unfold FAddV3.farSum FAddV3.manYAfterShift FAddV3.manYSigned
  simp [BitVec.add_comm]

private theorem toV9_farSum_eq_sort_of_not_swap (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnot : ¬ ((f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)) :
    FAddV8.farSum f (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) =
      FAddV3.farSum f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d := by
  have hstate : FAddV10.toV9Step1 f (FAddV10.step1 f a b) =
      FAddV9.step1 f a b :=
    FAddV10.toV9Step1_eq_v9_step1_of_not_swap f hf a b hnot
  have h7 : FAddV9.step1 f a b = FAddV7.step1 f a b := rfl
  have hnonzero := FAddV7.step1_nonzero_eq f a b ha hb
  dsimp only at hnonzero
  rcases hnonzero with ⟨_, _, _, _, _, _, hMX, hMY, hD, _, _⟩
  have hMX' : (FAddV7.step1 f a b).manXActual =
      (FAddV3.sortOperands f a b).manX := by
    rw [hMX, FAddV6.step1_manX]
  have hMY' : (FAddV7.step1 f a b).manYActual =
      (FAddV3.sortOperands f a b).manY := by
    rw [hMY, FAddV6.step1_manY]
  have hD' : (FAddV7.step1 f a b).expDiff.toNat =
      (FAddV3.sortOperands f a b).d := by
    rw [hD, FAddV6.step1_expDiff_toNat]
  have hcommon := FAddV7.step1_common_eq f a b
  dsimp only at hcommon
  rcases hcommon with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub7⟩
  have hSub' : (FAddV7.step1 f a b).subtract =
      (FAddV3.sortOperands f a b).subtract := by
    rw [hSub7, FAddV6.step1_subtract]
  rw [hstate, h7]
  by_cases hs : (FAddV7.step1 f a b).subtract = true
  · rw [FAddV8.farSum_eq_of_subtract f (FAddV7.step1 f a b) hs]
    rw [hMX', hMY', hD']
    have htrue : true = (FAddV3.sortOperands f a b).subtract := hs.symm.trans hSub'
    rw [htrue]
  · have hsf : (FAddV7.step1 f a b).subtract = false := by
      cases h : (FAddV7.step1 f a b).subtract <;> simp_all
    rw [FAddV8.farSum_eq_of_not_subtract f (FAddV7.step1 f a b) hsf]
    rw [hMX', hMY', hD']
    have hfalse : false = (FAddV3.sortOperands f a b).subtract := hsf.symm.trans hSub'
    rw [hfalse]

private theorem toV9_expDiff_toNat_eq_sort_of_not_swap (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnot : ¬ ((f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expDiff.toNat =
      (FAddV3.sortOperands f a b).d := by
  have hstate : FAddV10.toV9Step1 f (FAddV10.step1 f a b) =
      FAddV9.step1 f a b :=
    FAddV10.toV9Step1_eq_v9_step1_of_not_swap f hf a b hnot
  have hnonzero := FAddV7.step1_nonzero_eq f a b ha hb
  dsimp only at hnonzero
  rcases hnonzero with ⟨_, _, _, _, _, _, _, _, hD, _, _⟩
  rw [hstate]
  change (FAddV7.step1 f a b).expDiff.toNat = _
  rw [hD, FAddV6.step1_expDiff_toNat]

private theorem not_bothSubnormal_of_farBothSubnormal_eq_false (f : Format)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hboth : FAddV8.farBothSubnormal f
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) = false) :
    ¬ (FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true ∧
      FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true) := by
  intro h
  have hA := FAddV7.isSubnormalOrZeroField_eq_of_finiteNonzero f a ha
  have hB := FAddV7.isSubnormalOrZeroField_eq_of_finiteNonzero f b hb
  unfold FAddV8.farBothSubnormal FAddV10.toV9Step1 FAddV10.step1 at hboth
  simp [h.1, h.2, hA, hB] at hboth

private theorem toV9_farSum_ge_two_pow_sub_one_of_expDiff_ge2 (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expDiff.toNat) :
    2 ^ (f.mBits - 1) ≤
      (FAddV8.farSum f (FAddV10.toV9Step1 f (FAddV10.step1 f a b))).toNat := by
  by_cases hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1
  · have hfields := swap_toV9_fields f hf a b hswap
    dsimp only at hfields
    omega
  · have hnot : ¬ ((f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1) := hswap
    have hfarEq := toV9_farSum_eq_sort_of_not_swap f hf a b ha hb hnot
    have hdEq := toV9_expDiff_toNat_eq_sort_of_not_swap f hf a b ha hb hnot
    have hfarSort : 2 ≤ (FAddV3.sortOperands f a b).d := by
      rw [← hdEq]
      exact hfar
    have hX := FAddV3.sortOperands_far_X_normal f hf a b ha hb hfarSort
    have hbnd := (FAddV3.far_sum_bounds f hf
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract hfarSort hX).1
    have hsum : (FAddV3.farSum f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d).toNat =
        (BitVec.zeroExtend (f.mBits + 2) (FAddV3.sortOperands f a b).manX +
          BitVec.sshiftRight
            (if (FAddV3.sortOperands f a b).subtract then
              -BitVec.zeroExtend (f.mBits + 2) (FAddV3.sortOperands f a b).manY
             else
              BitVec.zeroExtend (f.mBits + 2) (FAddV3.sortOperands f a b).manY)
            (FAddV3.sortOperands f a b).d).toNat := by
      unfold FAddV3.farSum FAddV3.manYAfterShift FAddV3.manYSigned
      simp
    rw [hfarEq]
    rw [hsum]
    exact hbnd

private theorem toV9_farSum_ge_two_pow_of_add_small (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expDiff.toNat ≤ 1)
    (hsub : (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).subtract = false)
    (hboth : FAddV8.farBothSubnormal f
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) = false) :
    2 ^ f.mBits ≤
      (FAddV8.farSum f (FAddV10.toV9Step1 f (FAddV10.step1 f a b))).toNat := by
  have hnotboth := not_bothSubnormal_of_farBothSubnormal_eq_false f a b ha hb hboth
  by_cases hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1
  · have hfarEq := swap_farSum_eq f hf a b ha hb hswap hsub
    have hd0 := swap_sort_d_zero f hf a b ha hb hswap
    have hfields := swap_toV9_fields f hf a b hswap
    dsimp only at hfields
    have hsubS : (FAddV3.sortOperands f a b).subtract = false := hfields.2.symm.trans hsub
    have hleSort : (FAddV3.sortOperands f a b).d ≤ 1 := by rw [hd0]; omega
    have hv6 := FAddV6.farSum_ge_two_pow_of_add_small_notBoth f a b hb hleSort hnotboth
    rw [← hsubS] at hv6
    rw [hfarEq]
    exact hv6
  · have hnot : ¬ ((f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1) := hswap
    have hfarEq := toV9_farSum_eq_sort_of_not_swap f hf a b ha hb hnot
    have hdEq := toV9_expDiff_toNat_eq_sort_of_not_swap f hf a b ha hb hnot
    have hleSort : (FAddV3.sortOperands f a b).d ≤ 1 := by
      rw [← hdEq]
      exact hle
    have hcommon := FAddV7.step1_common_eq f a b
    dsimp only at hcommon
    rcases hcommon with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub7⟩
    have hsub7 : (FAddV7.step1 f a b).subtract = (FAddV6.step1 f a b).subtract := hSub7
    have hsubS : (FAddV3.sortOperands f a b).subtract = false := by
      rw [← FAddV6.step1_subtract]
      have hstate : FAddV10.toV9Step1 f (FAddV10.step1 f a b) = FAddV9.step1 f a b :=
        FAddV10.toV9Step1_eq_v9_step1_of_not_swap f hf a b hnot
      have hsub9 : (FAddV9.step1 f a b).subtract = false := by
        rw [← hstate]
        exact hsub
      -- V9.step1 = V7.step1; V7.subtract = V6.subtract
      have hsub7' : (FAddV7.step1 f a b).subtract = false := by
        simpa [FAddV9.step1, FAddV8.step1] using hsub9
      rw [← hsub7]
      exact hsub7'
    have hv6 := FAddV6.farSum_ge_two_pow_of_add_small_notBoth f a b hb hleSort hnotboth
    rw [← hsubS] at hv6
    rw [hfarEq]
    exact hv6

private theorem farSum_bit_m_minus_one_of_top_bits_false (f : Format) (F : BitVec (f.mBits + 2))
    (hm : 1 ≤ f.mBits) (hle : 2 ^ (f.mBits - 1) ≤ F.toNat)
    (h1 : F.getLsbD (f.mBits + 1) = false)
    (h2 : F.getLsbD f.mBits = false) :
    F.getLsbD (f.mBits - 1) = true := by
  have hlt1 : F.toNat < 2 ^ (f.mBits + 1) := by
    by_cases hge : 2 ^ (f.mBits + 1) ≤ F.toNat
    · have hb := (getLsbD_eq_true_iff_two_pow_le F (f.mBits + 1) F.isLt).mpr hge
      rw [h1] at hb
      cases hb
    · omega
  have hlt2 : F.toNat < 2 ^ f.mBits := by
    by_cases hge : 2 ^ f.mBits ≤ F.toNat
    · have hb := (getLsbD_eq_true_iff_two_pow_le F f.mBits hlt1).mpr hge
      rw [h2] at hb
      cases hb
    · omega
  have hlt3 : F.toNat < 2 ^ (f.mBits - 1 + 1) := by
    rw [show f.mBits - 1 + 1 = f.mBits by omega]
    exact hlt2
  exact (getLsbD_eq_true_iff_two_pow_le F (f.mBits - 1) hlt3).mpr hle

private theorem FAddV11.case3Man_top_true (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (huse : (decide (2 ≤ (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expDiff.toNat) ||
      !(FAddV10.toV9Step1 f (FAddV10.step1 f a b)).subtract) = true)
    (hboth : FAddV8.farBothSubnormal f
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) = false)
    (hc1 : FAddV10.case1 f (FAddV10.step1 f a b) = false)
    (hc2 : FAddV10.case2 f (FAddV10.step1 f a b) = false) :
    (FAddV10.case3Man f (FAddV10.step1 f a b)).getLsbD (f.mBits + 3) = true := by
  let s := FAddV10.step1 f a b
  let s9 := FAddV10.toV9Step1 f s
  let F := FAddV8.farSum f s9
  have hrel := FAddV11.case3Man_top f hf s
  rw [hrel]
  have hbit1 : F.getLsbD (f.mBits + 1) = false := by
    have h := hc1
    unfold FAddV10.case1 at h
    rw [FAddV9.case1_eq_farSum] at h
    exact h
  have hbitM : F.getLsbD f.mBits = false := by
    have h := hc2
    unfold FAddV10.case2 at h
    rw [FAddV9.case2_eq_farSum] at h
    by_cases hbm : F.getLsbD f.mBits = true
    · rw [hbm] at h
      rw [hbit1] at h
      simp at h
    · cases hb : F.getLsbD f.mBits <;> simp_all
  have hlow : 2 ^ (f.mBits - 1) ≤ F.toNat := by
    by_cases hd : 2 ≤ s9.expDiff.toNat
    · exact toV9_farSum_ge_two_pow_sub_one_of_expDiff_ge2 f hf a b ha hb hd
    · have hdle : s9.expDiff.toNat ≤ 1 := by omega
      have hsubfalse : s9.subtract = false := by
        cases hs : s9.subtract
        · rfl
        · rw [hs] at huse
          simp at huse
          exact absurd huse hd
      have hsmall := toV9_farSum_ge_two_pow_of_add_small f hf a b ha hb hdle hsubfalse hboth
      have hpow : 2 ^ (f.mBits - 1) ≤ 2 ^ f.mBits := by
        exact Nat.pow_le_pow_right (by omega : 0 < 2) (by have := hf.2; omega : f.mBits - 1 ≤ f.mBits)
      exact Nat.le_trans hpow hsmall
  exact farSum_bit_m_minus_one_of_top_bits_false f F hf.2 hlow hbit1 hbitM

/-! ### Far-path equality with V10 -/

private theorem FAddV11.step2Far_eq_v10_of_useFar
    (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) (rm : RoundingMode)
    (huse : (decide (2 ≤
        (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expDiff.toNat) ||
      !(FAddV10.toV9Step1 f (FAddV10.step1 f a b)).subtract) = true) :
    FAddV11.step2Far f (FAddV10.step1 f a b) rm =
      FAddV10.step2Far f (FAddV10.step1 f a b) rm := by
  let s := FAddV10.step1 f a b
  change FAddV11.step2Far f s rm = FAddV10.step2Far f s rm
  by_cases hboth : FAddV8.farBothSubnormal f (FAddV10.toV9Step1 f s) = true
  · unfold FAddV11.step2Far FAddV10.step2Far
    dsimp only
    simp [hboth]
  · have hbothf : FAddV8.farBothSubnormal f (FAddV10.toV9Step1 f s) = false :=
      FAddV11.bool_eq_false_of_ne_true hboth
    by_cases hc1 : FAddV10.case1 f s = true
    · have htop := FAddV11.case1Man_top_of_case1 f s hc1
      have hEq := FAddV11.roundCaseInjection_eq_v10 f hf s rm
        (FAddV10.case1Man f s)
        (FAddV10.expXWide f s + BitVec.ofNat (f.eBits + 2) 1) htop
      unfold FAddV11.step2Far FAddV10.step2Far
      dsimp only
      simp [hbothf, hc1, hEq]
    · have hc1f : FAddV10.case1 f s = false :=
        FAddV11.bool_eq_false_of_ne_true hc1
      by_cases hc2 : FAddV10.case2 f s = true
      · have htop := FAddV11.case2Man_top_of_case2 f s hc2
        have hEq := FAddV11.roundCaseInjection_eq_v10 f hf s rm
          (FAddV10.case2Man f s) (FAddV10.expXWide f s) htop
        unfold FAddV11.step2Far FAddV10.step2Far
        dsimp only
        simp [hbothf, hc1f, hc2, hEq]
      · have hc2f : FAddV10.case2 f s = false :=
          FAddV11.bool_eq_false_of_ne_true hc2
        have htop := FAddV11.case3Man_top_true f hf a b ha hb huse hbothf hc1f hc2f
        have hEq := FAddV11.roundCaseInjection_eq_v10 f hf s rm
          (FAddV10.case3Man f s)
          (FAddV10.expXWide f s - BitVec.ofNat (f.eBits + 2) 1) htop
        unfold FAddV11.step2Far FAddV10.step2Far
        dsimp only
        simp [hbothf, hc1f, hc2f, hEq]

/-! ### Close-path normalization and rounding -/

private theorem expYBiased_toNat_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FAddV10.step1 f a b).expYBiased.toNat =
      (FAddV9.step1 f a b).expYActual.toInt + f.bias := by
  have hYwide := FAddV10.expYWide_eq_v9_finite f hf a b ha hb
  have hInt := congrArg BitVec.toInt hYwide
  rw [BitVec.toInt_add, zeroExtend_toInt_of_lt (by omega : f.eBits < f.eBits + 2),
    toInt_signExtend_of_le (by have := hf.1; omega : 1 ≤ f.eBits)
      (by omega : f.eBits ≤ f.eBits + 2)
      (FAddV9.step1 f a b).expYActual] at hInt
  have hbiaslt : f.bias < 2 ^ (f.eBits + 1) := by
    unfold Format.bias
    have hle : 2 ^ (f.eBits - 1) ≤ 2 ^ f.eBits := by
      exact Nat.pow_le_pow_right (by omega : 0 < 2) (by have := hf.1; omega : f.eBits - 1 ≤ f.eBits)
    have h2 : 2 ^ f.eBits ≤ 2 ^ (f.eBits + 1) := by
      exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.eBits ≤ f.eBits + 1)
    omega
  have hbias : (BitVec.ofNat (f.eBits + 2) f.bias).toInt = (f.bias : Int) := by
    apply FAddV10.ofNat_toInt_of_lt_half
    have hpow : 2 ^ (f.eBits + 2) = 2 * 2 ^ (f.eBits + 1) := by
      rw [show f.eBits + 2 = (f.eBits + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  rw [hbias] at hInt
  have hbnds := FAddV9.step1_expYActual_bounds f hf a b ha hb
  have hpowpos : (0 : Int) ≤ ((2 ^ (f.eBits + 1) : Nat) : Int) :=
    Int.natCast_nonneg _
  have hsumlo : -((2 ^ (f.eBits + 1) : Nat) : Int) ≤
      (FAddV9.step1 f a b).expYActual.toInt + (f.bias : Int) := by
    have h := hbnds.1
    unfold Format.eMin at h
    have hpos : (0 : Int) ≤ (f.bias : Int) := Int.natCast_nonneg _
    omega
  have h2biaslt : 2 * f.bias < 2 ^ (f.eBits + 1) := by
    unfold Format.bias
    have hpow : 2 ^ (f.eBits + 1) = 2 * 2 ^ f.eBits := by
      rw [show f.eBits + 1 = f.eBits + 1 by rfl, Nat.pow_succ, Nat.mul_comm]
    have hle : 2 ^ (f.eBits - 1) ≤ 2 ^ f.eBits := by
      exact Nat.pow_le_pow_right (by omega : 0 < 2) (by have := hf.1; omega : f.eBits - 1 ≤ f.eBits)
    omega
  have hsumhi : (FAddV9.step1 f a b).expYActual.toInt + (f.bias : Int) <
      ((2 ^ (f.eBits + 1) : Nat) : Int) := by
    have h := hbnds.2
    unfold Format.eMax at h
    have hbiasI : (2 : Int) * (f.bias : Int) < ((2 ^ (f.eBits + 1) : Nat) : Int) := by
      exact_mod_cast h2biaslt
    omega
  have hbmod : ((FAddV9.step1 f a b).expYActual.toInt + (f.bias : Int)).bmod
      (2 ^ (f.eBits + 2)) =
      (FAddV9.step1 f a b).expYActual.toInt + (f.bias : Int) := by
    apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
    · have hpow := FAddV10.two_pow_eBits_plus_two_mul f
      rw [hpow]
      omega
    · have hpow := FAddV10.two_pow_eBits_plus_two_mul f
      rw [hpow]
      omega
  rw [hbmod] at hInt
  exact_mod_cast hInt

private theorem closeExpNormBiased_toInt (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FAddV11.closeExpNormBiased f (FAddV10.step1 f a b)).toInt =
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expYActual.toInt -
        (FAddV7.closeLeadingZeros f
          (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) : Int) +
        (f.bias : Int) := by
  let s := FAddV10.step1 f a b
  let v9s := FAddV10.toV9Step1 f s
  let W := FAddV11.closeExpWidth f
  let lz := FAddV7.closeLeadingZeros f v9s
  change (FAddV11.closeExpNormBiased f s).toInt =
    v9s.expYActual.toInt - (lz : Int) + (f.bias : Int)
  have hWge : f.eBits + 2 ≤ W := Nat.le_max_left _ _
  have hWe : f.eBits < W := by have := hf.1; omega
  have hWlz : lz ≤ f.mBits := FAddV7.closeLeadingZeros_le_mBits f v9s
  have hmBitsLt := FAddV3.mBits_lt_two_log2Ceil f hf
  have hLle : log2Ceil (f.mBits + 2) + 2 ≤ W := Nat.le_max_right _ _
  have hmLt : f.mBits < 2 ^ (W - 1) := by
    have hL : log2Ceil (f.mBits + 2) ≤ W - 2 := by omega
    have h1 : f.mBits < 2 ^ (W - 2) :=
      Nat.lt_of_lt_of_le hmBitsLt
        (Nat.pow_le_pow_right (by omega : 0 < 2) hL)
    have h2 : 2 ^ (W - 2) ≤ 2 ^ (W - 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    exact Nat.lt_of_lt_of_le h1 h2
  have hlzLt : lz < 2 ^ (W - 1) := Nat.lt_of_le_of_lt hWlz hmLt
  have htoInt : (FAddV11.closeExpYWide f s).toInt = (s.expYBiased.toNat : Int) := by
    unfold FAddV11.closeExpYWide
    exact zeroExtend_toInt_of_lt hWe s.expYBiased
  have hof : (BitVec.ofNat W lz).toInt = (lz : Int) := by
    apply FAddV10.ofNat_toInt_of_lt_half
    have hpow : 2 ^ W = 2 * 2 ^ (W - 1) :=
      pow_two_eq_two_mul_pred W (by omega)
    omega
  have hact : (s.expYBiased.toNat : Int) = v9s.expYActual.toInt + (f.bias : Int) := by
    have h := expYBiased_toNat_eq f hf a b ha hb
    change (s.expYBiased.toNat : Int) =
      (FAddV9.step1 f a b).expYActual.toInt + (f.bias : Int) at h
    have hYeq := FAddV10.toV9Step1_expYActual_eq f hf a b
    change v9s.expYActual = (FAddV9.step1 f a b).expYActual at hYeq
    rw [← hYeq] at h
    exact h
  unfold FAddV11.closeExpNormBiased
  rw [BitVec.toInt_sub, htoInt, hof]
  have hrhs : v9s.expYActual.toInt - (lz : Int) + (f.bias : Int) =
      (s.expYBiased.toNat : Int) - (lz : Int) := by
    rw [hact]
    omega
  rw [hrhs]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ W)
  · have haLt : (s.expYBiased.toNat : Int) < ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast s.expYBiased.isLt
    have hWeInt : ((2 ^ f.eBits : Nat) : Int) ≤ ((2 ^ (W - 1) : Nat) : Int) := by
      have hle : f.eBits ≤ W - 1 := by omega
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hle
    have hlzI : (lz : Int) < ((2 ^ (W - 1) : Nat) : Int) := by exact_mod_cast hlzLt
    have hpow2 : ((2 ^ W : Nat) : Int) = 2 * ((2 ^ (W - 1) : Nat) : Int) := by
      exact_mod_cast (pow_two_eq_two_mul_pred W (by omega) :
        (2 : Nat) ^ W = 2 * 2 ^ (W - 1))
    have ha0 : (0 : Int) ≤ (s.expYBiased.toNat : Int) := Int.natCast_nonneg _
    have hpowpos : (0 : Int) ≤ ((2 ^ (W - 1) : Nat) : Int) := Int.natCast_nonneg _
    omega
  · have haLt : (s.expYBiased.toNat : Int) < ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast s.expYBiased.isLt
    have hWeInt : ((2 ^ f.eBits : Nat) : Int) ≤ ((2 ^ (W - 1) : Nat) : Int) := by
      have hle : f.eBits ≤ W - 1 := by omega
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hle
    have hlz0 : (0 : Int) ≤ (lz : Int) := Int.natCast_nonneg _
    have hpow2 : ((2 ^ W : Nat) : Int) = 2 * ((2 ^ (W - 1) : Nat) : Int) := by
      exact_mod_cast (pow_two_eq_two_mul_pred W (by omega) :
        (2 : Nat) ^ W = 2 * 2 ^ (W - 1))
    have hpowpos : (0 : Int) ≤ ((2 ^ (W - 1) : Nat) : Int) := Int.natCast_nonneg _
    omega

private theorem closeOutputSubnormal_eq_v7 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FAddV11.closeOutputSubnormal f (FAddV10.step1 f a b) =
      FAddV7.closeOutputSubnormal f
        (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) := by
  let s := FAddV10.step1 f a b
  let v9s := FAddV10.toV9Step1 f s
  change FAddV11.closeOutputSubnormal f s =
    FAddV7.closeOutputSubnormal f v9s
  have hto := closeExpNormBiased_toInt f hf a b ha hb
  change (FAddV11.closeExpNormBiased f s).toInt =
    v9s.expYActual.toInt -
      (FAddV7.closeLeadingZeros f v9s : Int) + (f.bias : Int) at hto
  have hbnds0 := FAddV9.step1_expYActual_bounds f hf a b ha hb
  have hYeq := FAddV10.toV9Step1_expYActual_eq f hf a b
  change v9s.expYActual = (FAddV9.step1 f a b).expYActual at hYeq
  have hbnds : f.eMin ≤ v9s.expYActual.toInt ∧ v9s.expYActual.toInt ≤ f.eMax := by
    rw [hYeq]
    exact hbnds0
  have hlz : FAddV7.closeLeadingZeros f v9s ≤ f.mBits :=
    FAddV7.closeLeadingZeros_le_mBits f v9s
  have hV3 := FAddV3.close_expNorm_toInt f hf v9s.expYActual
    (FAddV7.closeLeadingZeros f v9s) hbnds.1 hbnds.2 hlz
  dsimp only at hV3
  unfold FAddV11.closeOutputSubnormal FAddV7.closeOutputSubnormal
    FAddV3.closeOutputSubnormal FAddV3.closeExpNorm
  rw [hto, hV3]
  apply decide_eq_decide.mpr
  unfold Format.eMin
  omega

private theorem setWidth_sub {v w : Nat} (h : w ≤ v) (X Y : BitVec v) :
    BitVec.setWidth w (X - Y) = BitVec.setWidth w X - BitVec.setWidth w Y := by
  have hsum : BitVec.setWidth w ((X - Y) + Y) = BitVec.setWidth w X := by
    rw [BitVec.sub_add_cancel]
  rw [BitVec.setWidth_add _ _ h] at hsum
  exact BitVec.eq_sub_iff_add_eq.mpr hsum

private theorem setWidth_sub_ofNat_eq (n w v : Nat) (_hnw : n ≤ w) (hwv : w ≤ v)
    (x : BitVec n) (k : Nat) :
    BitVec.setWidth w (BitVec.zeroExtend v x - BitVec.ofNat v k) =
      BitVec.zeroExtend w x - BitVec.ofNat w k := by
  rw [setWidth_sub hwv]
  congr 1
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_mod_of_dvd x.toNat (Nat.pow_dvd_pow 2 hwv)
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 2 hwv)]

private theorem closeResExp_eq_v10_of_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FAddV11.closeResExp f (FAddV10.step1 f a b) =
      FAddV10.closeResExp f (FAddV10.step1 f a b) rm := by
  let s := FAddV10.step1 f a b
  let v9s := FAddV10.toV9Step1 f s
  change FAddV11.closeResExp f s = FAddV10.closeResExp f s rm
  have hSub := closeOutputSubnormal_eq_v7 f hf a b ha hb
  change FAddV11.closeOutputSubnormal f s =
    FAddV7.closeOutputSubnormal f v9s at hSub
  have hNorm : BitVec.setWidth (f.eBits + 2) (FAddV11.closeExpNormBiased f s) =
      BitVec.zeroExtend (f.eBits + 2) s.expYBiased -
        BitVec.ofNat (f.eBits + 2) (FAddV7.closeLeadingZeros f v9s) := by
    unfold FAddV11.closeExpNormBiased FAddV11.closeExpYWide
    exact setWidth_sub_ofNat_eq f.eBits (f.eBits + 2) (FAddV11.closeExpWidth f)
      (by omega) (Nat.le_max_left _ _) s.expYBiased
      (FAddV7.closeLeadingZeros f v9s)
  unfold FAddV11.closeResExp FAddV10.closeResExp
  dsimp only
  rw [hSub, hNorm]

private theorem extract_add_one_low {m : Nat} (hm : 1 ≤ m) (x : BitVec (m + 2)) :
    (BitVec.zeroExtend (m + 3) x + BitVec.ofNat (m + 3) 1).extractLsb' 1 m =
      x.extractLsb' 1 m + BitVec.ofNat m (if x.getLsbD 0 then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have hxext : (BitVec.zeroExtend (m + 3) x).toNat = x.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hx := x.isLt
    have hle : 2 ^ (m + 2) ≤ 2 ^ (m + 3) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    omega
  rw [hxext]
  have h1mod : 1 % 2 ^ (m + 3) = 1 := by
    apply Nat.mod_eq_of_lt
    have hge : 2 ≤ 2 ^ (m + 3) := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
        (show 1 ≤ m + 3 by omega)
      simpa using h
    omega
  have h1p : 2 ^ 1 = 2 := by decide
  rw [h1mod, h1p]
  have hvalmod : (if x.getLsbD 0 then 1 else 0) % 2 ^ m =
      (if x.getLsbD 0 then 1 else 0) := by
    cases hb : x.getLsbD 0
    · simp
    · simp
      omega
  rw [hvalmod]
  have hsumlt : x.toNat + 1 < 2 ^ (m + 3) := by
    have hle : x.toNat + 1 ≤ 2 ^ (m + 2) := by
      have h := x.isLt
      omega
    have hpowlt : 2 ^ (m + 2) < 2 ^ (m + 3) :=
      Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    exact Nat.lt_of_le_of_lt hle hpowlt
  rw [Nat.mod_eq_of_lt hsumlt]
  have hpar := Nat.mod_two_eq_zero_or_one x.toNat
  rcases hpar with hr0 | hr1
  · have hbit : x.getLsbD 0 = false := by
      rw [getLsbD_eq_decide_mod]
      have h20 : (2 : Nat) ^ 0 = 1 := by decide
      have h21 : 0 + 1 = 1 := by decide
      rw [h20, h21, hr0]
      decide
    rw [hbit]
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    have hdiv := Nat.div_add_mod x.toNat 2
    have hX : x.toNat = 2 * (x.toNat / 2) := by omega
    have hEq : (x.toNat + 1) / 2 = x.toNat / 2 := by
      rw [hX]
      rw [Nat.mul_add_div (by omega : 0 < 2)]
      have hone : 1 / 2 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hone]
      simp
    rw [hEq]
    rw [Nat.mod_mod]
  · have hbit : x.getLsbD 0 = true := by
      rw [getLsbD_eq_decide_mod]
      have h20 : (2 : Nat) ^ 0 = 1 := by decide
      have h21 : 0 + 1 = 1 := by decide
      rw [h20, h21, hr1]
      decide
    rw [hbit]
    simp only [ite_true]
    have hdiv := Nat.div_add_mod x.toNat 2
    have hX : x.toNat = 2 * (x.toNat / 2) + 1 := by omega
    have hEq : (x.toNat + 1) / 2 = x.toNat / 2 + 1 := by
      have hX1 : x.toNat + 1 = 2 * (x.toNat / 2 + 1) := by omega
      rw [hX1, Nat.mul_div_right _ (by omega : 0 < 2)]
    rw [hEq]
    rw [Nat.add_mod]
    have h1 : 1 % 2 ^ m = 1 := by
      apply Nat.mod_eq_of_lt
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) hm
      have : 2 ^ 1 ≤ 2 ^ m := h
      omega
    rw [h1]

private theorem extract_zeroExtend_one {m : Nat} (x : BitVec (m + 2)) :
    (BitVec.zeroExtend (m + 3) x).extractLsb' 1 m = x.extractLsb' 1 m := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hxext : (BitVec.zeroExtend (m + 3) x).toNat = x.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hx := x.isLt
    have hle : 2 ^ (m + 2) ≤ 2 ^ (m + 3) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    omega
  rw [hxext]

private theorem getLsbD_zero_add_one {m : Nat} (x : BitVec (m + 3)) :
    (x + BitVec.ofNat (m + 3) 1).getLsbD 0 = !x.getLsbD 0 := by
  rw [BitVec.getLsbD_add (i := 0) (by omega) x (BitVec.ofNat (m + 3) 1)]
  simp

private theorem getElem_zero_add_one {m : Nat} (x : BitVec (m + 3)) :
    (x + BitVec.ofNat (m + 3) 1)[0] = !x[0] := by
  have h := getLsbD_zero_add_one x
  rw [BitVec.getLsbD_eq_getElem (by omega : 0 < m + 3),
    BitVec.getLsbD_eq_getElem (by omega : 0 < m + 3)] at h
  exact h

private theorem close_topMan_eq (m : Nat) (hm : 1 ≤ m) (x : BitVec (m + 2))
    (rm : RoundingMode) (sign : Bool) :
    (let inj :=
      match rm with
      | .RNE => true
      | .RNA => true
      | .RUP => !sign
      | .RDN => sign
      | .RTZ => false
     let injected :=
       BitVec.zeroExtend (m + 3) x +
         BitVec.zeroExtend (m + 3) (BitVec.ofBool inj)
     let man := injected.extractLsb' 1 m
     if rm = RoundingMode.RNE ∧ injected.getLsbD 0 = false then
       FAddV11.clearLsb man
     else man) =
    (let man7 := x.extractLsb' 1 m
     if FAddV2.roundingLogic rm sign (x.getLsbD 0) false (man7.getLsbD 0) then
       man7 + BitVec.ofNat m 1
     else man7) := by
  dsimp only
  have hm0 : 0 < m := by omega
  cases rm <;> cases sign <;> cases hb : x[0] <;>
    simp [hb, FAddV2.roundingLogic, extract_zeroExtend_one, extract_add_one_low hm,
      getElem_zero_add_one, FAddV11.clearLsb_add_one_eq hm, hm0]
  all_goals
    by_cases h1 : x[1] = true <;> simp [h1]

private theorem closeLeftShift_eq_expYBiased_sub_one (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FAddV10.step1 f a b).expYBiased.toNat - 1 =
      FAddV3.closeLeftShift f
        (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expYActual := by
  let s := FAddV10.step1 f a b
  let v9s := FAddV10.toV9Step1 f s
  change s.expYBiased.toNat - 1 = FAddV3.closeLeftShift f v9s.expYActual
  have hbias := expYBiased_toNat_eq f hf a b ha hb
  change s.expYBiased.toNat = (FAddV9.step1 f a b).expYActual.toInt + f.bias at hbias
  have hYeq := FAddV10.toV9Step1_expYActual_eq f hf a b
  change v9s.expYActual = (FAddV9.step1 f a b).expYActual at hYeq
  have hbnds0 := FAddV9.step1_expYActual_bounds f hf a b ha hb
  have hbnds : f.eMin ≤ v9s.expYActual.toInt ∧ v9s.expYActual.toInt ≤ f.eMax := by
    rw [hYeq]
    exact hbnds0
  have hleft := FAddV3.close_leftShift_toNat f hf v9s.expYActual hbnds.1 hbnds.2
  unfold FAddV3.closeLeftShift
  rw [hleft]
  -- Need show s.expYBiased.toNat - 1 = (act - eMin).toNat
  have hact : (s.expYBiased.toNat : Int) = v9s.expYActual.toInt + (f.bias : Int) := by
    rw [hbias, ← hYeq]
  have hbiasge : 1 ≤ f.bias := by
    unfold Format.bias
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
      (show 1 ≤ f.eBits - 1 by have := hf.1; omega)
    have : 2 ^ 1 ≤ 2 ^ (f.eBits - 1) := h
    omega
  have hnonneg : 0 ≤ v9s.expYActual.toInt - f.eMin := by
    have h := hbnds.1
    unfold Format.eMin at h ⊢
    omega
  have hcast : ((v9s.expYActual.toInt - f.eMin).toNat : Int) =
      v9s.expYActual.toInt - f.eMin := Int.toNat_of_nonneg hnonneg
  have hsubNat : ((s.expYBiased.toNat - 1 : Nat) : Int) =
      (s.expYBiased.toNat : Int) - 1 := by
    have : 1 ≤ s.expYBiased.toNat := by
      have := hact
      have hmin : v9s.expYActual.toInt ≥ f.eMin := hbnds.1
      unfold Format.eMin at hmin
      omega
    simpa using Int.natCast_sub this
  have hInt : ((s.expYBiased.toNat - 1 : Nat) : Int) =
      ((v9s.expYActual.toInt - f.eMin).toNat : Int) := by
    rw [hsubNat, hact, hcast]
    unfold Format.eMin
    omega
  exact_mod_cast hInt

private theorem shift_extract_eq_ofNat {m : Nat} (A : BitVec (m + 2)) (shift : Nat) :
    (A <<< shift).extractLsb' 0 m =
      BitVec.ofNat m ((A.toNat <<< shift) % 2 ^ m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : m ≤ m + 2)),
    Nat.mod_mod]

private theorem closeResMan_eq_v7 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FAddV11.closeResMan f (FAddV10.step1 f a b) rm =
      FAddV7.closeResMan f
        (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm := by
  by_cases hZero : FAddV7.closeSumIsZero f
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) = true
  · unfold FAddV11.closeResMan FAddV7.closeResMan
    dsimp only
    simp [hZero]
  · have hZeroF : FAddV7.closeSumIsZero f
        (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) = false := by
      cases h : FAddV7.closeSumIsZero f
        (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) <;> simp_all
    by_cases hTop : FAddV7.closeTopOne f
        (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) = true
    · unfold FAddV11.closeResMan FAddV7.closeResMan
      dsimp only
      simp only [hZeroF, hTop, Bool.false_eq_true, ite_false, ite_true]
      have hInj : FAddV11.closeInjection f (FAddV10.step1 f a b) rm =
          match rm with
          | .RNE => true
          | .RNA => true
          | .RUP => !(FAddV7.closeResSign f
              (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm)
          | .RDN => FAddV7.closeResSign f
              (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm
          | .RTZ => false := by
        unfold FAddV11.closeInjection
        rfl
      rw [hInj]
      have htopEq := close_topMan_eq f.mBits hf.2
        (FAddV7.closeSumAbsolute f
          (FAddV10.toV9Step1 f (FAddV10.step1 f a b))) rm
        (FAddV7.closeResSign f
          (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm)
      exact htopEq
    · have hTopF : FAddV7.closeTopOne f
          (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) = false := by
        cases h : FAddV7.closeTopOne f
          (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) <;> simp_all
      have hSub := closeOutputSubnormal_eq_v7 f hf a b ha hb
      by_cases hOut : FAddV7.closeOutputSubnormal f
          (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) = true
      · unfold FAddV11.closeResMan FAddV7.closeResMan
        dsimp only
        rw [hSub]
        simp only [hZeroF, hTopF, hOut, Bool.false_eq_true, ite_false, ite_true]
        unfold FAddV3.closeSubnormalMan
        rw [← closeLeftShift_eq_expYBiased_sub_one f hf a b ha hb]
        exact shift_extract_eq_ofNat (m := f.mBits)
          (FAddV7.closeSumAbsolute f
            (FAddV10.toV9Step1 f (FAddV10.step1 f a b)))
          ((FAddV10.step1 f a b).expYBiased.toNat - 1)
      · have hOutF : FAddV7.closeOutputSubnormal f
            (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) = false := by
          cases h : FAddV7.closeOutputSubnormal f
            (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) <;> simp_all
        unfold FAddV11.closeResMan FAddV7.closeResMan
        dsimp only
        rw [hSub]
        simp only [hZeroF, hTopF, hOutF, Bool.false_eq_true, ite_false]
        unfold FAddV3.closeNormalMan
        exact shift_extract_eq_ofNat (m := f.mBits)
          (FAddV7.closeSumAbsolute f
            (FAddV10.toV9Step1 f (FAddV10.step1 f a b)))
          (FAddV7.closeLeadingZeros f
            (FAddV10.toV9Step1 f (FAddV10.step1 f a b)))

/-! ### Final assembly -/

private theorem FAddV11.step2Close_eq_v10_of_finite
    (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) (rm : RoundingMode) :
    FAddV11.step2Close f (FAddV10.step1 f a b) rm =
      FAddV10.step2Close f (FAddV10.step1 f a b) rm := by
  unfold FAddV11.step2Close FAddV10.step2Close FAddV10.closeV9
  dsimp only
  unfold FAddV9.step2Close FAddV8.step2Close FAddV7.step2Close
  dsimp only
  rw [closeResMan_eq_v7 f hf a b ha hb rm,
    closeResExp_eq_v10_of_finite f hf a b ha hb rm]

private theorem FAddV11.step3_eq_v10_of_finite
    (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) (rm : RoundingMode) :
    FAddV11.step3 f (FAddV10.step1 f a b)
        (FAddV11.step2Far f (FAddV10.step1 f a b) rm)
        (FAddV11.step2Close f (FAddV10.step1 f a b) rm) =
      FAddV10.step3 f (FAddV10.step1 f a b)
        (FAddV10.step2Far f (FAddV10.step1 f a b) rm)
        (FAddV10.step2Close f (FAddV10.step1 f a b) rm) := by
  unfold FAddV11.step3
  by_cases huse : (decide (2 ≤ (FAddV10.step1 f a b).expDiff.toNat) ||
      !(FAddV10.step1 f a b).subtract) = true
  · unfold FAddV10.step3
    dsimp only
    simp only [huse, ite_true]
    rw [FAddV11.step2Far_eq_v10_of_useFar f hf a b ha hb rm huse]
  · have huseF : (decide (2 ≤ (FAddV10.step1 f a b).expDiff.toNat) ||
        !(FAddV10.step1 f a b).subtract) = false := by
      cases h : (decide (2 ≤ (FAddV10.step1 f a b).expDiff.toNat) ||
        !(FAddV10.step1 f a b).subtract) <;> simp_all
    unfold FAddV10.step3
    dsimp only
    simp only [huseF, Bool.false_eq_true, ite_false]
    rw [FAddV11.step2Close_eq_v10_of_finite f hf a b ha hb rm]

private theorem FAddV11.eq_v10_of_finite
    (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (tm : TininessMode) :
    FAddV11 f a b rm tm = FAddV10 f a b rm tm := by
  unfold FAddV11 FAddV10
  dsimp only
  unfold FAddV11.step4 FAddV11.step1
  rw [FAddV11.step3_eq_v10_of_finite f hf a b ha hb rm]

private theorem FAddV11.eq_v10_of_special
    (f : Format) (a b : BitVec f.width)
    (hNotFin : ¬ (f.isFiniteNonzero a ∧ f.isFiniteNonzero b))
    (rm : RoundingMode) (tm : TininessMode) :
    FAddV11 f a b rm tm = FAddV10 f a b rm tm := by
  unfold FAddV11 FAddV10
  dsimp only
  unfold FAddV11.step4 FAddV11.step1
  let s := FAddV10.step1 f a b
  let stL := FAddV11.step3 f s
    (FAddV11.step2Far f s rm) (FAddV11.step2Close f s rm)
  let stR := FAddV10.step3 f s
    (FAddV10.step2Far f s rm) (FAddV10.step2Close f s rm)
  let st9 := FAddV9.step3 f (FAddV9.step1 f a b)
    (FAddV9.step2Far f (FAddV9.step1 f a b) rm)
    (FAddV9.step2Close f (FAddV9.step1 f a b) rm)
  have hL := FAddV10.step4_eq_v9_of_special f a b rm stL st9 hNotFin
  have hR := FAddV10.step4_eq_v9_of_special f a b rm stR st9 hNotFin
  exact hL.trans hR.symm

/-- FAddV11 computes the same result and flags as FAddV10. -/
theorem FAddV11_eq_FAddV10 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FAddV11 f a b rm tm = FAddV10 f a b rm tm := by
  by_cases hFin : f.isFiniteNonzero a ∧ f.isFiniteNonzero b
  · exact FAddV11.eq_v10_of_finite f hf a b hFin.1 hFin.2 rm tm
  · exact FAddV11.eq_v10_of_special f a b hFin rm tm

/-- FAddV11 satisfies the V11 specification inherited from V10. -/
theorem FAddV11_correct : FAddV11_correct_statement := by
  unfold FAddV11_correct_statement
  intro f hf a b rm tm
  rw [FAddV11_eq_FAddV10 f hf a b rm tm]
  change FAddV10 f a b rm tm = FAddV10.spec f a b rm
  exact FAddV10_correct f hf a b rm tm

end Fpu
