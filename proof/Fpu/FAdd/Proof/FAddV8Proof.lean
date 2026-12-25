import Fpu.FAdd.Spec.FAddV8Spec
import Fpu.FAdd.Proof.FAddV7Proof

/-!
# FAddV8 correctness proof

FAddV8 reuses V7's step 1 and close path.  Its new far path computes the
aligned Y fixed-point value with guard/round/sticky, optionally negates it,
and then normalizes and rounds exactly as the V3/V4 far path.  The proof first
establishes the fixed-point equivalence (`farManYDrop`, guard, round, sticky)
against the V3 far reference, then reduces V8 to V7/V6.
-/

namespace Fpu

set_option linter.unusedSimpArgs false

private theorem zeroExtend_toNat_eq_v8 {w v : Nat} (h : w ≤ v) (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h)

theorem FAddV8.farManXPad_toNat (f : Format) (s : FAddV8.Step1 f) :
    (FAddV8.farManXPad f s).toNat = s.manXActual.toNat := by
  unfold FAddV8.farManXPad
  exact zeroExtend_toNat_eq_v8 (by omega) s.manXActual

theorem FAddV8.farManYPad_toNat (f : Format) (s : FAddV8.Step1 f) :
    (FAddV8.farManYPad f s).toNat = s.manYActual.toNat * 4 := by
  unfold FAddV8.farManYPad
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hY := s.manYActual.isLt
  have hpow : 2 ^ (f.mBits + 4) = 2 ^ (f.mBits + 1) * 8 := by
    rw [show f.mBits + 4 = (f.mBits + 1) + 3 by omega, Nat.pow_add]
  rw [hpow]
  have h1 : s.manYActual.toNat * 4 < 2 ^ (f.mBits + 1) * 4 :=
    Nat.mul_lt_mul_of_pos_right hY (by omega)
  have h2 : 2 ^ (f.mBits + 1) * 4 < 2 ^ (f.mBits + 1) * 8 := by
    apply Nat.mul_lt_mul_of_pos_left (by omega : 4 < 8)
    exact Nat.two_pow_pos _
  exact Nat.lt_trans h1 h2

theorem FAddV8.farManYAfterShift_toNat (f : Format) (s : FAddV8.Step1 f) :
    (FAddV8.farManYAfterShift f s).toNat =
      (s.manYActual.toNat * 4) / 2 ^ s.expDiff.toNat := by
  unfold FAddV8.farManYAfterShift
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, FAddV8.farManYPad_toNat,
    Nat.shiftRight_eq_div_pow]

theorem FAddV8.farManYUpShifted_toNat (f : Format) (s : FAddV8.Step1 f) :
    (FAddV8.farManYUpShifted f s).toNat =
      (s.manYActual.toNat <<< FAddV8.stickyShift f s) % 2 ^ (f.mBits + 1) := by
  unfold FAddV8.farManYUpShifted
  rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft]

theorem FAddV8.farStickyBitOrig_eq_of_manY (f : Format) (s : FAddV8.Step1 f) :
    FAddV8.farStickyBitOrig f s =
      decide ((s.manYActual.toNat <<< FAddV8.stickyShift f s) %
        2 ^ (f.mBits + 1) ≠ 0) := by
  unfold FAddV8.farStickyBitOrig FAddV8.orR
  rw [FAddV8.farManYUpShifted_toNat]

/-- Positive-Y arithmetic shift by `d` has value `Y / 2^d`. -/
theorem FAddV3.manYAfterShift_pos_toNat_v8 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    (FAddV3.manYAfterShift f Y false d).toNat = Y.toNat / 2 ^ d := by
  let w := f.mBits + 2
  let Z := BitVec.zeroExtend w Y
  have hZtoNat : Z.toNat = Y.toNat := by
    dsimp [Z, w]
    exact zeroExtend_toNat_eq_v8 (by omega) Y
  have hZmsb : Z.msb = false := by
    rw [BitVec.msb_eq_decide]
    have hwsub : (f.mBits + 2) - 1 = f.mBits + 1 := by omega
    rw [hwsub]
    have hnot : ¬ 2 ^ (f.mBits + 1) ≤ Z.toNat := by
      rw [hZtoNat]
      omega
    simp [hnot]
  change (BitVec.sshiftRight Z d).toNat = Y.toNat / 2 ^ d
  rw [BitVec.toNat_sshiftRight, hZmsb, hZtoNat]
  simp [Nat.shiftRight_eq_div_pow]

/-- Negative-Y arithmetic shift as an integer division. -/
theorem FAddV3.manYAfterShift_neg_toInt_v8 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    (FAddV3.manYAfterShift f Y true d).toNat =
      (((-(Y.toNat : Int)) / ((2 ^ d : Nat) : Int)) %
        ((2 ^ (f.mBits + 2) : Nat) : Int)).toNat := by
  have hss : (FAddV3.manYAfterShift f Y true d).toInt =
      (-(Y.toNat : Int)) / ((2 ^ d : Nat) : Int) := by
    unfold FAddV3.manYAfterShift
    rw [FAddV3.sshiftRight_toInt]
    unfold FAddV3.manYSigned
    rw [FAddV3.manYSigned_toInt]
    simp
  have h := bitvec_toNat_eq_mod_toInt (FAddV3.manYAfterShift f Y true d)
  rw [h]
  congr 1
  rw [hss]

theorem mul_two_pow_mod_ne_zero_iff (a k b : Nat) (hk : k ≤ b) :
    (a * 2 ^ k) % 2 ^ b ≠ 0 ↔ a % 2 ^ (b - k) ≠ 0 := by
  let M := 2 ^ (b - k)
  let q := a / M
  let r := a % M
  have hMpos : 0 < M := Nat.two_pow_pos _
  have hrlt : r < M := Nat.mod_lt _ hMpos
  have hdecomp : a = q * M + r := by
    have h := Nat.div_add_mod a M
    dsimp [q, r]
    rw [Nat.mul_comm M (a / M)] at h
    exact h.symm
  have hpow : M * 2 ^ k = 2 ^ b := by
    dsimp [M]
    rw [Nat.pow_sub_mul_pow 2 hk]
  have hmod : (a * 2 ^ k) % 2 ^ b = r * 2 ^ k := by
    rw [hdecomp, Nat.add_mul]
    have hmulpow : (q * M) * 2 ^ k = q * 2 ^ b := by
      rw [Nat.mul_assoc, hpow]
    rw [hmulpow, Nat.mul_comm q (2 ^ b)]
    rw [Nat.add_comm (2 ^ b * q) (r * 2 ^ k), Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have : r * 2 ^ k < M * 2 ^ k := Nat.mul_lt_mul_of_pos_right hrlt (Nat.two_pow_pos k)
    rw [hpow] at this
    exact this
  rw [hmod]
  have h2pos : 2 ^ k > 0 := Nat.two_pow_pos k
  have hmul0 : (r * 2 ^ k = 0) ↔ (r = 0) := by
    constructor
    · intro h
      by_cases hr : r = 0
      · exact hr
      · exfalso
        exact (Nat.mul_ne_zero hr (by omega : 2 ^ k ≠ 0)) h
    · intro h
      rw [h, Nat.zero_mul]
  simp only [ne_eq, hmul0]
  rfl

theorem FAddV8.farStickyBitOrig_eq_farStickyBit (f : Format) (s : FAddV8.Step1 f) :
    FAddV8.farStickyBitOrig f s =
      FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual false)
        s.expDiff.toNat := by
  rw [FAddV8.farStickyBitOrig_eq_of_manY]
  unfold FAddV3.farStickyBit FAddV3.manYSigned
  simp only [Bool.false_eq_true, ite_false]
  have hy : (BitVec.zeroExtend (f.mBits + 2) s.manYActual).toNat =
      s.manYActual.toNat := zeroExtend_toNat_eq_v8 (by omega) s.manYActual
  rw [hy, Nat.shiftLeft_eq]
  by_cases hd2 : s.expDiff.toNat ≤ 2
  · have hshift : FAddV8.stickyShift f s = f.mBits + 3 - s.expDiff.toNat := by
      unfold FAddV8.stickyShift
      have hnot : ¬ f.mBits + 3 < s.expDiff.toNat := by omega
      simp [hnot]
    have hmin : Nat.min (f.mBits + 2) (s.expDiff.toNat - 2) = 0 := by
      have hd20 : s.expDiff.toNat - 2 = 0 := by omega
      rw [hd20]
      apply Nat.min_eq_right
      omega
    rw [hshift, hmin]
    have hkge : f.mBits + 1 ≤ f.mBits + 3 - s.expDiff.toNat := by omega
    have hdiv : 2 ^ (f.mBits + 1) ∣ 2 ^ (f.mBits + 3 - s.expDiff.toNat) :=
      Nat.pow_dvd_pow 2 hkge
    have hzero : (s.manYActual.toNat * 2 ^ (f.mBits + 3 - s.expDiff.toNat)) %
        2 ^ (f.mBits + 1) = 0 := by
      have hdvd : 2 ^ (f.mBits + 1) ∣
          s.manYActual.toNat * 2 ^ (f.mBits + 3 - s.expDiff.toNat) :=
        Nat.dvd_trans hdiv
          (Nat.dvd_mul_left (2 ^ (f.mBits + 3 - s.expDiff.toNat)) s.manYActual.toNat)
      exact Nat.mod_eq_zero_of_dvd hdvd
    rw [hzero]
    simp [Nat.mod_one]
  · have hd3 : 3 ≤ s.expDiff.toNat := by omega
    by_cases hdm : s.expDiff.toNat ≤ f.mBits + 3
    · have hshift : FAddV8.stickyShift f s = f.mBits + 3 - s.expDiff.toNat := by
        unfold FAddV8.stickyShift
        have hnot : ¬ f.mBits + 3 < s.expDiff.toNat := by omega
        simp [hnot]
      have hmin : Nat.min (f.mBits + 2) (s.expDiff.toNat - 2) = s.expDiff.toNat - 2 := by
        apply Nat.min_eq_right
        omega
      rw [hshift, hmin]
      have hk : f.mBits + 3 - s.expDiff.toNat ≤ f.mBits + 1 := by omega
      have hbk : f.mBits + 1 - (f.mBits + 3 - s.expDiff.toNat) = s.expDiff.toNat - 2 := by
        omega
      have hiff := mul_two_pow_mod_ne_zero_iff s.manYActual.toNat
        (f.mBits + 3 - s.expDiff.toNat) (f.mBits + 1) hk
      rw [hbk] at hiff
      exact decide_eq_decide.mpr hiff
    · have hshift : FAddV8.stickyShift f s = 0 := by
        unfold FAddV8.stickyShift
        have hlt : f.mBits + 3 < s.expDiff.toNat := by omega
        simp [hlt]
      have hmin : Nat.min (f.mBits + 2) (s.expDiff.toNat - 2) = f.mBits + 2 := by
        apply Nat.min_eq_left
        omega
      rw [hshift, hmin]
      have hYlt := s.manYActual.isLt
      have hmod1 : s.manYActual.toNat % 2 ^ (f.mBits + 1) = s.manYActual.toNat :=
        Nat.mod_eq_of_lt hYlt
      have hmod2 : s.manYActual.toNat % 2 ^ (f.mBits + 2) = s.manYActual.toNat := by
        apply Nat.mod_eq_of_lt
        have hpow : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 2) := by
          rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
          have hpos := Nat.two_pow_pos (f.mBits + 1)
          omega
        omega
      rw [Nat.pow_zero, Nat.mul_one, hmod1, hmod2]

private theorem four_mul_rem_div_two_pow (d rem : Nat) (hd : 2 ≤ d)
    (hrem : rem < 2 ^ d) :
    (4 * rem) / 2 ^ d =
      2 * (if decide (2 ^ (d - 1) ≤ rem) then 1 else 0) +
        (if decide (2 ^ (d - 2) ≤ rem % 2 ^ (d - 1)) then 1 else 0) := by
  let Q := 2 ^ (d - 2)
  have hQpos : 0 < Q := Nat.two_pow_pos _
  have h2 : 2 ^ (d - 1) = 2 * Q := by
    dsimp [Q]
    rw [show d - 1 = (d - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h4 : 2 ^ d = 4 * Q := by
    have hpow : 2 ^ d = 2 ^ 2 * 2 ^ (d - 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow]
  have hdiv4 : (4 * rem) / 2 ^ d = rem / Q := by
    rw [h4]
    exact Nat.mul_div_mul_left rem Q (by omega : 0 < 4)
  have hrem4 : rem < 4 * Q := by
    rw [← h4]
    exact hrem
  rw [hdiv4, h2]
  change rem / Q =
    2 * (if decide (2 * Q ≤ rem) then 1 else 0) +
      (if decide (Q ≤ rem % (2 * Q)) then 1 else 0)
  by_cases hG : 2 * Q ≤ rem
  · have hGd : decide (2 * Q ≤ rem) = true := decide_eq_true hG
    have hmod : rem % (2 * Q) = rem - 2 * Q := by
      rw [Nat.mod_eq_sub_mod hG]
      exact Nat.mod_eq_of_lt (by omega)
    by_cases hR : Q ≤ rem % (2 * Q)
    · have hRd : decide (Q ≤ rem % (2 * Q)) = true := decide_eq_true hR
      have h3 : rem ≥ 3 * Q := by omega
      have hlt : rem < 4 * Q := hrem4
      have hdiv : rem / Q = 3 := by
        apply Nat.div_eq_of_lt_le (k := 3)
        · omega
        · omega
      rw [hdiv, hGd, hRd]
      simp
    · have hRd : decide (Q ≤ rem % (2 * Q)) = false := decide_eq_false hR
      have hlt3 : rem < 3 * Q := by omega
      have hgeo : 2 * Q ≤ rem := hG
      have hdiv : rem / Q = 2 := by
        apply Nat.div_eq_of_lt_le (k := 2)
        · omega
        · omega
      rw [hdiv, hGd, hRd]
      simp
  · have hGd : decide (2 * Q ≤ rem) = false := decide_eq_false hG
    have hlt2 : rem < 2 * Q := by omega
    have hmod : rem % (2 * Q) = rem := Nat.mod_eq_of_lt hlt2
    by_cases hR : Q ≤ rem % (2 * Q)
    · have hRd : decide (Q ≤ rem % (2 * Q)) = true := decide_eq_true hR
      have hdiv : rem / Q = 1 := by
        apply Nat.div_eq_of_lt_le (k := 1)
        · omega
        · omega
      rw [hdiv, hGd, hRd]
      simp
    · have hRd : decide (Q ≤ rem % (2 * Q)) = false := decide_eq_false hR
      have hltQ : rem < Q := by omega
      have hdiv : rem / Q = 0 := Nat.div_eq_of_lt hltQ
      rw [hdiv, hGd, hRd]
      simp

theorem FAddV3.manYSigned_false_toNat_v8 (f : Format)
    (Y : BitVec (f.mBits + 1)) :
    (FAddV3.manYSigned f Y false).toNat = Y.toNat := by
  unfold FAddV3.manYSigned
  simp

theorem FAddV8.farManYAfterShift_toNat_eq (f : Format) (s : FAddV8.Step1 f) :
    (FAddV8.farManYAfterShift f s).toNat =
      4 * (s.manYActual.toNat / 2 ^ s.expDiff.toNat) +
        2 * (if FAddV3.farGuardBit f (FAddV3.manYSigned f s.manYActual false)
              s.expDiff.toNat then 1 else 0) +
          (if FAddV3.farRoundBit f (FAddV3.manYSigned f s.manYActual false)
              s.expDiff.toNat then 1 else 0) := by
  rw [FAddV8.farManYAfterShift_toNat]
  let Y := s.manYActual.toNat
  let d := s.expDiff.toNat
  let ypos := FAddV3.manYSigned f s.manYActual false
  change (Y * 4) / 2 ^ d =
    4 * (Y / 2 ^ d) +
      2 * (if FAddV3.farGuardBit f ypos d then 1 else 0) +
        (if FAddV3.farRoundBit f ypos d then 1 else 0)
  have hYlt : Y < 2 ^ (f.mBits + 1) := s.manYActual.isLt
  have hYpos_toNat : ypos.toNat = Y := by
    dsimp [ypos, Y]
    exact FAddV3.manYSigned_false_toNat_v8 f s.manYActual
  have hYdecomp : Y = 2 ^ d * (Y / 2 ^ d) + Y % 2 ^ d :=
    (Nat.div_add_mod Y (2 ^ d)).symm
  have hY4 : Y * 4 = (2 ^ d * (Y / 2 ^ d) + Y % 2 ^ d) * 4 :=
    congrArg (fun x => x * 4) hYdecomp
  have h4Yeq : Y * 4 = 2 ^ d * (4 * (Y / 2 ^ d)) + 4 * (Y % 2 ^ d) := by
    rw [hY4, Nat.add_mul]
    ac_rfl
  have hsplit : (Y * 4) / 2 ^ d =
      4 * (Y / 2 ^ d) + (4 * (Y % 2 ^ d)) / 2 ^ d := by
    rw [h4Yeq, Nat.mul_add_div (Nat.two_pow_pos d)]
  rw [hsplit]
  by_cases hd0 : d = 0
  · rw [hd0]
    simp [FAddV3.farGuardBit, FAddV3.farRoundBit, Nat.div_one, Nat.mod_one]
  · by_cases hd1 : d = 1
    · rw [hd1]
      have hguard : FAddV3.farGuardBit f ypos 1 = decide (Y % 2 = 1) := by
        unfold FAddV3.farGuardBit
        have h1ne : (1 : Nat) ≠ 0 := by omega
        have hle : 1 ≤ f.mBits + 2 := by omega
        simp [h1ne, hle]
        rw [← BitVec.getLsbD_eq_getElem (by omega : 0 < f.mBits + 2),
          getLsbD_zero_decide, hYpos_toNat]
      have hround : FAddV3.farRoundBit f ypos 1 = false := by
        unfold FAddV3.farRoundBit
        simp
      rw [hguard, hround]
      have h4 : 4 * (Y % 2) = 2 * (2 * (Y % 2)) := by omega
      rw [h4, Nat.mul_div_right _ (by omega : 0 < 2)]
      have hmod2 : Y % 2 < 2 := Nat.mod_lt _ (by omega : 0 < 2)
      by_cases h0 : Y % 2 = 0
      · simp [h0]
      · have h1 : Y % 2 = 1 := by omega
        simp [h1]
    · have hd2 : 2 ≤ d := by omega
      have hremlt : Y % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      have hnonneg : 2 * ypos.toNat < 2 ^ (f.mBits + 2) := by
        rw [hYpos_toNat]
        have hmul : 2 * Y < 2 * 2 ^ (f.mBits + 1) :=
          Nat.mul_lt_mul_of_pos_left hYlt (by omega)
        have hpow2 : 2 * 2 ^ (f.mBits + 1) = 2 ^ (f.mBits + 2) := by
          rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega]
          rw [Nat.pow_succ 2 (f.mBits + 1)]
          exact Nat.mul_comm _ _
        rwa [hpow2] at hmul
      have hremOf : FAddV3.remOf ypos d = Y % 2 ^ d := by
        rw [FAddV3.remOf_of_nonneg ypos d hnonneg, hYpos_toNat]
      have hguard : FAddV3.farGuardBit f ypos d = decide (2 ^ (d - 1) ≤ Y % 2 ^ d) := by
        rw [FAddV3.farGuardBit_eq f ypos (by omega : 1 ≤ d), hremOf]
      have hround : FAddV3.farRoundBit f ypos d =
          decide (2 ^ (d - 2) ≤ (Y % 2 ^ d) % 2 ^ (d - 1)) := by
        rw [FAddV3.farRoundBit_eq f ypos (by omega : 2 ≤ d), hremOf]
      rw [hguard, hround]
      rw [four_mul_rem_div_two_pow d (Y % 2 ^ d) hd2 hremlt]
      ac_rfl

private theorem shiftLeft_one_or_one (x : Nat) :
    (x <<< 1) ||| 1 = 2 * x + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    simp [Nat.testBit_zero, Nat.testBit_or, Nat.shiftLeft_eq, Nat.mul_mod_right]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by
        have hpos : 1 < 2 ^ (j + 1) := by
          have := Nat.two_pow_pos (j + 1)
          omega
        exact hpos)
      simp [hdiv]
    have hshift : (x <<< 1).testBit (j + 1) = x.testBit j := by
      rw [Nat.testBit_shiftLeft]
      simp
    have hdiv2 : (2 * x + 1) / 2 = x := by
      rw [Nat.add_comm (2 * x) 1, Nat.add_mul_div_left 1 x (by omega : 0 < 2)]
      simp
    have hrhs : (2 * x + 1).testBit (j + 1) = x.testBit j := by
      rw [Nat.testBit_succ, hdiv2]
    rw [Nat.testBit_or, h1, hshift, hrhs]
    simp

theorem shiftLeft_one_or_bit (x : Nat) (b : Bool) :
    (x <<< 1) ||| (if b then 1 else 0) = 2 * x + (if b then 1 else 0) := by
  cases b
  · simp [Nat.shiftLeft_eq, Nat.mul_comm]
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    exact shiftLeft_one_or_one x

theorem FAddV8.farManYCat_toNat (f : Format) (s : FAddV8.Step1 f) :
    (FAddV8.farManYCat f s).toNat =
      2 * (FAddV8.farManYAfterShift f s).toNat +
        (if FAddV8.farStickyBitOrig f s then 1 else 0) := by
  unfold FAddV8.farManYCat
  change ((FAddV8.farManYAfterShift f s) ++
    (BitVec.ofBool (FAddV8.farStickyBitOrig f s))).toNat = _
  rw [BitVec.toNat_append]
  have hbit : (BitVec.ofBool (FAddV8.farStickyBitOrig f s)).toNat =
      (if FAddV8.farStickyBitOrig f s then 1 else 0) := by
    cases h : FAddV8.farStickyBitOrig f s <;> simp [BitVec.ofBool]
  rw [hbit]
  exact shiftLeft_one_or_bit (FAddV8.farManYAfterShift f s).toNat
    (FAddV8.farStickyBitOrig f s)

theorem FAddV8.farManYCat_toNat_eq (f : Format) (s : FAddV8.Step1 f) :
    (FAddV8.farManYCat f s).toNat =
      8 * (s.manYActual.toNat / 2 ^ s.expDiff.toNat) +
        4 * (if FAddV3.farGuardBit f (FAddV3.manYSigned f s.manYActual false)
              s.expDiff.toNat then 1 else 0) +
          2 * (if FAddV3.farRoundBit f (FAddV3.manYSigned f s.manYActual false)
                s.expDiff.toNat then 1 else 0) +
            (if FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual false)
              s.expDiff.toNat then 1 else 0) := by
  rw [FAddV8.farManYCat_toNat, FAddV8.farManYAfterShift_toNat_eq,
    FAddV8.farStickyBitOrig_eq_farStickyBit]
  omega

private theorem low_bits_of_cat_value (H : Nat) (G R S : Bool) :
    decide (4 ≤ (8 * H + 4 * (if G then 1 else 0) +
      2 * (if R then 1 else 0) + (if S then 1 else 0)) % 8) = G ∧
    decide (2 ≤ (8 * H + 4 * (if G then 1 else 0) +
      2 * (if R then 1 else 0) + (if S then 1 else 0)) % 4) = R ∧
    decide (1 ≤ (8 * H + 4 * (if G then 1 else 0) +
      2 * (if R then 1 else 0) + (if S then 1 else 0)) % 2) = S := by
  have h8_4 : (8 * H) % 4 = 0 := by
    rw [show (8 : Nat) = 4 * 2 by decide, Nat.mul_assoc]
    exact Nat.mul_mod_right 4 (2 * H)
  have h8_2 : (8 * H) % 2 = 0 := by
    rw [show (8 : Nat) = 2 * 4 by decide, Nat.mul_assoc]
    exact Nat.mul_mod_right 2 (4 * H)
  cases G <;> cases R <;> cases S <;>
    simp [h8_4, h8_2, Nat.add_mod, Nat.mul_mod_right, Nat.mul_mod_left, Nat.mod_eq_of_lt]

theorem FAddV8.farManYFinal_eq_cat_of_not_subtract (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = false) :
    FAddV8.farManYFinal f s = FAddV8.farManYCat f s := by
  unfold FAddV8.farManYFinal
  simp [hsub]

theorem FAddV8.farGuardBit_eq_of_not_subtract (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = false) :
    FAddV8.farGuardBit f s =
      FAddV3.farGuardBit f (FAddV3.manYSigned f s.manYActual false)
        s.expDiff.toNat := by
  rw [FAddV8.farGuardBit, FAddV8.farManYFinal_eq_cat_of_not_subtract f s hsub,
    getLsbD_eq_decide_mod, FAddV8.farManYCat_toNat_eq]
  exact (low_bits_of_cat_value (s.manYActual.toNat / 2 ^ s.expDiff.toNat)
    (FAddV3.farGuardBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat)
    (FAddV3.farRoundBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat)
    (FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat)).1

theorem FAddV8.farRoundBit_eq_of_not_subtract (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = false) :
    FAddV8.farRoundBit f s =
      FAddV3.farRoundBit f (FAddV3.manYSigned f s.manYActual false)
        s.expDiff.toNat := by
  rw [FAddV8.farRoundBit, FAddV8.farManYFinal_eq_cat_of_not_subtract f s hsub,
    getLsbD_eq_decide_mod, FAddV8.farManYCat_toNat_eq]
  exact (low_bits_of_cat_value (s.manYActual.toNat / 2 ^ s.expDiff.toNat)
    (FAddV3.farGuardBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat)
    (FAddV3.farRoundBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat)
    (FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat)).2.1

theorem FAddV8.farStickyBit_eq_of_not_subtract (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = false) :
    FAddV8.farStickyBit f s =
      FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual false)
        s.expDiff.toNat := by
  rw [FAddV8.farStickyBit, FAddV8.farManYFinal_eq_cat_of_not_subtract f s hsub,
    getLsbD_eq_decide_mod, FAddV8.farManYCat_toNat_eq]
  exact (low_bits_of_cat_value (s.manYActual.toNat / 2 ^ s.expDiff.toNat)
    (FAddV3.farGuardBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat)
    (FAddV3.farRoundBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat)
    (FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat)).2.2

theorem FAddV8.farManYDrop_eq_of_not_subtract (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = false) :
    FAddV8.farManYDrop f s =
      FAddV3.manYAfterShift f s.manYActual false s.expDiff.toNat := by
  apply BitVec.toNat_inj.mp
  rw [FAddV8.farManYDrop, FAddV8.farManYFinal_eq_cat_of_not_subtract f s hsub,
    BitVec.extractLsb'_toNat, FAddV8.farManYCat_toNat_eq,
    FAddV3.manYAfterShift_pos_toNat_v8]
  let H := s.manYActual.toNat / 2 ^ s.expDiff.toNat
  let G := FAddV3.farGuardBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat
  let R := FAddV3.farRoundBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat
  let S := FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual false) s.expDiff.toNat
  change (8 * H + 4 * (if G then 1 else 0) + 2 * (if R then 1 else 0) +
    (if S then 1 else 0)) >>> 3 % 2 ^ (f.mBits + 2) = H
  let c := 4 * (if G then 1 else 0) + 2 * (if R then 1 else 0) + (if S then 1 else 0)
  have hc_lt : c < 8 := by
    dsimp [c]
    cases G <;> cases R <;> cases S <;> simp
  have hCeq : 8 * H + 4 * (if G then 1 else 0) + 2 * (if R then 1 else 0) +
      (if S then 1 else 0) = 8 * H + c := by
    dsimp [c]
    ac_rfl
  rw [hCeq]
  have hdiv : (8 * H + c) / 8 = H := by
    rw [Nat.add_comm (8 * H) c, Nat.add_mul_div_left c H (by omega : 0 < 8)]
    simp [Nat.div_eq_of_lt hc_lt]
  have hHlt : H < 2 ^ (f.mBits + 2) := by
    have hYlt := s.manYActual.isLt
    have hle : H ≤ s.manYActual.toNat := Nat.div_le_self _ _
    have hpow : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 2) := by
      rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega]
      rw [Nat.pow_succ 2 (f.mBits + 1)]
      have hpos := Nat.two_pow_pos (f.mBits + 1)
      omega
    omega
  rw [Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 3 = 8 by decide]
  rw [hdiv, Nat.mod_eq_of_lt hHlt]

theorem FAddV8.farSum_eq_of_not_subtract (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = false) :
    FAddV8.farSum f s =
      FAddV3.farSum f s.manXActual s.manYActual false s.expDiff.toNat := by
  unfold FAddV8.farSum FAddV3.farSum FAddV8.farManXPad
  rw [FAddV8.farManYDrop_eq_of_not_subtract f s hsub]

private theorem two_mul_lt_two_pow_v8 (f : Format)
    (Y : BitVec (f.mBits + 1)) :
    2 * Y.toNat < 2 ^ (f.mBits + 2) := by
  have hYlt := Y.isLt
  have hmul : 2 * Y.toNat < 2 * 2 ^ (f.mBits + 1) :=
    Nat.mul_lt_mul_of_pos_left hYlt (by omega)
  have hpow : 2 * 2 ^ (f.mBits + 1) = 2 ^ (f.mBits + 2) := by
    rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega]
    rw [Nat.pow_succ 2 (f.mBits + 1)]
    exact Nat.mul_comm _ _
  rwa [hpow] at hmul

theorem FAddV3.manYSigned_false_getLsbD_zero_v8 (f : Format)
    (Y : BitVec (f.mBits + 1)) :
    (FAddV3.manYSigned f Y false).getLsbD 0 =
      decide (Y.toNat % 2 = 1) := by
  unfold FAddV3.manYSigned
  simp only [Bool.false_eq_true, ite_false]
  have hbit : (BitVec.zeroExtend (f.mBits + 2) Y).getLsbD 0 =
      Y.getLsbD 0 := by
    rw [getLsbD_zero_decide, getLsbD_zero_decide]
    have htoNat : (BitVec.zeroExtend (f.mBits + 2) Y).toNat = Y.toNat :=
      zeroExtend_toNat_eq_v8 (w := f.mBits + 1) (v := f.mBits + 2)
        (by omega) Y
    rw [htoNat]
  rw [hbit, getLsbD_zero_decide]

theorem FAddV3.remOf_manYSigned_false_v8 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    FAddV3.remOf (FAddV3.manYSigned f Y false) d = Y.toNat % 2 ^ d := by
  let ypos := FAddV3.manYSigned f Y false
  have hy : ypos.toNat = Y.toNat :=
    FAddV3.manYSigned_false_toNat_v8 f Y
  have hnonneg : 2 * ypos.toNat < 2 ^ (f.mBits + 2) := by
    rw [hy]
    exact two_mul_lt_two_pow_v8 f Y
  rw [FAddV3.remOf_of_nonneg ypos d hnonneg, hy]

theorem FAddV3.farGuardBit_pos_v8 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    FAddV3.farGuardBit f (FAddV3.manYSigned f Y false) d =
      if d = 0 then false
      else if d = 1 then decide (Y.toNat % 2 = 1)
      else decide (2 ^ (d - 1) ≤ Y.toNat % 2 ^ d) := by
  by_cases hd0 : d = 0
  · subst d
    simp [FAddV3.farGuardBit]
  · by_cases hd1 : d = 1
    · subst d
      unfold FAddV3.farGuardBit
      have h1ne : (1 : Nat) ≠ 0 := by omega
      have hle : 1 ≤ f.mBits + 2 := by omega
      simp [h1ne, hle]
      rw [← BitVec.getLsbD_eq_getElem (by omega : 0 < f.mBits + 2)]
      exact FAddV3.manYSigned_false_getLsbD_zero_v8 f Y
    · have hd2 : 2 ≤ d := by omega
      rw [FAddV3.farGuardBit_eq f (FAddV3.manYSigned f Y false)
        (by omega : 1 ≤ d), FAddV3.remOf_manYSigned_false_v8]
      simp [hd0, hd1]

theorem FAddV3.farRoundBit_pos_v8 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    FAddV3.farRoundBit f (FAddV3.manYSigned f Y false) d =
      if d < 2 then false
      else decide (2 ^ (d - 2) ≤ (Y.toNat % 2 ^ d) % 2 ^ (d - 1)) := by
  by_cases hdlt : d < 2
  · have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with rfl | rfl <;>
      simp [FAddV3.farRoundBit]
  · have hd2 : 2 ≤ d := by omega
    rw [FAddV3.farRoundBit_eq f (FAddV3.manYSigned f Y false) hd2,
      FAddV3.remOf_manYSigned_false_v8]
    simp [hdlt]

theorem FAddV3.farStickyBit_pos_v8 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    FAddV3.farStickyBit f (FAddV3.manYSigned f Y false) d =
      if d < 2 then false
      else decide ((Y.toNat % 2 ^ d) % 2 ^ (d - 2) ≠ 0) := by
  by_cases hdlt : d < 2
  · have hd01 : d = 0 ∨ d = 1 := by omega
    rcases hd01 with rfl | rfl <;>
      simp [FAddV3.farStickyBit, Nat.mod_one]
  · have hd2 : 2 ≤ d := by omega
    rw [FAddV3.farStickyBit_eq f (FAddV3.manYSigned f Y false) hd2,
      FAddV3.remOf_manYSigned_false_v8]
    simp [hdlt]

private theorem four_two_one_zero_iff (G R S : Bool) :
    (4 * (if G then 1 else 0) + 2 * (if R then 1 else 0) +
      (if S then 1 else 0) = 0) ↔
    (G = false ∧ R = false ∧ S = false) := by
  cases G <;> cases R <;> cases S <;> simp

theorem FAddV3.pos_c_eq_zero_iff (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    (4 * (if FAddV3.farGuardBit f (FAddV3.manYSigned f Y false) d then 1 else 0) +
      2 * (if FAddV3.farRoundBit f (FAddV3.manYSigned f Y false) d then 1 else 0) +
      (if FAddV3.farStickyBit f (FAddV3.manYSigned f Y false) d then 1 else 0) = 0)
    ↔ Y.toNat % 2 ^ d = 0 := by
  by_cases hd0 : d = 0
  · subst d
    simp [FAddV3.farGuardBit, FAddV3.farRoundBit, FAddV3.farStickyBit, Nat.mod_one]
  · by_cases hd1 : d = 1
    · subst d
      rw [FAddV3.farGuardBit_pos_v8, FAddV3.farRoundBit_pos_v8,
        FAddV3.farStickyBit_pos_v8]
      simp
      have hmod2 : Y.toNat % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases h0 : Y.toNat % 2 = 0
      · simp [h0]
      · have h1 : Y.toNat % 2 = 1 := by omega
        simp [h1]
    · have hd2 : 2 ≤ d := by omega
      let ypos := FAddV3.manYSigned f Y false
      have hguard : FAddV3.farGuardBit f ypos d =
          decide (2 ^ (d - 1) ≤ Y.toNat % 2 ^ d) := by
        rw [FAddV3.farGuardBit_pos_v8]
        simp [hd0, hd1]
      have hround : FAddV3.farRoundBit f ypos d =
          decide (2 ^ (d - 2) ≤ (Y.toNat % 2 ^ d) % 2 ^ (d - 1)) := by
        rw [FAddV3.farRoundBit_pos_v8]
        simp [hd0, hd1, show ¬ d < 2 by omega]
      have hsticky : FAddV3.farStickyBit f ypos d =
          decide ((Y.toNat % 2 ^ d) % 2 ^ (d - 2) ≠ 0) := by
        rw [FAddV3.farStickyBit_pos_v8]
        simp [show ¬ d < 2 by omega]
      rw [hguard, hround, hsticky]
      rw [four_two_one_zero_iff]
      have hremlt : Y.toNat % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      constructor
      · intro h
        rcases h with ⟨hG, hR, hS⟩
        have hGf : ¬ (2 ^ (d - 1) ≤ Y.toNat % 2 ^ d) := of_decide_eq_false hG
        have hRf : ¬ (2 ^ (d - 2) ≤ (Y.toNat % 2 ^ d) % 2 ^ (d - 1)) :=
          of_decide_eq_false hR
        have hSf : ¬ ((Y.toNat % 2 ^ d) % 2 ^ (d - 2) ≠ 0) := of_decide_eq_false hS
        have hGlt : Y.toNat % 2 ^ d < 2 ^ (d - 1) := by omega
        have hmod1 : (Y.toNat % 2 ^ d) % 2 ^ (d - 1) = Y.toNat % 2 ^ d :=
          Nat.mod_eq_of_lt hGlt
        have hRlt : Y.toNat % 2 ^ d < 2 ^ (d - 2) := by
          have h := hRf
          rw [hmod1] at h
          omega
        have hmod2 : (Y.toNat % 2 ^ d) % 2 ^ (d - 2) = Y.toNat % 2 ^ d :=
          Nat.mod_eq_of_lt hRlt
        have h0 : Y.toNat % 2 ^ d = 0 := by
          rw [← hmod2]
          simpa using hSf
        exact h0
      · intro hrem0
        have hGf : decide (2 ^ (d - 1) ≤ Y.toNat % 2 ^ d) = false := by
          apply decide_eq_false
          rw [hrem0]
          have hpos := Nat.two_pow_pos (d - 1)
          omega
        have hRf : decide (2 ^ (d - 2) ≤
            (Y.toNat % 2 ^ d) % 2 ^ (d - 1)) = false := by
          apply decide_eq_false
          rw [hrem0]
          simp
        have hSf : decide ((Y.toNat % 2 ^ d) % 2 ^ (d - 2) ≠ 0) = false := by
          apply decide_eq_false
          rw [hrem0]
          simp
        exact ⟨hGf, hRf, hSf⟩

private theorem neg_final_drop (m H c : Nat) (hc : c < 8)
    (hH : H < 2 ^ (m + 1)) :
    (((2 ^ (m + 5) - (8 * H + c)) % 2 ^ (m + 5)) / 8) =
      (2 ^ (m + 2) - H - (if c = 0 then 0 else 1)) % 2 ^ (m + 2) := by
  let P := 2 ^ (m + 2)
  have hP : 2 ^ (m + 5) = 8 * P := by
    dsimp [P]
    rw [show m + 5 = (m + 2) + 3 by omega]
    rw [Nat.pow_add 2 (m + 2) 3]
    have h8 : (2 : Nat) ^ 3 = 8 := by decide
    rw [h8, Nat.mul_comm]
  have hPpos : 0 < P := Nat.two_pow_pos _
  have hHltP : H < P := by
    dsimp [P]
    have hpow : 2 ^ (m + 1) ≤ 2 ^ (m + 2) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m + 1 ≤ m + 2)
    omega
  have hCval : 8 * H + c < 8 * P := by
    omega
  by_cases hc0 : c = 0
  · subst c
    have hdiff : 8 * P - (8 * H + 0) = 8 * (P - H) := by omega
    rw [hP, hdiff, Nat.mul_mod_mul_left, Nat.mul_div_right _ (by omega : 0 < 8)]
    simp [P]
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
    have hlt : 8 * P - (8 * H + c) < 8 * P := by omega
    have hdiff : 8 * P - (8 * H + c) = 8 * (P - H - 1) + (8 - c) := by omega
    rw [hP, Nat.mod_eq_of_lt hlt, hdiff]
    rw [Nat.add_comm (8 * (P - H - 1)) (8 - c)]
    rw [Nat.add_mul_div_left (8 - c) (P - H - 1) (by omega : 0 < 8)]
    have hsmall : (8 - c) < 8 := by omega
    simp [Nat.div_eq_of_lt hsmall, hc0]
    change P - H - 1 = (P - H - 1) % P
    rw [Nat.mod_eq_of_lt (by omega : P - H - 1 < P)]

theorem FAddV8.farManYFinal_toNat (f : Format) (s : FAddV8.Step1 f) :
    (FAddV8.farManYFinal f s).toNat =
      if s.subtract then
        (2 ^ (f.mBits + 5) - (FAddV8.farManYCat f s).toNat) % 2 ^ (f.mBits + 5)
      else (FAddV8.farManYCat f s).toNat := by
  cases hsub : s.subtract
  · rw [FAddV8.farManYFinal_eq_cat_of_not_subtract f s hsub]
    simp
  · unfold FAddV8.farManYFinal
    simp [hsub, BitVec.toNat_not, BitVec.toNat_add]
    have hC := (FAddV8.farManYCat f s).isLt
    have heq : 2 ^ (f.mBits + 5) - 1 - (FAddV8.farManYCat f s).toNat + 1 =
        2 ^ (f.mBits + 5) - (FAddV8.farManYCat f s).toNat := by omega
    rw [heq]

private theorem neg_ediv_two_pow (Y d : Nat) :
    ((-(Y : Int)) / ((2 ^ d : Nat) : Int)) =
      if Y % 2 ^ d = 0 then -((Y / 2 ^ d : Nat) : Int)
      else -((Y / 2 ^ d : Nat) : Int) - 1 := by
  let H := Y / 2 ^ d
  let R := Y % 2 ^ d
  let M : Int := ((2 ^ d : Nat) : Int)
  have hMpos : 0 < M := by
    dsimp [M]
    have h := Nat.two_pow_pos d
    exact_mod_cast h
  have hdecomp : (Y : Int) = (H : Int) * M + (R : Int) := by
    have h := Nat.div_add_mod Y (2 ^ d)
    have hcast : ((2 ^ d : Nat) : Int) * (H : Int) + (R : Int) = (Y : Int) := by
      exact_mod_cast h
    rw [Int.mul_comm] at hcast
    exact hcast.symm
  have hRlt : R < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
  have hRM : (R : Int) < M := by
    dsimp [M]
    exact_mod_cast hRlt
  by_cases hR0 : R = 0
  · have hR0' : Y % 2 ^ d = 0 := by simpa [R] using hR0
    have hYeq : (Y : Int) = (H : Int) * M := by simpa [R, hR0] using hdecomp
    have hq : (-(Y : Int)) / M = -(H : Int) := by
      rw [hYeq]
      apply Int.ediv_eq_of_eq_mul_left (by omega : M ≠ 0)
      rw [Int.neg_mul]
    have hq' : (-(Y : Int)) / ((2 ^ d : Nat) : Int) =
        -((Y / 2 ^ d : Nat) : Int) := by
      simpa [M, H] using hq
    rw [ite_eq_left hR0']
    exact hq'
  · have hR0' : ¬ (Y % 2 ^ d = 0) := by simpa [R] using hR0
    have hRpos : 0 < R := Nat.pos_of_ne_zero hR0
    have hRposInt : (0 : Int) < (R : Int) := by exact_mod_cast hRpos
    let q : Int := -(H : Int) - 1
    have hqdef : q = -(H : Int) - 1 := rfl
    have hqM : q * M = -((H : Int) * M) - M := by
      dsimp [q]
      rw [Int.sub_mul, Int.neg_mul, Int.one_mul]
    have hnegY : -(Y : Int) = -((H : Int) * M) - (R : Int) := by
      rw [hdecomp, Int.neg_add, Int.sub_eq_add_neg]
    have hqM_le : q * M ≤ -(Y : Int) := by
      rw [hqM, hnegY]
      omega
    have hle : q ≤ (-(Y : Int)) / M :=
      (Int.le_ediv_iff_mul_le hMpos).mpr hqM_le
    have hq1 : q + 1 = -(H : Int) := by
      dsimp [q]
      omega
    have hq1M : (q + 1) * M = -((H : Int) * M) := by
      rw [hq1, Int.neg_mul]
    have hYlt : -(Y : Int) < (q + 1) * M := by
      rw [hnegY, hq1M]
      omega
    have hlt : (-(Y : Int)) / M < q + 1 :=
      (Int.ediv_lt_iff_lt_mul hMpos).mpr hYlt
    have hdivq : (-(Y : Int)) / M = q := by omega
    have hq' : (-(Y : Int)) / ((2 ^ d : Nat) : Int) =
        -((Y / 2 ^ d : Nat) : Int) - 1 := by
      simpa [q, H, M] using hdivq
    rw [ite_eq_right hR0']
    exact hq'

private theorem neg_emod_toNat (k P : Nat) (hk : k ≤ P) :
    ((-(k : Int)) % ((P : Nat) : Int)).toNat = (P - k) % P := by
  by_cases hk0 : k = 0
  · subst k
    simp
  · by_cases hkP : k = P
    · subst k
      rw [Int.neg_emod]
      simp
    · have hklt : k < P := by omega
      have hnotdvd : ¬ ((P : Int) ∣ (k : Int)) := by
        rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
        simp [Nat.mod_eq_of_lt hklt, hk0]
      rw [Int.neg_emod]
      rw [ite_eq_right hnotdvd]
      rw [Int.natAbs_natCast]
      have hkmodInt : ((k : Int) % (P : Int)) = (k : Int) := by
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg k)]
        exact_mod_cast hklt
      rw [hkmodInt]
      rw [← Int.natCast_sub hk]
      rw [Int.toNat_natCast]
      rw [Nat.mod_eq_of_lt (by omega : P - k < P)]

/-- The three low summary bits of the positive aligned Y, as a natural number. -/
def FAddV3.farPosC (f : Format) (Y : BitVec (f.mBits + 1)) (d : Nat) : Nat :=
  4 * (if FAddV3.farGuardBit f (FAddV3.manYSigned f Y false) d then 1 else 0) +
    2 * (if FAddV3.farRoundBit f (FAddV3.manYSigned f Y false) d then 1 else 0) +
      (if FAddV3.farStickyBit f (FAddV3.manYSigned f Y false) d then 1 else 0)

theorem FAddV3.farPosC_eq_zero_iff (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    FAddV3.farPosC f Y d = 0 ↔ Y.toNat % 2 ^ d = 0 := by
  simpa [FAddV3.farPosC] using FAddV3.pos_c_eq_zero_iff f Y d

theorem FAddV8.farManYCat_toNat_eq_C (f : Format) (s : FAddV8.Step1 f) :
    (FAddV8.farManYCat f s).toNat =
      8 * (s.manYActual.toNat / 2 ^ s.expDiff.toNat) +
        FAddV3.farPosC f s.manYActual s.expDiff.toNat := by
  rw [FAddV8.farManYCat_toNat_eq]
  unfold FAddV3.farPosC
  ac_rfl

theorem FAddV3.manYAfterShift_neg_toNat_v8_C (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    (FAddV3.manYAfterShift f Y true d).toNat =
      (2 ^ (f.mBits + 2) - Y.toNat / 2 ^ d -
        (if FAddV3.farPosC f Y d = 0 then 0 else 1)) % 2 ^ (f.mBits + 2) := by
  rw [FAddV3.manYAfterShift_neg_toInt_v8]
  rw [neg_ediv_two_pow]
  by_cases hR : Y.toNat % 2 ^ d = 0
  · rw [ite_eq_left hR]
    have hle : Y.toNat / 2 ^ d ≤ 2 ^ (f.mBits + 2) := by
      have hYlt := Y.isLt
      have hleY : Y.toNat / 2 ^ d ≤ Y.toNat := Nat.div_le_self _ _
      have hpow : 2 ^ (f.mBits + 1) ≤ 2 ^ (f.mBits + 2) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.mBits + 1 ≤ f.mBits + 2)
      omega
    rw [neg_emod_toNat (Y.toNat / 2 ^ d) (2 ^ (f.mBits + 2)) hle]
    have hc0 : FAddV3.farPosC f Y d = 0 :=
      (FAddV3.farPosC_eq_zero_iff f Y d).mpr hR
    rw [ite_eq_left hc0]
    simp
  · rw [ite_eq_right hR]
    have hneg : (-((Y.toNat / 2 ^ d : Nat) : Int) - 1) =
        -(((Y.toNat / 2 ^ d + 1 : Nat)) : Int) := by
      rw [Int.natCast_add]
      omega
    rw [hneg]
    have hle : Y.toNat / 2 ^ d + 1 ≤ 2 ^ (f.mBits + 2) := by
      have hYlt := Y.isLt
      have hleY : Y.toNat / 2 ^ d ≤ Y.toNat := Nat.div_le_self _ _
      have hpow : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 2) := by
        rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega]
        rw [Nat.pow_succ 2 (f.mBits + 1)]
        have hpos := Nat.two_pow_pos (f.mBits + 1)
        omega
      omega
    rw [neg_emod_toNat (Y.toNat / 2 ^ d + 1) (2 ^ (f.mBits + 2)) hle]
    have hcne : FAddV3.farPosC f Y d ≠ 0 := by
      intro hc
      exact hR ((FAddV3.farPosC_eq_zero_iff f Y d).mp hc)
    rw [ite_eq_right hcne]
    have hsub : 2 ^ (f.mBits + 2) - (Y.toNat / 2 ^ d + 1) =
        2 ^ (f.mBits + 2) - Y.toNat / 2 ^ d - 1 := by omega
    rw [hsub]

private theorem farPosC_lt_eight (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    FAddV3.farPosC f Y d < 8 := by
  unfold FAddV3.farPosC
  have h1 : (if FAddV3.farGuardBit f (FAddV3.manYSigned f Y false) d then 1 else 0) ≤ 1 := by
    split <;> omega
  have h2 : (if FAddV3.farRoundBit f (FAddV3.manYSigned f Y false) d then 1 else 0) ≤ 1 := by
    split <;> omega
  have h3 : (if FAddV3.farStickyBit f (FAddV3.manYSigned f Y false) d then 1 else 0) ≤ 1 := by
    split <;> omega
  omega

theorem FAddV8.farManYDrop_eq_of_subtract (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = true) :
    FAddV8.farManYDrop f s =
      FAddV3.manYAfterShift f s.manYActual true s.expDiff.toNat := by
  apply BitVec.toNat_inj.mp
  rw [FAddV8.farManYDrop, BitVec.extractLsb'_toNat, FAddV8.farManYFinal_toNat]
  simp only [hsub, ite_true]
  rw [Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 3 = 8 by decide]
  rw [FAddV8.farManYCat_toNat_eq_C]
  have hH : s.manYActual.toNat / 2 ^ s.expDiff.toNat < 2 ^ (f.mBits + 1) := by
    have hYlt := s.manYActual.isLt
    have hle := Nat.div_le_self s.manYActual.toNat (2 ^ s.expDiff.toNat)
    omega
  have hc : FAddV3.farPosC f s.manYActual s.expDiff.toNat < 8 :=
    farPosC_lt_eight f s.manYActual s.expDiff.toNat
  have hdrop := neg_final_drop f.mBits
    (s.manYActual.toNat / 2 ^ s.expDiff.toNat)
    (FAddV3.farPosC f s.manYActual s.expDiff.toNat) hc hH
  rw [hdrop]
  rw [Nat.mod_mod]
  rw [FAddV3.manYAfterShift_neg_toNat_v8_C]

theorem FAddV8.farSum_eq_of_subtract (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = true) :
    FAddV8.farSum f s =
      FAddV3.farSum f s.manXActual s.manYActual true s.expDiff.toNat := by
  unfold FAddV8.farSum FAddV3.farSum FAddV8.farManXPad
  rw [FAddV8.farManYDrop_eq_of_subtract f s hsub]


private theorem FAddV3.farGuardBit_pos_ge2 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) (hd : 2 ≤ d) :
    FAddV3.farGuardBit f (FAddV3.manYSigned f Y false) d =
      decide (2 ^ (d - 1) ≤ Y.toNat % 2 ^ d) := by
  rw [FAddV3.farGuardBit_pos_v8]
  rw [ite_eq_right (by omega : ¬ d = 0)]
  rw [ite_eq_right (by omega : ¬ d = 1)]

private theorem FAddV3.farRoundBit_pos_ge2 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) (hd : 2 ≤ d) :
    FAddV3.farRoundBit f (FAddV3.manYSigned f Y false) d =
      decide (2 ^ (d - 2) ≤ (Y.toNat % 2 ^ d) % 2 ^ (d - 1)) := by
  rw [FAddV3.farRoundBit_pos_v8]
  rw [ite_eq_right (by omega : ¬ d < 2)]

private theorem FAddV3.farStickyBit_pos_ge2 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) (hd : 2 ≤ d) :
    FAddV3.farStickyBit f (FAddV3.manYSigned f Y false) d =
      decide ((Y.toNat % 2 ^ d) % 2 ^ (d - 2) ≠ 0) := by
  rw [FAddV3.farStickyBit_pos_v8]
  rw [ite_eq_right (by omega : ¬ d < 2)]

private theorem two_comp_summary_qb (Q q b : Nat) (hQ : 0 < Q)
    (hq : q < 4) (hb : b < Q) :
    let rem := Q * q + b
    let G := decide (2 * Q ≤ rem)
    let R := decide (Q ≤ rem % (2 * Q))
    let S := decide (b ≠ 0)
    let nrem := (4 * Q - rem) % (4 * Q)
    let c := (if G then 4 else 0) + (if R then 2 else 0) + (if S then 1 else 0)
    let n := (8 - c) % 8
    decide (2 * Q ≤ nrem) = decide (4 ≤ n) ∧
    decide (Q ≤ nrem % (2 * Q)) = decide (2 ≤ n % 4) ∧
    decide (nrem % Q ≠ 0) = decide (1 ≤ n % 2) := by
  dsimp only
  have hQne : Q ≠ 0 := by omega
  have hqcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hqcases with rfl | rfl | rfl | rfl
  · by_cases hb0 : b = 0
    · subst b
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      have hG : ¬ (2 * Q ≤ 0) := by omega
      have hR : ¬ (Q ≤ 0 % (2 * Q)) := by
        rw [Nat.zero_mod]
        omega
      have hS : ¬ (0 ≠ 0) := by simp
      have hnrem : (4 * Q - 0) % (4 * Q) = 0 := by
        rw [Nat.sub_zero, Nat.mod_self]
      refine ⟨?_, ?_, ?_⟩
      · apply decide_eq_decide.mpr
        simp [hnrem, hG, hR, hS, hQne]
      · apply decide_eq_decide.mpr
        simp [hnrem, hG, hR, hS, hQne]
      · apply decide_eq_decide.mpr
        simp [hnrem, hG, hR, hS, hQne]
    · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      have hG : ¬ (2 * Q ≤ b) := by omega
      have hR : ¬ (Q ≤ b % (2 * Q)) := by
        rw [Nat.mod_eq_of_lt (by omega : b < 2 * Q)]
        omega
      have hS : b ≠ 0 := hb0
      have hnrem : (4 * Q - b) % (4 * Q) = 4 * Q - b := by
        apply Nat.mod_eq_of_lt
        omega
      have hmod2 : (4 * Q - b) % (2 * Q) = 2 * Q - b := by
        rw [Nat.mod_eq_sub_mod (by omega : 2 * Q ≤ 4 * Q - b)]
        have hEq : 4 * Q - b - 2 * Q = 2 * Q - b := by omega
        rw [hEq, Nat.mod_eq_of_lt (by omega : 2 * Q - b < 2 * Q)]
      have hmodQ : (4 * Q - b) % Q = Q - b := by
        have hEq : 4 * Q - b = (Q - b) + Q * 3 := by omega
        rw [hEq, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_, ?_⟩
      · apply decide_eq_decide.mpr
        simp [hnrem, hG, hR, hS, hQ, hQne]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmod2, hG, hR, hS, hQ, hQne]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmodQ, hG, hR, hS, hQ, hQne]
        try omega
  · simp only [Nat.mul_one]
    have hG : ¬ (2 * Q ≤ Q + b) := by omega
    have hR : Q ≤ (Q + b) % (2 * Q) := by
      rw [Nat.mod_eq_of_lt (by omega : Q + b < 2 * Q)]
      omega
    by_cases hb0 : b = 0
    · subst b
      simp only [Nat.add_zero]
      simp only [Nat.add_zero] at hG hR
      have hS : ¬ (0 ≠ 0) := by simp
      have hnrem : (4 * Q - Q) % (4 * Q) = 3 * Q := by
        have hEq : 4 * Q - Q = 3 * Q := by omega
        rw [hEq, Nat.mod_eq_of_lt (by omega : 3 * Q < 4 * Q)]
      have hmod2 : (3 * Q) % (2 * Q) = Q := by
        rw [Nat.mod_eq_sub_mod (by omega : 2 * Q ≤ 3 * Q)]
        have hEq : 3 * Q - 2 * Q = Q := by omega
        rw [hEq, Nat.mod_eq_of_lt (by omega : Q < 2 * Q)]
      have hmodQ : (3 * Q) % Q = 0 := by
        rw [show 3 * Q = Q * 3 by omega, Nat.mul_mod_right]
      refine ⟨?_, ?_, ?_⟩
      · apply decide_eq_decide.mpr
        simp [hnrem, hG, hR, hS, hQ, hQne]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmod2, hG, hR, hS, hQ, hQne]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmodQ, hG, hR, hS, hQ, hQne]
        try omega
    · have hS : b ≠ 0 := hb0
      have hnrem : (4 * Q - (Q + b)) % (4 * Q) = 3 * Q - b := by
        have hEq : 4 * Q - (Q + b) = 3 * Q - b := by omega
        rw [hEq]
        apply Nat.mod_eq_of_lt
        omega
      have hmod2 : (3 * Q - b) % (2 * Q) = Q - b := by
        rw [Nat.mod_eq_sub_mod (by omega : 2 * Q ≤ 3 * Q - b)]
        have hEq : 3 * Q - b - 2 * Q = Q - b := by omega
        rw [hEq, Nat.mod_eq_of_lt (by omega : Q - b < 2 * Q)]
      have hmodQ : (3 * Q - b) % Q = Q - b := by
        have hEq : 3 * Q - b = (Q - b) + Q * 2 := by omega
        rw [hEq, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_, ?_⟩
      · apply decide_eq_decide.mpr
        simp [hnrem, hG, hR, hS, hQ, hQne, hb]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmod2, hG, hR, hS, hQ, hQne, hb]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmodQ, hG, hR, hS, hQ, hQne, hb]
        try omega
  · rw [Nat.mul_comm Q 2]
    have hG : 2 * Q ≤ 2 * Q + b := by omega
    have hR : ¬ (Q ≤ b % (2 * Q)) := by
      rw [Nat.mod_eq_of_lt (by omega : b < 2 * Q)]
      omega
    by_cases hb0 : b = 0
    · subst b
      simp only [Nat.add_zero]
      simp only [Nat.add_zero] at hG
      simp only [Nat.zero_mod] at hR
      have hS : ¬ (0 ≠ 0) := by simp
      have hnrem : (4 * Q - 2 * Q) % (4 * Q) = 2 * Q := by
        have hEq : 4 * Q - 2 * Q = 2 * Q := by omega
        rw [hEq, Nat.mod_eq_of_lt (by omega : 2 * Q < 4 * Q)]
      have hmod2 : (2 * Q) % (2 * Q) = 0 := Nat.mod_self _
      have hmodQ : (2 * Q) % Q = 0 := by
        rw [show 2 * Q = Q * 2 by omega, Nat.mul_mod_right]
      refine ⟨?_, ?_, ?_⟩
      · apply decide_eq_decide.mpr
        simp [hnrem, hG, hR, hS, hQ, hQne]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmod2, hG, hR, hS, hQ, hQne]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmodQ, hG, hR, hS, hQ, hQne]
        try omega
    · have hS : b ≠ 0 := hb0
      have hnrem : (4 * Q - (2 * Q + b)) % (4 * Q) = 2 * Q - b := by
        have hEq : 4 * Q - (2 * Q + b) = 2 * Q - b := by omega
        rw [hEq]
        apply Nat.mod_eq_of_lt
        omega
      have hmod2 : (2 * Q - b) % (2 * Q) = 2 * Q - b := by
        apply Nat.mod_eq_of_lt
        omega
      have hmodQ : (2 * Q - b) % Q = Q - b := by
        rw [Nat.mod_eq_sub_mod (by omega : Q ≤ 2 * Q - b)]
        have hEq : 2 * Q - b - Q = Q - b := by omega
        rw [hEq, Nat.mod_eq_of_lt (by omega : Q - b < Q)]
      refine ⟨?_, ?_, ?_⟩
      · apply decide_eq_decide.mpr
        simp [hnrem, hG, hR, hS, hQ, hQne, hb]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmod2, hG, hR, hS, hQ, hQne, hb]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmodQ, hG, hR, hS, hQ, hQne, hb]
        try omega
  · rw [Nat.mul_comm Q 3]
    have hG : 2 * Q ≤ 3 * Q + b := by omega
    have hmodR : (3 * Q + b) % (2 * Q) = Q + b := by
      rw [Nat.mod_eq_sub_mod (by omega : 2 * Q ≤ 3 * Q + b)]
      have hEq : 3 * Q + b - 2 * Q = Q + b := by omega
      rw [hEq, Nat.mod_eq_of_lt (by omega : Q + b < 2 * Q)]
    have hR : Q ≤ (3 * Q + b) % (2 * Q) := by
      rw [hmodR]
      omega
    by_cases hb0 : b = 0
    · subst b
      simp only [Nat.add_zero]
      simp only [Nat.add_zero] at hG hR
      have hS : ¬ (0 ≠ 0) := by simp
      have hnrem : (4 * Q - 3 * Q) % (4 * Q) = Q := by
        have hEq : 4 * Q - 3 * Q = Q := by omega
        rw [hEq, Nat.mod_eq_of_lt (by omega : Q < 4 * Q)]
      have hmod2 : Q % (2 * Q) = Q := Nat.mod_eq_of_lt (by omega : Q < 2 * Q)
      have hmodQ : Q % Q = 0 := Nat.mod_self _
      refine ⟨?_, ?_, ?_⟩
      · apply decide_eq_decide.mpr
        simp [hnrem, hG, hR, hS, hQ, hQne]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmod2, hG, hR, hS, hQ, hQne]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmodQ, hG, hR, hS, hQ, hQne]
        try omega
    · have hS : b ≠ 0 := hb0
      have hnrem : (4 * Q - (3 * Q + b)) % (4 * Q) = Q - b := by
        have hEq : 4 * Q - (3 * Q + b) = Q - b := by omega
        rw [hEq]
        apply Nat.mod_eq_of_lt
        omega
      have hmod2 : (Q - b) % (2 * Q) = Q - b := by
        apply Nat.mod_eq_of_lt
        omega
      have hmodQ : (Q - b) % Q = Q - b := by
        apply Nat.mod_eq_of_lt
        omega
      refine ⟨?_, ?_, ?_⟩
      · apply decide_eq_decide.mpr
        simp [hnrem, hG, hR, hS, hQ, hQne, hb]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmod2, hG, hR, hS, hQ, hQne, hb]
        try omega
      · apply decide_eq_decide.mpr
        simp [hnrem, hmodQ, hG, hR, hS, hQ, hQne, hb]
        try omega


private theorem neg_final_low3 (m H c : Nat) (hc : c < 8)
    (hH : H < 2 ^ (m + 1)) :
    ((2 ^ (m + 5) - (8 * H + c)) % 2 ^ (m + 5)) % 8 = (8 - c) % 8 := by
  let P := 2 ^ (m + 2)
  have hP : 2 ^ (m + 5) = 8 * P := by
    dsimp [P]
    rw [show m + 5 = (m + 2) + 3 by omega]
    rw [Nat.pow_add 2 (m + 2) 3]
    have h8 : (2 : Nat) ^ 3 = 8 := by decide
    rw [h8, Nat.mul_comm]
  have hHltP : H < P := by
    dsimp [P]
    have hpow : 2 ^ (m + 1) ≤ 2 ^ (m + 2) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m + 1 ≤ m + 2)
    omega
  have hCval : 8 * H + c < 8 * P := by omega
  by_cases hc0 : c = 0
  · subst c
    have hdiff : 8 * P - (8 * H + 0) = 8 * (P - H) := by omega
    rw [hP, hdiff, Nat.mul_mod_mul_left, Nat.mul_mod_right]
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
    have hlt : 8 * P - (8 * H + c) < 8 * P := by omega
    have hdiff : 8 * P - (8 * H + c) = 8 * (P - H - 1) + (8 - c) := by omega
    rw [hP, Nat.mod_eq_of_lt hlt, hdiff]
    rw [Nat.add_comm (8 * (P - H - 1)) (8 - c), Nat.add_mul_mod_self_left]

private theorem farManYFinal_getLsbD_subtract (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = true)
    (c : Nat) (hc : c = FAddV3.farPosC f s.manYActual s.expDiff.toNat) :
    (FAddV8.farManYFinal f s).getLsbD 2 = decide (4 ≤ (8 - c) % 8) ∧
    (FAddV8.farManYFinal f s).getLsbD 1 = decide (2 ≤ ((8 - c) % 8) % 4) ∧
    (FAddV8.farManYFinal f s).getLsbD 0 = decide (1 ≤ ((8 - c) % 8) % 2) := by
  have hH : s.manYActual.toNat / 2 ^ s.expDiff.toNat < 2 ^ (f.mBits + 1) := by
    have hYlt := s.manYActual.isLt
    have hle := Nat.div_le_self s.manYActual.toNat (2 ^ s.expDiff.toNat)
    omega
  have hc_lt : c < 8 := by
    rw [hc]
    exact farPosC_lt_eight f s.manYActual s.expDiff.toNat
  have hF_low : (FAddV8.farManYFinal f s).toNat % 8 = (8 - c) % 8 := by
    rw [FAddV8.farManYFinal_toNat]
    rw [ite_eq_left hsub]
    rw [FAddV8.farManYCat_toNat_eq_C]
    rw [← hc]
    exact neg_final_low3 f.mBits (s.manYActual.toNat / 2 ^ s.expDiff.toNat) c hc_lt hH
  refine ⟨?_, ?_, ?_⟩
  · rw [getLsbD_eq_decide_mod]
    rw [show (2 : Nat) ^ 2 = 4 by decide, show (2 : Nat) ^ (2 + 1) = 8 by decide]
    rw [hF_low]
  · rw [getLsbD_eq_decide_mod]
    rw [show (2 : Nat) ^ 1 = 2 by decide, show (2 : Nat) ^ (1 + 1) = 4 by decide]
    rw [← Nat.mod_mod_of_dvd (FAddV8.farManYFinal f s).toNat (by decide : 4 ∣ 8)]
    rw [hF_low]
  · rw [getLsbD_eq_decide_mod]
    rw [show (2 : Nat) ^ 0 = 1 by decide, show (2 : Nat) ^ (0 + 1) = 2 by decide]
    rw [← Nat.mod_mod_of_dvd (FAddV8.farManYFinal f s).toNat (by decide : 2 ∣ 8)]
    rw [hF_low]

private theorem neg_emod_toNat_mod (Y d : Nat) :
    ((-(Y : Int)) % ((2 ^ d : Nat) : Int)).toNat =
      (2 ^ d - Y % 2 ^ d) % 2 ^ d := by
  let P := 2 ^ d
  let q := Y / P
  let R := Y % P
  have hPpos : 0 < P := Nat.two_pow_pos d
  have hRle : R ≤ P := Nat.le_of_lt (Nat.mod_lt _ hPpos)
  have hYdecomp : (Y : Int) = (P : Int) * (q : Int) + (R : Int) := by
    have h := Nat.div_add_mod Y P
    have hcast : ((P : Int) * (q : Int) + (R : Int)) = (Y : Int) := by
      exact_mod_cast h
    exact hcast.symm
  have hdiff : (-(Y : Int)) - (-(R : Int)) = (P : Int) * (-(q : Int)) := by
    rw [hYdecomp]
    rw [Int.neg_add]
    rw [Int.add_sub_cancel]
    rw [Int.mul_neg]
  have hmod0 : ((-(Y : Int)) - (-(R : Int))) % (P : Int) = 0 := by
    rw [hdiff]
    exact Int.mul_emod_right (P : Int) (-(q : Int))
  have heq : (-(Y : Int)) % (P : Int) = (-(R : Int)) % (P : Int) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hmod0
  rw [heq]
  have h := neg_emod_toNat R P hRle
  simpa [P, R] using h

theorem FAddV3.remOf_manYSigned_true_v8 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) :
    FAddV3.remOf (FAddV3.manYSigned f Y true) d =
      (2 ^ d - Y.toNat % 2 ^ d) % 2 ^ d := by
  have htoInt : (FAddV3.manYSigned f Y true).toInt = -(Y.toNat : Int) := by
    unfold FAddV3.manYSigned
    simpa using FAddV3.manYSigned_toInt f Y true
  unfold FAddV3.remOf
  rw [htoInt]
  exact neg_emod_toNat_mod Y.toNat d

private theorem mul_if_bool (k : Nat) (b : Bool) :
    k * (if b then 1 else 0) = (if b then k else 0) := by
  cases b <;> simp

private theorem mul_ite (k : Nat) (P : Prop) [Decidable P] :
    k * (if P then 1 else 0) = (if P then k else 0) := by
  by_cases h : P <;> simp [h]

private theorem two_comp_summary (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) (hd : 2 ≤ d) :
    decide (2 ^ (d - 1) ≤ (2 ^ d - Y.toNat % 2 ^ d) % 2 ^ d) =
      decide (4 ≤ (8 - FAddV3.farPosC f Y d) % 8) ∧
    decide (2 ^ (d - 2) ≤ ((2 ^ d - Y.toNat % 2 ^ d) % 2 ^ d) % 2 ^ (d - 1)) =
      decide (2 ≤ ((8 - FAddV3.farPosC f Y d) % 8) % 4) ∧
    decide (((2 ^ d - Y.toNat % 2 ^ d) % 2 ^ d) % 2 ^ (d - 2) ≠ 0) =
      decide (1 ≤ ((8 - FAddV3.farPosC f Y d) % 8) % 2) := by
  let Q := 2 ^ (d - 2)
  let rem := Y.toNat % 2 ^ d
  have hQpos : 0 < Q := Nat.two_pow_pos _
  have h2Q : 2 ^ (d - 1) = 2 * Q := by
    dsimp [Q]
    rw [show d - 1 = (d - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h4Q : 2 ^ d = 4 * Q := by
    have hpow : 2 ^ d = 2 ^ 2 * 2 ^ (d - 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow]
  have hremlt : rem < 4 * Q := by
    dsimp [rem]
    rw [← h4Q]
    exact Nat.mod_lt _ (Nat.two_pow_pos d)
  let q := rem / Q
  let b := rem % Q
  have hq : q < 4 := by
    dsimp [q]
    rw [Nat.div_lt_iff_lt_mul hQpos]
    exact hremlt
  have hb : b < Q := Nat.mod_lt _ hQpos
  have hdecomp : rem = Q * q + b := by
    dsimp [q, b]
    exact (Nat.div_add_mod rem Q).symm
  have hsum := two_comp_summary_qb Q q b hQpos hq hb
  dsimp only at hsum
  rw [← hdecomp] at hsum
  rw [← h2Q, ← h4Q] at hsum
  dsimp [Q, rem] at hsum
  have hfarPosC : FAddV3.farPosC f Y d =
      (if decide (2 ^ (d - 1) ≤ Y.toNat % 2 ^ d) then 4 else 0) +
        (if decide (2 ^ (d - 2) ≤ (Y.toNat % 2 ^ d) % 2 ^ (d - 1)) then 2 else 0) +
          (if decide ((Y.toNat % 2 ^ d) % 2 ^ (d - 2) ≠ 0) then 1 else 0) := by
    unfold FAddV3.farPosC
    rw [FAddV3.farGuardBit_pos_ge2 f Y d (by omega),
      FAddV3.farRoundBit_pos_ge2 f Y d (by omega),
      FAddV3.farStickyBit_pos_ge2 f Y d (by omega)]
    rw [mul_if_bool 4, mul_if_bool 2]
  rw [hfarPosC]
  exact hsum

private theorem FAddV8.farGuardBit_subtract_value (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = true) :
    FAddV8.farGuardBit f s =
      decide (4 ≤ (8 - FAddV3.farPosC f s.manYActual s.expDiff.toNat) % 8) := by
  simp only [FAddV8.farGuardBit]
  exact (farManYFinal_getLsbD_subtract f s hsub
    (FAddV3.farPosC f s.manYActual s.expDiff.toNat) rfl).1

private theorem FAddV8.farRoundBit_subtract_value (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = true) :
    FAddV8.farRoundBit f s =
      decide (2 ≤ ((8 - FAddV3.farPosC f s.manYActual s.expDiff.toNat) % 8) % 4) := by
  simp only [FAddV8.farRoundBit]
  exact (farManYFinal_getLsbD_subtract f s hsub
    (FAddV3.farPosC f s.manYActual s.expDiff.toNat) rfl).2.1

private theorem FAddV8.farStickyBit_subtract_value (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = true) :
    FAddV8.farStickyBit f s =
      decide (1 ≤ ((8 - FAddV3.farPosC f s.manYActual s.expDiff.toNat) % 8) % 2) := by
  simp only [FAddV8.farStickyBit]
  exact (farManYFinal_getLsbD_subtract f s hsub
    (FAddV3.farPosC f s.manYActual s.expDiff.toNat) rfl).2.2

private theorem FAddV3.neg_bits_ge2 (f : Format)
    (Y : BitVec (f.mBits + 1)) (d : Nat) (hd : 2 ≤ d) :
    FAddV3.farGuardBit f (FAddV3.manYSigned f Y true) d =
      decide (2 ^ (d - 1) ≤ (2 ^ d - Y.toNat % 2 ^ d) % 2 ^ d) ∧
    FAddV3.farRoundBit f (FAddV3.manYSigned f Y true) d =
      decide (2 ^ (d - 2) ≤ ((2 ^ d - Y.toNat % 2 ^ d) % 2 ^ d) % 2 ^ (d - 1)) ∧
    FAddV3.farStickyBit f (FAddV3.manYSigned f Y true) d =
      decide (((2 ^ d - Y.toNat % 2 ^ d) % 2 ^ d) % 2 ^ (d - 2) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [FAddV3.farGuardBit_eq f (FAddV3.manYSigned f Y true) (by omega : 1 ≤ d),
      FAddV3.remOf_manYSigned_true_v8]
  · rw [FAddV3.farRoundBit_eq f (FAddV3.manYSigned f Y true) hd,
      FAddV3.remOf_manYSigned_true_v8]
  · rw [FAddV3.farStickyBit_eq f (FAddV3.manYSigned f Y true) hd,
      FAddV3.remOf_manYSigned_true_v8]

theorem FAddV8.farBits_eq_of_subtract (f : Format) (s : FAddV8.Step1 f)
    (hsub : s.subtract = true) :
    FAddV8.farGuardBit f s =
      FAddV3.farGuardBit f (FAddV3.manYSigned f s.manYActual true) s.expDiff.toNat ∧
    FAddV8.farRoundBit f s =
      FAddV3.farRoundBit f (FAddV3.manYSigned f s.manYActual true) s.expDiff.toNat ∧
    FAddV8.farStickyBit f s =
      FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual true) s.expDiff.toNat := by
  rw [FAddV8.farGuardBit_subtract_value f s hsub,
      FAddV8.farRoundBit_subtract_value f s hsub,
      FAddV8.farStickyBit_subtract_value f s hsub]
  by_cases hd0 : s.expDiff.toNat = 0
  · rw [hd0]
    have hc0 : FAddV3.farPosC f s.manYActual 0 = 0 := by
      unfold FAddV3.farPosC
      simp [FAddV3.farGuardBit, FAddV3.farRoundBit, FAddV3.farStickyBit, Nat.mod_one]
    have hnegG0 : FAddV3.farGuardBit f (FAddV3.manYSigned f s.manYActual true) 0 = false := by
      simp [FAddV3.farGuardBit]
    have hnegR0 : FAddV3.farRoundBit f (FAddV3.manYSigned f s.manYActual true) 0 = false := by
      simp [FAddV3.farRoundBit]
    have hnegS0 : FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual true) 0 = false := by
      simp [FAddV3.farStickyBit, Nat.mod_one]
    rw [hnegG0, hnegR0, hnegS0]
    refine ⟨?_, ?_, ?_⟩
    · apply decide_eq_false
      rw [hc0]
      simp
    · apply decide_eq_false
      rw [hc0]
      simp
    · apply decide_eq_false
      rw [hc0]
      simp
  · by_cases hd1 : s.expDiff.toNat = 1
    · rw [hd1]
      have hc1 : FAddV3.farPosC f s.manYActual 1 =
          if s.manYActual.toNat % 2 = 1 then 4 else 0 := by
        unfold FAddV3.farPosC
        rw [FAddV3.farGuardBit_pos_v8, FAddV3.farRoundBit_pos_v8,
          FAddV3.farStickyBit_pos_v8]
        simp
        rw [mul_ite 4]
      have hnegG1 : FAddV3.farGuardBit f (FAddV3.manYSigned f s.manYActual true) 1 =
          decide (s.manYActual.toNat % 2 = 1) := by
        rw [FAddV3.farGuardBit_eq f (FAddV3.manYSigned f s.manYActual true) (by omega : 1 ≤ 1),
          FAddV3.remOf_manYSigned_true_v8]
        have hmod2 : s.manYActual.toNat % 2 < 2 := Nat.mod_lt _ (by omega : 0 < 2)
        by_cases h0 : s.manYActual.toNat % 2 = 0
        · simp [h0]
        · have h1 : s.manYActual.toNat % 2 = 1 := by omega
          simp [h1]
      have hnegR1 : FAddV3.farRoundBit f (FAddV3.manYSigned f s.manYActual true) 1 = false := by
        simp [FAddV3.farRoundBit]
      have hnegS1 : FAddV3.farStickyBit f (FAddV3.manYSigned f s.manYActual true) 1 = false := by
        simp [FAddV3.farStickyBit, Nat.mod_one]
      rw [hnegG1, hnegR1, hnegS1]
      refine ⟨?_, ?_, ?_⟩
      all_goals
        first
          | apply decide_eq_decide.mpr
          | apply decide_eq_false
      all_goals
        by_cases h0 : s.manYActual.toNat % 2 = 0
        · simp [hc1, h0]
        · have hmod2 : s.manYActual.toNat % 2 < 2 := Nat.mod_lt _ (by omega : 0 < 2)
          have h1 : s.manYActual.toNat % 2 = 1 := by omega
          simp [hc1, h1]
    · have hd2 : 2 ≤ s.expDiff.toNat := by omega
      obtain ⟨hGv3, hRv3, hSv3⟩ :=
        FAddV3.neg_bits_ge2 f s.manYActual s.expDiff.toNat hd2
      rw [hGv3, hRv3, hSv3]
      have hsum := two_comp_summary f s.manYActual s.expDiff.toNat hd2
      exact ⟨hsum.1.symm, hsum.2.1.symm, hsum.2.2.symm⟩

theorem FAddV8.far_fields_eq_of_step1_eq (f : Format) (s8 : FAddV8.Step1 f)
    (s6 : FAddV6.Step1 f) (rm : RoundingMode)
    (hSX : s8.signX = s6.signX)
    (hEX : s8.expXActual = s6.expXActual)
    (hMX : s8.manXActual = s6.manXActual)
    (hMY : s8.manYActual = s6.manYActual)
    (hD : s8.expDiff = s6.expDiff)
    (hSub : s8.subtract = s6.subtract)
    (hBoth : FAddV8.farBothSubnormal f s8 = FAddV6.farBothSubnormal f s6) :
    FAddV8.farResSign f s8 = FAddV6.farResSign f s6 ∧
      FAddV8.farResExp f s8 = FAddV6.farResExp f s6 ∧
      FAddV8.farResMan f s8 = FAddV6.farResMan f s6 ∧
      FAddV8.farRoundBitAfterShift f s8 = FAddV6.farRoundBitAfterShift f s6 ∧
      FAddV8.farStickyBitAfterShift f s8 = FAddV6.farStickyBitAfterShift f s6 ∧
      FAddV8.farResManFinal f s8 rm = FAddV6.farResManFinal f s6 rm ∧
      FAddV8.farExpAdj f s8 rm = FAddV6.farExpAdj f s6 rm := by
  have hSumV3 : FAddV8.farSum f s8 =
      FAddV3.farSum f s8.manXActual s8.manYActual s8.subtract s8.expDiff.toNat := by
    cases h : s8.subtract
    · rw [FAddV8.farSum_eq_of_not_subtract f s8 h]
    · rw [FAddV8.farSum_eq_of_subtract f s8 h]
  have hSum6 : FAddV3.farSum f s8.manXActual s8.manYActual s8.subtract s8.expDiff.toNat =
      FAddV6.farSum f s6 := by
    simp [FAddV3.farSum, FAddV6.farSum, FAddV6.farManXSigned, FAddV6.farManYAfterShift,
      hMX, hMY, hD, hSub]
  have hSum : FAddV8.farSum f s8 = FAddV6.farSum f s6 := hSumV3.trans hSum6
  have hGuardV3 : FAddV8.farGuardBit f s8 =
      FAddV3.farGuardBit f (FAddV3.manYSigned f s8.manYActual s8.subtract)
        s8.expDiff.toNat := by
    cases h : s8.subtract
    · rw [FAddV8.farGuardBit_eq_of_not_subtract f s8 h]
    · rw [(FAddV8.farBits_eq_of_subtract f s8 h).1]
  have hGuard6 : FAddV3.farGuardBit f
      (FAddV3.manYSigned f s8.manYActual s8.subtract) s8.expDiff.toNat =
      FAddV6.farGuardBit f s6 := by
    simp [FAddV6.farGuardBit, FAddV6.farManYSigned, hMY, hD, hSub]
  have hGuard : FAddV8.farGuardBit f s8 = FAddV6.farGuardBit f s6 :=
    hGuardV3.trans hGuard6
  have hRoundV3 : FAddV8.farRoundBit f s8 =
      FAddV3.farRoundBit f (FAddV3.manYSigned f s8.manYActual s8.subtract)
        s8.expDiff.toNat := by
    cases h : s8.subtract
    · rw [FAddV8.farRoundBit_eq_of_not_subtract f s8 h]
    · rw [(FAddV8.farBits_eq_of_subtract f s8 h).2.1]
  have hRound6 : FAddV3.farRoundBit f
      (FAddV3.manYSigned f s8.manYActual s8.subtract) s8.expDiff.toNat =
      FAddV6.farRoundBit f s6 := by
    simp [FAddV6.farRoundBit, FAddV6.farManYSigned, hMY, hD, hSub]
  have hRound : FAddV8.farRoundBit f s8 = FAddV6.farRoundBit f s6 :=
    hRoundV3.trans hRound6
  have hStickyV3 : FAddV8.farStickyBit f s8 =
      FAddV3.farStickyBit f (FAddV3.manYSigned f s8.manYActual s8.subtract)
        s8.expDiff.toNat := by
    cases h : s8.subtract
    · rw [FAddV8.farStickyBit_eq_of_not_subtract f s8 h]
    · rw [(FAddV8.farBits_eq_of_subtract f s8 h).2.2]
  have hSticky6 : FAddV3.farStickyBit f
      (FAddV3.manYSigned f s8.manYActual s8.subtract) s8.expDiff.toNat =
      FAddV6.farStickyBit f s6 := by
    simp [FAddV6.farStickyBit, FAddV6.farManYSigned, hMY, hD, hSub]
  have hSticky : FAddV8.farStickyBit f s8 = FAddV6.farStickyBit f s6 :=
    hStickyV3.trans hSticky6
  have hNormExp : FAddV8.farNormResExp f s8 = FAddV6.farNormResExp f s6 := by
    simp [FAddV8.farNormResExp, FAddV6.farNormResExp, hSum, hEX]
  have hNormMan : FAddV8.farNormResMan f s8 = FAddV6.farNormResMan f s6 := by
    simp [FAddV8.farNormResMan, FAddV6.farNormResMan, hSum, hGuard]
  have hNormRound : FAddV8.farNormRound f s8 = FAddV6.farNormRound f s6 := by
    simp [FAddV8.farNormRound, FAddV6.farNormRound, hSum, hGuard, hRound]
  have hNormSticky : FAddV8.farNormSticky f s8 = FAddV6.farNormSticky f s6 := by
    simp [FAddV8.farNormSticky, FAddV6.farNormSticky, hSum, hGuard, hRound, hSticky]
  have hSign : FAddV8.farResSign f s8 = FAddV6.farResSign f s6 := by
    simp [FAddV8.farResSign, FAddV6.farResSign, hSX]
  have hExp : FAddV8.farResExp f s8 = FAddV6.farResExp f s6 := by
    simp [FAddV8.farResExp, FAddV6.farResExp, hBoth, hSum, hNormExp]
  have hMan : FAddV8.farResMan f s8 = FAddV6.farResMan f s6 := by
    simp [FAddV8.farResMan, FAddV6.farResMan, hBoth, hSum, hNormMan]
  have hRoundAfter : FAddV8.farRoundBitAfterShift f s8 =
      FAddV6.farRoundBitAfterShift f s6 := by
    simp [FAddV8.farRoundBitAfterShift, FAddV6.farRoundBitAfterShift, hBoth, hNormRound]
  have hStickyAfter : FAddV8.farStickyBitAfterShift f s8 =
      FAddV6.farStickyBitAfterShift f s6 := by
    simp [FAddV8.farStickyBitAfterShift, FAddV6.farStickyBitAfterShift, hBoth, hNormSticky]
  have hInc : FAddV8.farIncrement f s8 rm = FAddV6.farIncrement f s6 rm := by
    simp [FAddV8.farIncrement, FAddV6.farIncrement, hSign, hRoundAfter,
      hStickyAfter, hMan]
  have hManPlus : FAddV8.farResManAfterPlus f s8 rm =
      FAddV6.farResManAfterPlus f s6 rm := by
    simp [FAddV8.farResManAfterPlus, FAddV6.farResManAfterPlus, hMan, hInc]
  have hCarry : FAddV8.farCarryAfterPlus f s8 rm =
      FAddV6.farCarryAfterPlus f s6 rm := by
    simp [FAddV8.farCarryAfterPlus, FAddV6.farCarryAfterPlus, hManPlus]
  have hManFinal : FAddV8.farResManFinal f s8 rm =
      FAddV6.farResManFinal f s6 rm := by
    simp [FAddV8.farResManFinal, FAddV6.farResManFinal, hManPlus, hCarry]
  have hExpAdj : FAddV8.farExpAdj f s8 rm = FAddV6.farExpAdj f s6 rm := by
    simp [FAddV8.farExpAdj, FAddV6.farExpAdj, hExp, hCarry]
  exact ⟨hSign, hExp, hMan, hRoundAfter, hStickyAfter, hManFinal, hExpAdj⟩

theorem FAddV8.step1_common_eq (f : Format) (a b : BitVec f.width) :
    let s8 := FAddV8.step1 f a b
    let s6 := FAddV6.step1 f a b
    s8.signA = s6.signA ∧ s8.signB = s6.signB ∧
      s8.expA = s6.expA ∧ s8.expB = s6.expB ∧
      s8.manA = s6.manA ∧ s8.manB = s6.manB ∧
      s8.isZeroA = s6.isZeroA ∧ s8.isZeroB = s6.isZeroB ∧
      s8.isInfA = s6.isInfA ∧ s8.isInfB = s6.isInfB ∧
      s8.isNaNA = s6.isNaNA ∧ s8.isNaNB = s6.isNaNB ∧
      s8.isSNaNA = s6.isSNaNA ∧ s8.isSNaNB = s6.isSNaNB ∧
      s8.isSubnormalA = s6.isSubnormalA ∧
      s8.isSubnormalB = s6.isSubnormalB ∧
      s8.signX = s6.signX ∧ s8.subtract = s6.subtract := by
  simpa [FAddV8.step1] using FAddV7.step1_common_eq f a b

theorem FAddV8.step1_nonzero_eq (f : Format) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    let s8 := FAddV8.step1 f a b
    let s6 := FAddV6.step1 f a b
    s8.expAActual = s6.expAActual ∧ s8.expBActual = s6.expBActual ∧
      s8.manAActual = s6.manAActual ∧ s8.manBActual = s6.manBActual ∧
      s8.expXActual = s6.expXActual ∧ s8.expYActual = s6.expYActual ∧
      s8.manXActual = s6.manXActual ∧ s8.manYActual = s6.manYActual ∧
      s8.expDiff = s6.expDiff ∧
      s8.isSubnormalOrZeroA = s6.isSubnormalA ∧
      s8.isSubnormalOrZeroB = s6.isSubnormalB := by
  simpa [FAddV8.step1] using FAddV7.step1_nonzero_eq f a b ha hb

theorem FAddV8.step3_fields_eq_of_finiteNonzero (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) (rm : RoundingMode) :
    let s8 := FAddV8.step1 f a b
    let s6 := FAddV6.step1 f a b
    let far8 := FAddV8.step2Far f s8 rm
    let far6 := FAddV6.step2Far f s6 rm
    let close8 := FAddV8.step2Close f s8 rm
    let close6 := FAddV6.step2Close f s6 rm
    let st8 := FAddV8.step3 f s8 far8 close8
    let st6 := FAddV6.step3 f s6 far6 close6
    st8.resSign = st6.resSign ∧
      st8.resManFinal = st6.resManFinal ∧
      st8.expAdj = st6.expAdj ∧
      st8.roundBitAfterShift = st6.roundBitAfterShift ∧
      st8.stickyBitAfterShift = st6.stickyBitAfterShift := by
  intro s8 s6 far8 far6 close8 close6 st8 st6
  have hc := FAddV8.step1_common_eq f a b
  dsimp only at hc
  obtain ⟨hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB,
    hNA, hNB, hSNa, hSNb, hSubA, hSubB, hSX, hSub⟩ := hc
  have hn := FAddV8.step1_nonzero_eq f a b ha hb
  dsimp only at hn
  obtain ⟨hEAA, hEBA, hMAA, hMBA, hEX, hEY, hMX, hMY, hD, hSOA, hSOB⟩ := hn
  have hSX7 : s8.signX = s6.signX := hSX
  have hSub7 : s8.subtract = s6.subtract := hSub
  have hEX7 : s8.expXActual = s6.expXActual := hEX
  have hEY7 : s8.expYActual = s6.expYActual := hEY
  have hMX7 : s8.manXActual = s6.manXActual := hMX
  have hMY7 : s8.manYActual = s6.manYActual := hMY
  have hD7 : s8.expDiff = s6.expDiff := hD
  have hSOA7 : s8.isSubnormalOrZeroA = s6.isSubnormalA := hSOA
  have hSOB7 : s8.isSubnormalOrZeroB = s6.isSubnormalB := hSOB
  have hBoth : FAddV8.farBothSubnormal f s8 = FAddV6.farBothSubnormal f s6 := by
    simp [FAddV8.farBothSubnormal, FAddV6.farBothSubnormal, hSOA7, hSOB7]
  have hFar := FAddV8.far_fields_eq_of_step1_eq f s8 s6 rm
    hSX7 hEX7 hMX7 hMY7 hD7 hSub7 hBoth
  obtain ⟨hFsign, hFexp, hFman, hFround, hFsticky, hFmanFinal, hFexpAdj⟩ := hFar
  have huse : (decide (2 ≤ s8.expDiff.toNat) || !s8.subtract) =
      (decide (2 ≤ s6.expDiff.toNat) || !s6.subtract) := by
    simp [hD7, hSub7]
  by_cases huf : (decide (2 ≤ s8.expDiff.toNat) || !s8.subtract) = true
  · have huf6 : (decide (2 ≤ s6.expDiff.toNat) || !s6.subtract) = true := by
      rw [← huse]
      exact huf
    simp [st8, st6, far8, far6, FAddV8.step3, FAddV6.step3,
      FAddV8.step2Far, FAddV6.step2Far, huf, huf6,
      hFsign, hFround, hFsticky, hFmanFinal, hFexpAdj]
  · have hF8 : (decide (2 ≤ s8.expDiff.toNat) || !s8.subtract) = false := by
      cases h : (decide (2 ≤ s8.expDiff.toNat) || !s8.subtract)
      · rfl
      · exact absurd h huf
    have hF6 : (decide (2 ≤ s6.expDiff.toNat) || !s6.subtract) = false := by
      rw [← huse]
      exact hF8
    have hLe : s8.expDiff.toNat < 2 := by
      by_cases hge : 2 ≤ s8.expDiff.toNat
      · exfalso
        have hdec : decide (2 ≤ s8.expDiff.toNat) = true := decide_eq_true hge
        have htrue : (decide (2 ≤ s8.expDiff.toNat) || !s8.subtract) = true := by
          simp [hdec]
        rw [hF8] at htrue
        cases htrue
      · omega
    have hSubT : s8.subtract = true := by
      cases h : s8.subtract
      · exfalso
        have htrue : (decide (2 ≤ s8.expDiff.toNat) || !s8.subtract) = true := by
          simp [h]
        rw [hF8] at htrue
        cases htrue
      · rfl
    have hClose := FAddV7.close_fields_eq_of_step1_eq f hf s8 s6 rm
      hSX7 hSub7 hMX7 hMY7 hEY7 hD7 hLe
    obtain ⟨hCsign, hCman, hCexp, hCround⟩ := hClose
    simp [st8, st6, close8, close6, FAddV8.step3, FAddV6.step3,
      FAddV8.step2Close, FAddV7.step2Close, FAddV6.step2Close, hF8, hF6,
      hCsign, hCman, hCexp, hCround]

private theorem FAddV8.finiteExp_add_eq (f : Format)
    (e : BitVec (f.eBits + 2)) :
    BitVec.setWidth f.eBits (e + BitVec.ofInt (f.eBits + 2) (f.bias : Int)) =
      e.extractLsb' 0 f.eBits + BitVec.ofNat f.eBits f.bias := by
  have hbias_lt : f.bias < 2 ^ f.eBits := by
    unfold Format.bias
    have hle : 2 ^ (f.eBits - 1) ≤ 2 ^ f.eBits :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.eBits - 1 ≤ f.eBits)
    have hpos : 0 < 2 ^ (f.eBits - 1) := Nat.two_pow_pos _
    omega
  have hbias_ltM : f.bias < 2 ^ (f.eBits + 2) := by
    have hle : 2 ^ f.eBits ≤ 2 ^ (f.eBits + 2) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.eBits ≤ f.eBits + 2)
    omega
  have hbiasMod : ((f.bias : Int) % ((2 ^ (f.eBits + 2) : Nat) : Int)).toNat = f.bias := by
    have hnonneg : 0 ≤ (f.bias : Int) := Int.natCast_nonneg _
    have hlt : (f.bias : Int) < ((2 ^ (f.eBits + 2) : Nat) : Int) := by
      exact_mod_cast hbias_ltM
    rw [Int.emod_eq_of_lt hnonneg hlt, Int.toNat_natCast]
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  rw [hbiasMod, Nat.shiftRight_zero, Nat.mod_eq_of_lt hbias_lt]
  rw [Nat.mod_mod_of_dvd (e.toNat + f.bias)
    (Nat.pow_dvd_pow 2 (by omega : f.eBits ≤ f.eBits + 2))]
  rw [Nat.add_mod, Nat.mod_eq_of_lt hbias_lt]

private theorem FAddV8.finite_fields_eq (f : Format)
    (st8 : FAddV8.Step3 f) (st6 : FAddV6.Step3 f) (rm : RoundingMode)
    (hSign : st8.resSign = st6.resSign)
    (hMan : st8.resManFinal = st6.resManFinal)
    (hExp : st8.expAdj = st6.expAdj)
    (hRound : st8.roundBitAfterShift = st6.roundBitAfterShift)
    (hSticky : st8.stickyBitAfterShift = st6.stickyBitAfterShift) :
    FAddV8.finiteExp f st8 rm = FAddV6.finiteExp f st6 rm ∧
    FAddV8.finiteMan f st8 rm = FAddV6.finiteMan f st6 rm ∧
    FAddV8.finiteFlags f st8 = FAddV6.finiteFlags f st6 := by
  have hOv : FAddV8.finiteOverflow f st8 = FAddV6.finiteOverflow f st6 := by
    simp [FAddV8.finiteOverflow, FAddV6.finiteOverflow, hExp]
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : FAddV8.finiteOverflow f st8 = true
    · have h6 : FAddV6.finiteOverflow f st6 = true := by rw [← hOv]; exact h
      simp [FAddV8.finiteExp, FAddV6.finiteExp, FAddV8.overflowExp,
        FAddV6.overflowExp, h, h6, hSign]
    · have h8 : FAddV8.finiteOverflow f st8 = false := by
        cases h' : FAddV8.finiteOverflow f st8
        · rfl
        · exact absurd h' h
      have h6 : FAddV6.finiteOverflow f st6 = false := by
        rw [← hOv]; exact h8
      simpa [FAddV8.finiteExp, FAddV6.finiteExp, h8, h6, hExp] using
        FAddV8.finiteExp_add_eq f st8.expAdj
  · by_cases h : FAddV8.finiteOverflow f st8 = true
    · have h6 : FAddV6.finiteOverflow f st6 = true := by rw [← hOv]; exact h
      simp [FAddV8.finiteMan, FAddV6.finiteMan, FAddV8.overflowMan,
        FAddV6.overflowMan, h, h6, hSign]
    · have h8 : FAddV8.finiteOverflow f st8 = false := by
        cases h' : FAddV8.finiteOverflow f st8
        · rfl
        · exact absurd h' h
      have h6 : FAddV6.finiteOverflow f st6 = false := by
        rw [← hOv]; exact h8
      simp [FAddV8.finiteMan, FAddV6.finiteMan, h8, h6, hMan]
  · simp [FAddV8.finiteFlags, FAddV6.finiteFlags, hOv, hRound, hSticky]

theorem FAddV8.step1_isNaNA (f : Format) (a b : BitVec f.width) :
    (FAddV8.step1 f a b).isNaNA = f.isNaN a := rfl

theorem FAddV8.step1_isNaNB (f : Format) (a b : BitVec f.width) :
    (FAddV8.step1 f a b).isNaNB = f.isNaN b := rfl

theorem FAddV8.step1_isInfA (f : Format) (a b : BitVec f.width) :
    (FAddV8.step1 f a b).isInfA = f.isInf a := rfl

theorem FAddV8.step1_isInfB (f : Format) (a b : BitVec f.width) :
    (FAddV8.step1 f a b).isInfB = f.isInf b := rfl

theorem FAddV8.step1_isZeroA (f : Format) (a b : BitVec f.width) :
    (FAddV8.step1 f a b).isZeroA = f.isZero a := rfl

theorem FAddV8.step1_isZeroB (f : Format) (a b : BitVec f.width) :
    (FAddV8.step1 f a b).isZeroB = f.isZero b := rfl

theorem FAddV8.step4_eq_of_common (f : Format)
    (s8 : FAddV8.Step1 f) (s6 : FAddV6.Step1 f)
    (st8 : FAddV8.Step3 f) (st6 : FAddV6.Step3 f) (rm : RoundingMode)
    (hSA : s8.signA = s6.signA) (hSB : s8.signB = s6.signB)
    (hEA : s8.expA = s6.expA) (hEB : s8.expB = s6.expB)
    (hMA : s8.manA = s6.manA) (hMB : s8.manB = s6.manB)
    (hZA : s8.isZeroA = s6.isZeroA) (hZB : s8.isZeroB = s6.isZeroB)
    (hIA : s8.isInfA = s6.isInfA) (hIB : s8.isInfB = s6.isInfB)
    (hNA : s8.isNaNA = s6.isNaNA) (hNB : s8.isNaNB = s6.isNaNB)
    (hSNa : s8.isSNaNA = s6.isSNaNA) (hSNb : s8.isSNaNB = s6.isSNaNB)
    (hStSign : st8.resSign = st6.resSign)
    (hStMan : st8.resManFinal = st6.resManFinal)
    (hStExp : st8.expAdj = st6.expAdj)
    (hStRound : st8.roundBitAfterShift = st6.roundBitAfterShift)
    (hStSticky : st8.stickyBitAfterShift = st6.stickyBitAfterShift) :
    FAddV8.step4 f s8 st8 rm = FAddV6.step4 f s6 st6 rm := by
  have hFin := FAddV8.finite_fields_eq f st8 st6 rm
    hStSign hStMan hStExp hStRound hStSticky
  obtain ⟨hFinExp, hFinMan, hFinFlags⟩ := hFin
  simp [FAddV8.step4, FAddV6.step4, FAddV8.finiteRes, FAddV6.finiteRes,
    hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb,
    hStSign, hFinExp, hFinMan, hFinFlags]

theorem FAddV8.special_condition_of_not_finiteNonzero (f : Format)
    (a b : BitVec f.width)
    (hnot : ¬ (f.isFiniteNonzero a ∧ f.isFiniteNonzero b)) :
    let s7 := FAddV8.step1 f a b
    ¬ ((s7.isNaNA || s7.isNaNB) = false ∧
        (s7.isInfA && s7.isInfB) = false ∧
        s7.isInfA = false ∧ s7.isInfB = false ∧
        (s7.isZeroA && s7.isZeroB) = false ∧
        s7.isZeroA = false ∧ s7.isZeroB = false) := by
  intro s7 h
  obtain ⟨hNaN, _, hInfA, hInfB, _, hZeroA, hZeroB⟩ := h
  have hNaN' : (f.isNaN a || f.isNaN b) = false := by
    simpa [s7, FAddV8.step1_isNaNA, FAddV8.step1_isNaNB] using hNaN
  have hNaF : f.isNaN a = false := by
    cases h : f.isNaN a <;> simp_all
  have hNbF : f.isNaN b = false := by
    cases h : f.isNaN b <;> simp_all
  have hIaF : f.isInf a = false := by
    simpa [s7, FAddV8.step1_isInfA] using hInfA
  have hIbF : f.isInf b = false := by
    simpa [s7, FAddV8.step1_isInfB] using hInfB
  have hZaF : f.isZero a = false := by
    simpa [s7, FAddV8.step1_isZeroA] using hZeroA
  have hZbF : f.isZero b = false := by
    simpa [s7, FAddV8.step1_isZeroB] using hZeroB
  exact hnot ⟨FAddV4.finiteNonzero_of_not_special f a hZaF hIaF hNaF,
    FAddV4.finiteNonzero_of_not_special f b hZbF hIbF hNbF⟩

theorem FAddV8.step4_eq_of_common_special (f : Format)
    (s7 : FAddV8.Step1 f) (s6 : FAddV6.Step1 f)
    (st7 : FAddV8.Step3 f) (st6 : FAddV6.Step3 f) (rm : RoundingMode)
    (hSA : s7.signA = s6.signA) (hSB : s7.signB = s6.signB)
    (hEA : s7.expA = s6.expA) (hEB : s7.expB = s6.expB)
    (hMA : s7.manA = s6.manA) (hMB : s7.manB = s6.manB)
    (hZA : s7.isZeroA = s6.isZeroA) (hZB : s7.isZeroB = s6.isZeroB)
    (hIA : s7.isInfA = s6.isInfA) (hIB : s7.isInfB = s6.isInfB)
    (hNA : s7.isNaNA = s6.isNaNA) (hNB : s7.isNaNB = s6.isNaNB)
    (hSNa : s7.isSNaNA = s6.isSNaNA) (hSNb : s7.isSNaNB = s6.isSNaNB)
    (hSpec : ¬ ((s7.isNaNA || s7.isNaNB) = false ∧
        (s7.isInfA && s7.isInfB) = false ∧
        s7.isInfA = false ∧ s7.isInfB = false ∧
        (s7.isZeroA && s7.isZeroB) = false ∧
        s7.isZeroA = false ∧ s7.isZeroB = false)) :
    FAddV8.step4 f s7 st7 rm = FAddV6.step4 f s6 st6 rm := by
  have hq1eq : (s7.isNaNA || s7.isNaNB) = (s6.isNaNA || s6.isNaNB) := by
    simp [hNA, hNB]
  have hq2eq : (s7.isInfA && s7.isInfB) = (s6.isInfA && s6.isInfB) := by
    simp [hIA, hIB]
  have hq5eq : (s7.isZeroA && s7.isZeroB) = (s6.isZeroA && s6.isZeroB) := by
    simp [hZA, hZB]
  by_cases h1t : (s7.isNaNA || s7.isNaNB) = true
  · have h1t6 : (s6.isNaNA || s6.isNaNB) = true := by rw [← hq1eq]; exact h1t
    simp [FAddV8.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1t, h1t6]
  · have h1f : (s7.isNaNA || s7.isNaNB) = false := by
      cases h : (s7.isNaNA || s7.isNaNB) <;> simp_all
    have h1f6 : (s6.isNaNA || s6.isNaNB) = false := by rw [← hq1eq]; exact h1f
    by_cases h2t : (s7.isInfA && s7.isInfB) = true
    · have h2t6 : (s6.isInfA && s6.isInfB) = true := by rw [← hq2eq]; exact h2t
      simp [FAddV8.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2t, h1f6, h2t6]
    · have h2f : (s7.isInfA && s7.isInfB) = false := by
        cases h : (s7.isInfA && s7.isInfB) <;> simp_all
      have h2f6 : (s6.isInfA && s6.isInfB) = false := by rw [← hq2eq]; exact h2f
      by_cases h3t : s7.isInfA = true
      · have h3t6 : s6.isInfA = true := by rw [← hIA]; exact h3t
        simp [FAddV8.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2f, h3t, h1f6, h2f6, h3t6]
      · have h3f : s7.isInfA = false := by
          cases h : s7.isInfA <;> simp_all
        have h3f6 : s6.isInfA = false := by rw [← hIA]; exact h3f
        by_cases h4t : s7.isInfB = true
        · have h4t6 : s6.isInfB = true := by rw [← hIB]; exact h4t
          simp [FAddV8.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2f, h3f, h4t, h1f6, h2f6, h3f6, h4t6]
        · have h4f : s7.isInfB = false := by
            cases h : s7.isInfB <;> simp_all
          have h4f6 : s6.isInfB = false := by rw [← hIB]; exact h4f
          by_cases h5t : (s7.isZeroA && s7.isZeroB) = true
          · have h5t6 : (s6.isZeroA && s6.isZeroB) = true := by rw [← hq5eq]; exact h5t
            simp [FAddV8.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2f, h3f, h4f, h5t, h1f6, h2f6, h3f6, h4f6, h5t6]
          · have h5f : (s7.isZeroA && s7.isZeroB) = false := by
              cases h : (s7.isZeroA && s7.isZeroB) <;> simp_all
            have h5f6 : (s6.isZeroA && s6.isZeroB) = false := by rw [← hq5eq]; exact h5f
            by_cases h6t : s7.isZeroA = true
            · have h6t6 : s6.isZeroA = true := by rw [← hZA]; exact h6t
              simp [FAddV8.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2f, h3f, h4f, h5f, h6t, h1f6, h2f6, h3f6, h4f6, h5f6, h6t6]
            · have h6f : s7.isZeroA = false := by
                cases h : s7.isZeroA <;> simp_all
              have h6f6 : s6.isZeroA = false := by rw [← hZA]; exact h6f
              by_cases h7t : s7.isZeroB = true
              · have h7t6 : s6.isZeroB = true := by rw [← hZB]; exact h7t
                simp [FAddV8.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2f, h3f, h4f, h5f, h6f, h7t, h1f6, h2f6, h3f6, h4f6, h5f6, h6f6, h7t6]
              · have h7f : s7.isZeroB = false := by
                  cases h : s7.isZeroB <;> simp_all
                have h7f6 : s6.isZeroB = false := by rw [← hZB]; exact h7f
                exfalso
                apply hSpec
                exact ⟨h1f, h2f, h3f, h4f, h5f, h6f, h7f⟩

theorem FAddV8_eq_FAddV6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FAddV8 f a b rm tm = FAddV6 f a b rm tm := by
  let s8 := FAddV8.step1 f a b
  let s6 := FAddV6.step1 f a b
  let far8 := FAddV8.step2Far f s8 rm
  let far6 := FAddV6.step2Far f s6 rm
  let close8 := FAddV8.step2Close f s8 rm
  let close6 := FAddV6.step2Close f s6 rm
  let st8 := FAddV8.step3 f s8 far8 close8
  let st6 := FAddV6.step3 f s6 far6 close6
  change FAddV8.step4 f s8 st8 rm = FAddV6.step4 f s6 st6 rm
  have hc := FAddV8.step1_common_eq f a b
  dsimp only at hc
  obtain ⟨hSA0, hSB0, hEA0, hEB0, hMA0, hMB0, hZA0, hZB0,
    hIA0, hIB0, hNA0, hNB0, hSNa0, hSNb0, hSubA0, hSubB0, hSX0, hSub0⟩ := hc
  by_cases hfin : f.isFiniteNonzero a ∧ f.isFiniteNonzero b
  · have hst := FAddV8.step3_fields_eq_of_finiteNonzero f hf a b hfin.1 hfin.2 rm
    dsimp only at hst
    obtain ⟨hStSign, hStMan, hStExp, hStRound, hStSticky⟩ := hst
    exact FAddV8.step4_eq_of_common f s8 s6 st8 st6 rm
      hSA0 hSB0 hEA0 hEB0 hMA0 hMB0 hZA0 hZB0 hIA0 hIB0 hNA0 hNB0
      hSNa0 hSNb0 hStSign hStMan hStExp hStRound hStSticky
  · have hSpec := FAddV8.special_condition_of_not_finiteNonzero f a b hfin
    exact FAddV8.step4_eq_of_common_special f s8 s6 st8 st6 rm
      hSA0 hSB0 hEA0 hEB0 hMA0 hMB0 hZA0 hZB0 hIA0 hIB0 hNA0 hNB0
      hSNa0 hSNb0 hSpec

theorem FAddV8_correct : FAddV8_correct_statement := by
  unfold FAddV8_correct_statement
  intro f hf a b rm tm
  have heq := FAddV8_eq_FAddV6 f hf a b rm tm
  have h6 := FAddV6_correct f hf a b rm tm
  rw [heq]
  rw [h6]
  simp [FAddV6.spec, FAddV7.spec, FAddV8.spec,
    FAddV6.specResult, FAddV6.specFlags, FAddV7.specResult, FAddV7.specFlags,
    FAddV8.specResult, FAddV8.specFlags]

end Fpu
