import Fpu.FAdd.Spec.FAddV10Spec
import Fpu.FAdd.Proof.FAddV9Proof

/-!
# FAddV10 correctness proof

FAddV10 keeps exponents biased end to end and computes overflow per
normalization case.  The mantissa datapaths are shared with V9.  The proof
relates the biased V10 exponents to the unbiased V9 exponents, then reuses the
V9 correctness theorem.
-/

namespace Fpu

set_option linter.unusedSimpArgs false

/-- Zero/subnormal exponent mapping subtracts the bias to give `eMin`. -/
private theorem ofNat_one_sub_bias_eq_ofInt_eMin (f : Format) (hf : f.Valid) :
    BitVec.ofNat f.eBits 1 - BitVec.ofNat f.eBits f.bias =
      BitVec.ofInt f.eBits f.eMin := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, ofNat_one_toInt f hf, ofNat_bias_toInt f hf,
    FAddV3.ofInt_eMin_toInt f hf]
  unfold Format.eMin
  have hb := bias_intCast f
  have hpow := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
  have hK := one_le_two_pow_int (f.eBits - 1)
  have hP2 : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
    have hNat : 2 ≤ 2 ^ (f.eBits - 1) := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
        (show 1 ≤ f.eBits - 1 by have h := hf.1; omega)
      simpa using h
    exact_mod_cast hNat
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ f.eBits)
  · rw [hb, hpow]; omega
  · rw [hb, hpow]; omega

/-- Mapping zero/subnormal exponent fields to `1` then subtracting the bias
recovers the unbiased actual exponent. -/
private theorem FAddV10.expFieldMapped_sub_bias (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) :
    FAddV10.expFieldMapped f e - BitVec.ofNat f.eBits f.bias =
      FAddV7.expActualOf f e := by
  unfold FAddV10.expFieldMapped FAddV7.expActualOf FAddV7.isSubnormalOrZeroField
  by_cases h : e.toNat = 0
  · simp [h]
    exact ofNat_one_sub_bias_eq_ofInt_eMin f hf
  · simp [h]

private theorem FAddV10.expFieldMapped_toNat (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) :
    (FAddV10.expFieldMapped f e).toNat = if e.toNat = 0 then 1 else e.toNat := by
  unfold FAddV10.expFieldMapped FAddV7.isSubnormalOrZeroField
  by_cases h : e.toNat = 0
  · simp [h]
    have hw := hf.1
    omega
  · simp [h]

private theorem FAddV10.expFieldMapped_mono (f : Format) (hf : f.Valid)
    {e1 e2 : BitVec f.eBits} (h : e1 ≤ e2) :
    FAddV10.expFieldMapped f e1 ≤ FAddV10.expFieldMapped f e2 := by
  rw [BitVec.le_def] at h ⊢
  rw [FAddV10.expFieldMapped_toNat f hf e1,
    FAddV10.expFieldMapped_toNat f hf e2]
  by_cases h1 : e1.toNat = 0
  · by_cases h2 : e2.toNat = 0
    · simp [h1, h2]
    · simp [h1, h2]
      omega
  · have h2 : e2.toNat ≠ 0 := by omega
    simp [h1, h2]
    exact h

private theorem FAddV10.expFieldMapped_max_eq (f : Format) (hf : f.Valid)
    (e1 e2 : BitVec f.eBits) :
    (if FAddV10.expFieldMapped f e1 < FAddV10.expFieldMapped f e2
     then FAddV10.expFieldMapped f e2 else FAddV10.expFieldMapped f e1)
      = FAddV10.expFieldMapped f (if e1 < e2 then e2 else e1) := by
  by_cases h : e1 < e2
  · rw [ite_eq_left h]
    have hle : FAddV10.expFieldMapped f e1 ≤ FAddV10.expFieldMapped f e2 := by
      apply FAddV10.expFieldMapped_mono f hf
      rw [BitVec.le_def]
      rw [BitVec.lt_def] at h
      omega
    by_cases hlt : FAddV10.expFieldMapped f e1 < FAddV10.expFieldMapped f e2
    · rw [ite_eq_left hlt]
    · have hm : FAddV10.expFieldMapped f e1 = FAddV10.expFieldMapped f e2 := by
        have hleN := (BitVec.le_def).mp hle
        have hltN : ¬ (FAddV10.expFieldMapped f e1).toNat <
            (FAddV10.expFieldMapped f e2).toNat := by
          intro hh
          exact hlt ((BitVec.lt_def).mpr hh)
        apply BitVec.eq_of_toNat_eq
        omega
      rw [ite_eq_right hlt, hm]
  · rw [ite_eq_right h]
    have hleRaw : e2 ≤ e1 := by
      rw [BitVec.le_def]
      rw [BitVec.lt_def] at h
      omega
    have hle : FAddV10.expFieldMapped f e2 ≤
        FAddV10.expFieldMapped f e1 :=
      FAddV10.expFieldMapped_mono f hf hleRaw
    have hnot : ¬ FAddV10.expFieldMapped f e1 <
        FAddV10.expFieldMapped f e2 := by
      intro hh
      have hhN := (BitVec.lt_def).mp hh
      have hleN := (BitVec.le_def).mp hle
      omega
    rw [ite_eq_right hnot]

private theorem FAddV10.expFieldMapped_min_eq (f : Format) (hf : f.Valid)
    (e1 e2 : BitVec f.eBits) :
    (if FAddV10.expFieldMapped f e1 < FAddV10.expFieldMapped f e2
     then FAddV10.expFieldMapped f e1 else FAddV10.expFieldMapped f e2)
      = FAddV10.expFieldMapped f (if e1 < e2 then e1 else e2) := by
  by_cases h : e1 < e2
  · rw [ite_eq_left h]
    have hle : FAddV10.expFieldMapped f e1 ≤ FAddV10.expFieldMapped f e2 := by
      apply FAddV10.expFieldMapped_mono f hf
      rw [BitVec.le_def]
      rw [BitVec.lt_def] at h
      omega
    by_cases hlt : FAddV10.expFieldMapped f e1 < FAddV10.expFieldMapped f e2
    · rw [ite_eq_left hlt]
    · have hm : FAddV10.expFieldMapped f e1 = FAddV10.expFieldMapped f e2 := by
        have hleN := (BitVec.le_def).mp hle
        have hltN : ¬ (FAddV10.expFieldMapped f e1).toNat <
            (FAddV10.expFieldMapped f e2).toNat := by
          intro hh
          exact hlt ((BitVec.lt_def).mpr hh)
        apply BitVec.eq_of_toNat_eq
        omega
      rw [ite_eq_right hlt, hm]
  · rw [ite_eq_right h]
    have hleRaw : e2 ≤ e1 := by
      rw [BitVec.le_def]
      rw [BitVec.lt_def] at h
      omega
    have hle : FAddV10.expFieldMapped f e2 ≤
        FAddV10.expFieldMapped f e1 :=
      FAddV10.expFieldMapped_mono f hf hleRaw
    have hnot : ¬ FAddV10.expFieldMapped f e1 <
        FAddV10.expFieldMapped f e2 := by
      intro hh
      have hhN := (BitVec.lt_def).mp hh
      have hleN := (BitVec.le_def).mp hle
      omega
    rw [ite_eq_right hnot]

private theorem FAddV9.step1_expXActual_eq (f : Format)
    (a b : BitVec f.width) :
    (FAddV9.step1 f a b).expXActual =
      FAddV7.expActualOf f
        (if f.expField a < f.expField b then f.expField b else f.expField a) := by
  unfold FAddV9.step1 FAddV8.step1 FAddV7.step1
  dsimp only
  by_cases h : f.expField a < f.expField b <;> simp [h]

private theorem FAddV9.step1_expYActual_eq (f : Format)
    (a b : BitVec f.width) :
    (FAddV9.step1 f a b).expYActual =
      FAddV7.expActualOf f
        (if f.expField a < f.expField b then f.expField a else f.expField b) := by
  unfold FAddV9.step1 FAddV8.step1 FAddV7.step1
  dsimp only
  by_cases h : f.expField a < f.expField b <;> simp [h]

private theorem FAddV10.step1_expXBiased_eq_mappedMax (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    (FAddV10.step1 f a b).expXBiased =
      FAddV10.expFieldMapped f
        (if f.expField a < f.expField b then f.expField b else f.expField a) := by
  unfold FAddV10.step1
  dsimp only
  rw [← FAddV10.expFieldMapped_max_eq f hf (f.expField a) (f.expField b)]
  by_cases h : FAddV10.expFieldMapped f (f.expField a) <
      FAddV10.expFieldMapped f (f.expField b) <;> simp [h]

private theorem FAddV10.step1_expYBiased_eq_mappedMin (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    (FAddV10.step1 f a b).expYBiased =
      FAddV10.expFieldMapped f
        (if f.expField a < f.expField b then f.expField a else f.expField b) := by
  unfold FAddV10.step1
  dsimp only
  rw [← FAddV10.expFieldMapped_min_eq f hf (f.expField a) (f.expField b)]
  by_cases h : FAddV10.expFieldMapped f (f.expField a) <
      FAddV10.expFieldMapped f (f.expField b) <;> simp [h]

private theorem FAddV10.toV9Step1_expXActual_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expXActual =
      (FAddV9.step1 f a b).expXActual := by
  change (FAddV10.step1 f a b).expXBiased -
      BitVec.ofNat f.eBits f.bias = _
  rw [FAddV10.step1_expXBiased_eq_mappedMax f hf a b,
    FAddV10.expFieldMapped_sub_bias f hf,
    FAddV9.step1_expXActual_eq]

theorem FAddV10.toV9Step1_expYActual_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expYActual =
      (FAddV9.step1 f a b).expYActual := by
  change (FAddV10.step1 f a b).expYBiased -
      BitVec.ofNat f.eBits f.bias = _
  rw [FAddV10.step1_expYBiased_eq_mappedMin f hf a b,
    FAddV10.expFieldMapped_sub_bias f hf,
    FAddV9.step1_expYActual_eq]

private theorem bitvec_sub_sub_sub_cancel {w : Nat} (a b c : BitVec w) :
    (a - c) - (b - c) = a - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg]
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg, BitVec.neg_neg]
  rw [BitVec.add_comm (-b) c]
  rw [← BitVec.add_assoc]
  rw [BitVec.add_assoc a (-c) c]
  rw [BitVec.add_left_neg c, BitVec.add_zero]

private theorem FAddV9.step1_expDiff_eq (f : Format) (a b : BitVec f.width) :
    (FAddV9.step1 f a b).expDiff =
      (FAddV9.step1 f a b).expXActual - (FAddV9.step1 f a b).expYActual := by
  unfold FAddV9.step1 FAddV8.step1 FAddV7.step1
  rfl

private theorem FAddV10.step1_expDiff_eq (f : Format) (a b : BitVec f.width) :
    (FAddV10.step1 f a b).expDiff =
      (FAddV10.step1 f a b).expXBiased - (FAddV10.step1 f a b).expYBiased := by
  unfold FAddV10.step1
  dsimp only
  by_cases h : FAddV10.expFieldMapped f (f.expField a) <
      FAddV10.expFieldMapped f (f.expField b) <;> simp [h]

theorem FAddV10.toV9Step1_expDiff_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expDiff =
      (FAddV9.step1 f a b).expDiff := by
  change (FAddV10.step1 f a b).expDiff = _
  rw [FAddV10.step1_expDiff_eq, FAddV9.step1_expDiff_eq,
    ← FAddV10.toV9Step1_expXActual_eq f hf a b,
    ← FAddV10.toV9Step1_expYActual_eq f hf a b]
  change (FAddV10.step1 f a b).expXBiased - (FAddV10.step1 f a b).expYBiased =
    ((FAddV10.step1 f a b).expXBiased - BitVec.ofNat f.eBits f.bias) -
      ((FAddV10.step1 f a b).expYBiased - BitVec.ofNat f.eBits f.bias)
  rw [bitvec_sub_sub_sub_cancel]

private theorem FAddV8.farSum_eq_of_zero_add (f : Format) (s : FAddV8.Step1 f)
    (hd : s.expDiff.toNat = 0) (hsub : s.subtract = false) :
    FAddV8.farSum f s =
      BitVec.zeroExtend (f.mBits + 2) s.manXActual +
        BitVec.zeroExtend (f.mBits + 2) s.manYActual := by
  rw [FAddV8.farSum_eq_of_not_subtract f s hsub]
  unfold FAddV3.farSum FAddV3.manYAfterShift FAddV3.manYSigned
  simp [hd]

private theorem FAddV8.farLow3_eq_zero_of_zero_add (f : Format) (s : FAddV8.Step1 f)
    (hd : s.expDiff.toNat = 0) (hsub : s.subtract = false) :
    FAddV9.low3 (FAddV8.farManYFinal f s) = 0 := by
  have hG : FAddV8.farGuardBit f s = false := by
    rw [FAddV8.farGuardBit_eq_of_not_subtract f s hsub, hd]
    simp [FAddV3.farGuardBit]
  have hR : FAddV8.farRoundBit f s = false := by
    rw [FAddV8.farRoundBit_eq_of_not_subtract f s hsub, hd]
    simp [FAddV3.farRoundBit]
  have hS : FAddV8.farStickyBit f s = false := by
    rw [FAddV8.farStickyBit_eq_of_not_subtract f s hsub, hd]
    simp [FAddV3.farStickyBit, Nat.mod_one]
  unfold FAddV9.low3
  change (if FAddV8.farGuardBit f s then 4 else 0) +
      (if FAddV8.farRoundBit f s then 2 else 0) +
      (if FAddV8.farStickyBit f s then 1 else 0) = 0
  simp [hG, hR, hS]

private theorem FAddV9.adderResult_eq_of_zero_add_swap (f : Format)
    (s s' : FAddV9.Step1 f)
    (hs : s.expDiff = s'.expDiff) (hd : s.expDiff.toNat = 0)
    (hsub : s.subtract = false) (hsub' : s'.subtract = false)
    (hmx : s.manXActual = s'.manYActual) (hmy : s.manYActual = s'.manXActual) :
    FAddV9.adderResult f s = FAddV9.adderResult f s' := by
  have hd' : s'.expDiff.toNat = 0 := by rw [← hs]; exact hd
  have hsum : FAddV8.farSum f s = FAddV8.farSum f s' := by
    rw [FAddV8.farSum_eq_of_zero_add f s hd hsub,
      FAddV8.farSum_eq_of_zero_add f s' hd' hsub', hmx, hmy, BitVec.add_comm]
  have hlowS := FAddV8.farLow3_eq_zero_of_zero_add f s hd hsub
  have hlowS' := FAddV8.farLow3_eq_zero_of_zero_add f s' hd' hsub'
  apply BitVec.toNat_inj.mp
  rw [FAddV9.adderResult_toNat, FAddV9.adderResult_toNat, hsum, hlowS, hlowS']


private theorem FAddV9.case1_eq_of_adderResult_eq (f : Format)
    (s s' : FAddV9.Step1 f)
    (hA : FAddV9.adderResult f s = FAddV9.adderResult f s') :
    FAddV9.case1 f s = FAddV9.case1 f s' := by
  unfold FAddV9.case1
  rw [hA]

private theorem FAddV9.case2_eq_of_adderResult_eq (f : Format)
    (s s' : FAddV9.Step1 f)
    (hA : FAddV9.adderResult f s = FAddV9.adderResult f s') :
    FAddV9.case2 f s = FAddV9.case2 f s' := by
  unfold FAddV9.case2
  rw [hA]

private theorem FAddV9.case3_eq_of_adderResult_eq (f : Format)
    (s s' : FAddV9.Step1 f)
    (hA : FAddV9.adderResult f s = FAddV9.adderResult f s') :
    FAddV9.case3 f s = FAddV9.case3 f s' := by
  unfold FAddV9.case3
  rw [hA]

private theorem FAddV9.case1Man_eq_of_adderResult_eq (f : Format)
    (s s' : FAddV9.Step1 f)
    (hA : FAddV9.adderResult f s = FAddV9.adderResult f s') :
    FAddV9.case1Man f s = FAddV9.case1Man f s' := by
  unfold FAddV9.case1Man
  rw [hA]

private theorem FAddV9.case2Man_eq_of_adderResult_eq (f : Format)
    (s s' : FAddV9.Step1 f)
    (hA : FAddV9.adderResult f s = FAddV9.adderResult f s') :
    FAddV9.case2Man f s = FAddV9.case2Man f s' := by
  unfold FAddV9.case2Man
  rw [hA]

private theorem FAddV9.case3Man_eq_of_adderResult_eq (f : Format)
    (s s' : FAddV9.Step1 f)
    (hA : FAddV9.adderResult f s = FAddV9.adderResult f s') :
    FAddV9.case3Man f s = FAddV9.case3Man f s' := by
  unfold FAddV9.case3Man
  rw [hA]

private theorem FAddV9.roundCase_eq_of_signX_eq (f : Format)
    (s s' : FAddV9.Step1 f) (rm : RoundingMode)
    (man : BitVec (f.mBits + 4)) (baseExp : BitVec (f.eBits + 2))
    (hs : s.signX = s'.signX) :
    FAddV9.roundCase f s rm man baseExp =
      FAddV9.roundCase f s' rm man baseExp := by
  unfold FAddV9.roundCase
  rw [hs]

private theorem FAddV9.expXWide_eq_of_expXActual_eq (f : Format)
    (s s' : FAddV9.Step1 f) (h : s.expXActual = s'.expXActual) :
    FAddV9.expXWide f s = FAddV9.expXWide f s' := by
  unfold FAddV9.expXWide
  rw [h]

private theorem FAddV9.expBaseCase3_eq_of_expXActual_eq (f : Format)
    (s s' : FAddV9.Step1 f) (h : s.expXActual = s'.expXActual) :
    FAddV9.expBaseCase3 f s = FAddV9.expBaseCase3 f s' := by
  unfold FAddV9.expBaseCase3
  rw [h]

private theorem FAddV8.farBothSubnormal_eq_of_flags (f : Format)
    (s s' : FAddV9.Step1 f)
    (hA : s.isSubnormalOrZeroA = s'.isSubnormalOrZeroA)
    (hB : s.isSubnormalOrZeroB = s'.isSubnormalOrZeroB) :
    FAddV8.farBothSubnormal f s = FAddV8.farBothSubnormal f s' := by
  unfold FAddV8.farBothSubnormal
  rw [hA, hB]

private theorem ite_bool_congr {α : Type} (b b' : Bool) (h : b = b')
    (x x' y y' : α) (hx : x = x') (hy : y = y') :
    (if b then x else y) = (if b' then x' else y') := by
  cases b <;> cases b' <;> simp_all

private theorem ite3_bool_congr {α : Type} (b1 b1' b2 b2' : Bool)
    (h1 : b1 = b1') (h2 : b2 = b2')
    (x1 x1' x2 x2' x3 x3' : α)
    (hx1 : x1 = x1') (hx2 : x2 = x2') (hx3 : x3 = x3') :
    (if b1 then x1 else if b2 then x2 else x3) =
      (if b1' then x1' else if b2' then x2' else x3') := by
  by_cases hb1 : b1 = true
  · have hb1' : b1' = true := by rw [← h1]; exact hb1
    simp [hb1, hb1', hx1]
  · have hb1f : b1 = false := by cases b1 <;> simp_all
    have hb1f' : b1' = false := by rw [← h1]; exact hb1f
    by_cases hb2 : b2 = true
    · have hb2' : b2' = true := by rw [← h2]; exact hb2
      simp [hb1f, hb1f', hb2, hb2', hx2]
    · have hb2f : b2 = false := by cases b2 <;> simp_all
      have hb2f' : b2' = false := by rw [← h2]; exact hb2f
      simp [hb1f, hb1f', hb2f, hb2f', hx3]

private theorem FAddV9.step2Far_eq_of_zero_add_swap (f : Format)
    (s s' : FAddV9.Step1 f) (rm : RoundingMode)
    (hs : s.expDiff = s'.expDiff) (hd : s.expDiff.toNat = 0)
    (hsub : s.subtract = false) (hsub' : s'.subtract = false)
    (hsign : s.signX = s'.signX)
    (hmx : s.manXActual = s'.manYActual) (hmy : s.manYActual = s'.manXActual)
    (hexp : s.expXActual = s'.expXActual)
    (hSubA : s.isSubnormalOrZeroA = s'.isSubnormalOrZeroA)
    (hSubB : s.isSubnormalOrZeroB = s'.isSubnormalOrZeroB) :
    FAddV9.step2Far f s rm = FAddV9.step2Far f s' rm := by
  have hA := FAddV9.adderResult_eq_of_zero_add_swap f s s' hs hd hsub hsub' hmx hmy
  have hCase1 := FAddV9.case1_eq_of_adderResult_eq f s s' hA
  have hCase2 := FAddV9.case2_eq_of_adderResult_eq f s s' hA
  have hMan1 := FAddV9.case1Man_eq_of_adderResult_eq f s s' hA
  have hMan2 := FAddV9.case2Man_eq_of_adderResult_eq f s s' hA
  have hMan3 := FAddV9.case3Man_eq_of_adderResult_eq f s s' hA
  have hExpX := FAddV9.expXWide_eq_of_expXActual_eq f s s' hexp
  have hExp3 := FAddV9.expBaseCase3_eq_of_expXActual_eq f s s' hexp
  have hBoth := FAddV8.farBothSubnormal_eq_of_flags f s s' hSubA hSubB
  have hC1 :
      FAddV9.roundCase f s rm (FAddV9.case1Man f s)
          (FAddV9.expXWide f s + BitVec.ofNat (f.eBits + 2) 1) =
        FAddV9.roundCase f s' rm (FAddV9.case1Man f s')
          (FAddV9.expXWide f s' + BitVec.ofNat (f.eBits + 2) 1) := by
    rw [hMan1, hExpX]
    exact FAddV9.roundCase_eq_of_signX_eq f s s' rm (FAddV9.case1Man f s')
      (FAddV9.expXWide f s' + BitVec.ofNat (f.eBits + 2) 1) hsign
  have hC2 :
      FAddV9.roundCase f s rm (FAddV9.case2Man f s) (FAddV9.expXWide f s) =
        FAddV9.roundCase f s' rm (FAddV9.case2Man f s') (FAddV9.expXWide f s') := by
    rw [hMan2, hExpX]
    exact FAddV9.roundCase_eq_of_signX_eq f s s' rm (FAddV9.case2Man f s')
      (FAddV9.expXWide f s') hsign
  have hC3 :
      FAddV9.roundCase f s rm (FAddV9.case3Man f s)
          (FAddV9.expBaseCase3 f s) =
        FAddV9.roundCase f s' rm (FAddV9.case3Man f s')
          (FAddV9.expBaseCase3 f s') := by
    rw [hMan3, hExp3]
    exact FAddV9.roundCase_eq_of_signX_eq f s s' rm (FAddV9.case3Man f s')
      (FAddV9.expBaseCase3 f s') hsign
  unfold FAddV9.step2Far
  dsimp only
  rw [FAddV9.Far.mk.injEq]
  refine ⟨hsign, ?_, ?_, ?_, ?_⟩
  · refine ite_bool_congr _ _ hBoth _ _ _ _ ?_ ?_
    · rw [hA]
    · refine ite3_bool_congr _ _ _ _ hCase1 hCase2 _ _ _ _ _ _ ?_ ?_ ?_
      · exact congrArg (fun t => t.1) hC1
      · exact congrArg (fun t => t.1) hC2
      · exact congrArg (fun t => t.1) hC3
  · refine ite_bool_congr _ _ hBoth _ _ _ _ ?_ ?_
    · exact congrArg (fun a : BitVec (f.mBits + 5) =>
        if a.getLsbD (f.mBits + 3) then
          BitVec.signExtend (f.eBits + 2) (BitVec.ofInt (f.eBits + 1) f.eMin)
        else
          BitVec.signExtend (f.eBits + 2)
            (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))) hA
    · refine ite3_bool_congr _ _ _ _ hCase1 hCase2 _ _ _ _ _ _ ?_ ?_ ?_
      · exact congrArg (fun t => t.2.1) hC1
      · exact congrArg (fun t => t.2.1) hC2
      · exact congrArg (fun t => t.2.1) hC3
  · refine ite_bool_congr _ _ hBoth _ _ _ _ rfl ?_
    refine ite3_bool_congr _ _ _ _ hCase1 hCase2 _ _ _ _ _ _ ?_ ?_ ?_
    · exact congrArg (fun t => t.2.2.1) hC1
    · exact congrArg (fun t => t.2.2.1) hC2
    · exact congrArg (fun t => t.2.2.1) hC3
  · refine ite_bool_congr _ _ hBoth _ _ _ _ rfl ?_
    refine ite3_bool_congr _ _ _ _ hCase1 hCase2 _ _ _ _ _ _ ?_ ?_ ?_
    · exact congrArg (fun t => t.2.2.2) hC1
    · exact congrArg (fun t => t.2.2.2) hC2
    · exact congrArg (fun t => t.2.2.2) hC3

private theorem FAddV10.zeroExtend_zeroExtend_eq {w v u : Nat} (x : BitVec w)
    (h1 : w ≤ v) :
    BitVec.zeroExtend u (BitVec.zeroExtend v x) = BitVec.zeroExtend u x := by
  apply BitVec.toNat_inj.mp
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx := x.isLt
  have hpow : 2 ^ w ≤ 2 ^ v :=
    Nat.pow_le_pow_right (by omega : 0 < 2) h1
  have hxv : x.toNat < 2 ^ v := by omega
  rw [Nat.mod_eq_of_lt hxv]

theorem FAddV10.zeroExtend_sub_toInt_eq {w v : Nat} (h : w < v)
    (x y : BitVec w) :
    ((BitVec.zeroExtend v x) - (BitVec.zeroExtend v y)).toInt =
      (x.toNat : Int) - (y.toNat : Int) := by
  rw [BitVec.toInt_sub, zeroExtend_toInt_of_lt h x, zeroExtend_toInt_of_lt h y]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ v)
  · have hx := x.isLt
    have hy := y.isLt
    have hX0 : (0 : Int) ≤ (x.toNat : Int) := Int.natCast_nonneg _
    have hXlt : (x.toNat : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast hx
    have hY0 : (0 : Int) ≤ (y.toNat : Int) := Int.natCast_nonneg _
    have hYlt : (y.toNat : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast hy
    have hNat : 2 ^ w * 2 ≤ 2 ^ v := by
      rw [show 2 ^ w * 2 = 2 ^ (w + 1) by rw [Nat.pow_succ]]
      exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : w + 1 ≤ v)
    have hpow : ((2 ^ w : Nat) : Int) * 2 ≤ ((2 ^ v : Nat) : Int) := by
      exact_mod_cast hNat
    omega
  · have hx := x.isLt
    have hy := y.isLt
    have hX0 : (0 : Int) ≤ (x.toNat : Int) := Int.natCast_nonneg _
    have hXlt : (x.toNat : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast hx
    have hY0 : (0 : Int) ≤ (y.toNat : Int) := Int.natCast_nonneg _
    have hYlt : (y.toNat : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast hy
    have hNat : 2 ^ w * 2 ≤ 2 ^ v := by
      rw [show 2 ^ w * 2 = 2 ^ (w + 1) by rw [Nat.pow_succ]]
      exact Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : w + 1 ≤ v)
    have hpow : ((2 ^ w : Nat) : Int) * 2 ≤ ((2 ^ v : Nat) : Int) := by
      exact_mod_cast hNat
    omega

private theorem FAddV10.closeManXSigned_eq_of_zero (f : Format) (s : FAddV7.Step1 f)
    (hd : s.expDiff.toNat = 0) :
    FAddV7.closeManXSigned f s =
      BitVec.zeroExtend (f.mBits + 4) s.manXActual := by
  unfold FAddV7.closeManXSigned FAddV7.closeShiftedManX
  have hzero : s.expDiff = BitVec.ofNat f.eBits 0 := by
    apply BitVec.toNat_inj.mp
    rw [hd, BitVec.toNat_ofNat]
    simp
  have hbit : s.expDiff.getLsbD 0 = false := by
    rw [hzero]
    simp
  simp [hbit]

private theorem FAddV10.closeManYSigned_toInt (f : Format) (s : FAddV7.Step1 f) :
    (FAddV7.closeManYSigned f s).toInt = (s.manYActual.toNat : Int) := by
  unfold FAddV7.closeManYSigned
  exact zeroExtend_toInt_of_lt (by omega : f.mBits + 1 < f.mBits + 4) s.manYActual

private theorem FAddV10.closeManXSigned_toInt_of_zero (f : Format)
    (s : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0) :
    (FAddV7.closeManXSigned f s).toInt = (s.manXActual.toNat : Int) := by
  rw [FAddV10.closeManXSigned_eq_of_zero f s hd]
  exact zeroExtend_toInt_of_lt (by omega : f.mBits + 1 < f.mBits + 4) s.manXActual

private theorem FAddV10.closeSum1_toInt_of_zero (f : Format)
    (s : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0) :
    (FAddV7.closeSum1 f s).toInt =
      (s.manXActual.toNat : Int) - (s.manYActual.toNat : Int) := by
  unfold FAddV7.closeSum1
  rw [FAddV10.closeManXSigned_eq_of_zero f s hd]
  unfold FAddV7.closeManYSigned
  exact FAddV10.zeroExtend_sub_toInt_eq (by omega : f.mBits + 1 < f.mBits + 4)
    s.manXActual s.manYActual

private theorem FAddV10.closeSum2_toInt_of_zero (f : Format)
    (s : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0) :
    (FAddV7.closeSum2 f s).toInt =
      (s.manYActual.toNat : Int) - (s.manXActual.toNat : Int) := by
  unfold FAddV7.closeSum2
  unfold FAddV7.closeManYSigned
  rw [FAddV10.closeManXSigned_eq_of_zero f s hd]
  exact FAddV10.zeroExtend_sub_toInt_eq (by omega : f.mBits + 1 < f.mBits + 4)
    s.manYActual s.manXActual

private theorem FAddV10.closeSumNegative_eq_decide (f : Format) (s : FAddV7.Step1 f) :
    FAddV7.closeSumNegative f s =
      decide ((FAddV7.closeSum1 f s).toInt < 0) := by
  unfold FAddV7.closeSumNegative
  have h := getLsbD_last_eq_decide_toInt_neg (f.mBits + 4) (by omega)
    (FAddV7.closeSum1 f s)
  simpa [show f.mBits + 4 - 1 = f.mBits + 3 by omega] using h

private theorem FAddV10.closeSumNegative_eq_decide_lt_of_zero (f : Format)
    (s : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0) :
    FAddV7.closeSumNegative f s =
      decide (s.manXActual.toNat < s.manYActual.toNat) := by
  rw [FAddV10.closeSumNegative_eq_decide,
    FAddV10.closeSum1_toInt_of_zero f s hd]
  apply decide_eq_decide.mpr
  constructor <;> intro h <;> omega

private theorem FAddV10.closeSum1_eq_sum2_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0)
    (hd' : s'.expDiff.toNat = 0)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual) :
    FAddV7.closeSum1 f s' = FAddV7.closeSum2 f s := by
  unfold FAddV7.closeSum1 FAddV7.closeSum2
  rw [FAddV10.closeManXSigned_eq_of_zero f s' hd',
    FAddV10.closeManXSigned_eq_of_zero f s hd]
  unfold FAddV7.closeManYSigned
  rw [hX, hY]

private theorem FAddV10.closeSum2_eq_sum1_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0)
    (hd' : s'.expDiff.toNat = 0)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual) :
    FAddV7.closeSum2 f s' = FAddV7.closeSum1 f s := by
  unfold FAddV7.closeSum1 FAddV7.closeSum2
  rw [FAddV10.closeManXSigned_eq_of_zero f s' hd',
    FAddV10.closeManXSigned_eq_of_zero f s hd]
  unfold FAddV7.closeManYSigned
  rw [hX, hY]

private theorem FAddV10.closeSumAbsolute_eq_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0)
    (hd' : s'.expDiff.toNat = 0)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual) :
    FAddV7.closeSumAbsolute f s = FAddV7.closeSumAbsolute f s' := by
  have hnegS := FAddV10.closeSumNegative_eq_decide_lt_of_zero f s hd
  have hnegS' := FAddV10.closeSumNegative_eq_decide_lt_of_zero f s' hd'
  have hnegS'lt : FAddV7.closeSumNegative f s' =
      decide (s.manYActual.toNat < s.manXActual.toNat) := by
    rw [hnegS', hX, hY]
  have hsum1' := FAddV10.closeSum1_eq_sum2_of_zero_swap f s s' hd hd' hX hY
  have hsum2' := FAddV10.closeSum2_eq_sum1_of_zero_swap f s s' hd hd' hX hY
  unfold FAddV7.closeSumAbsolute
  by_cases hlt : s.manXActual.toNat < s.manYActual.toNat
  · have hnegT : FAddV7.closeSumNegative f s = true := by
      rw [hnegS]; simp [hlt]
    have hnot : ¬ s.manYActual.toNat < s.manXActual.toNat := by omega
    have hnegF' : FAddV7.closeSumNegative f s' = false := by
      rw [hnegS'lt]; simp [hnot]
    rw [hnegT, hnegF']
    simp only [Bool.false_eq_true, ite_true, ite_false]
    rw [hsum1']
  · by_cases hgt : s.manYActual.toNat < s.manXActual.toNat
    · have hnegF : FAddV7.closeSumNegative f s = false := by
        rw [hnegS]; simp [hlt]
      have hnegT' : FAddV7.closeSumNegative f s' = true := by
        rw [hnegS'lt]; simp [hgt]
      rw [hnegF, hnegT']
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [hsum2']
    · have hEqNat : s.manXActual.toNat = s.manYActual.toNat := by omega
      have hManEq : s.manXActual = s.manYActual := by
        apply BitVec.toNat_inj.mp
        exact hEqNat
      have hnegFs : FAddV7.closeSumNegative f s = false := by
        rw [hnegS]; simp [hlt]
      have hnegFs' : FAddV7.closeSumNegative f s' = false := by
        rw [hnegS'lt]
        have hnot : ¬ s.manYActual.toNat < s.manXActual.toNat := by omega
        simp [hnot]
      rw [hnegFs, hnegFs']
      simp only [Bool.false_eq_true, ite_false]
      have hsumEq : FAddV7.closeSum1 f s = FAddV7.closeSum2 f s := by
        unfold FAddV7.closeSum1 FAddV7.closeSum2
        rw [FAddV10.closeManXSigned_eq_of_zero f s hd]
        unfold FAddV7.closeManYSigned
        rw [hManEq]
      rw [hsum1', ← hsumEq]

private theorem FAddV10.closeSumIsZero_eq_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0)
    (hd' : s'.expDiff.toNat = 0)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual) :
    FAddV7.closeSumIsZero f s = FAddV7.closeSumIsZero f s' := by
  have hAbs := FAddV10.closeSumAbsolute_eq_of_zero_swap f s s' hd hd' hX hY
  unfold FAddV7.closeSumIsZero
  rw [hAbs]

private theorem FAddV10.closeLeadingZeros_eq_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0)
    (hd' : s'.expDiff.toNat = 0)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual) :
    FAddV7.closeLeadingZeros f s = FAddV7.closeLeadingZeros f s' := by
  have hAbs := FAddV10.closeSumAbsolute_eq_of_zero_swap f s s' hd hd' hX hY
  unfold FAddV7.closeLeadingZeros
  rw [hAbs]

private theorem FAddV10.closeSumIsZero_true_of_man_eq (f : Format)
    (s : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0)
    (hEq : s.manXActual = s.manYActual) :
    FAddV7.closeSumIsZero f s = true := by
  have hsum1 : FAddV7.closeSum1 f s = 0#(f.mBits + 4) := by
    unfold FAddV7.closeSum1
    rw [FAddV10.closeManXSigned_eq_of_zero f s hd]
    unfold FAddV7.closeManYSigned
    rw [hEq]
    exact BitVec.sub_self _
  have hneg : FAddV7.closeSumNegative f s = false := by
    rw [FAddV10.closeSumNegative_eq_decide_lt_of_zero f s hd]
    have hto : s.manXActual.toNat = s.manYActual.toNat := congrArg BitVec.toNat hEq
    simp [hto]
  have hAbs : FAddV7.closeSumAbsolute f s = 0#(f.mBits + 2) := by
    unfold FAddV7.closeSumAbsolute
    rw [hneg, hsum1]
    simp
  unfold FAddV7.closeSumIsZero
  rw [hAbs]
  simp

private theorem FAddV10.closeExpNorm_eq_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0)
    (hd' : s'.expDiff.toNat = 0)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual)
    (hEY : s'.expYActual = s.expYActual) :
    FAddV7.closeExpNorm f s = FAddV7.closeExpNorm f s' := by
  have hLead := FAddV10.closeLeadingZeros_eq_of_zero_swap f s s' hd hd' hX hY
  unfold FAddV7.closeExpNorm
  rw [hLead, hEY]

private theorem FAddV10.closeOutputSubnormal_eq_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0)
    (hd' : s'.expDiff.toNat = 0)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual)
    (hEY : s'.expYActual = s.expYActual) :
    FAddV7.closeOutputSubnormal f s = FAddV7.closeOutputSubnormal f s' := by
  have hLead := FAddV10.closeLeadingZeros_eq_of_zero_swap f s s' hd hd' hX hY
  unfold FAddV7.closeOutputSubnormal
  rw [hLead, hEY]

private theorem FAddV10.closeTopOne_eq_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0)
    (hd' : s'.expDiff.toNat = 0)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual) :
    FAddV7.closeTopOne f s = FAddV7.closeTopOne f s' := by
  have hAbs := FAddV10.closeSumAbsolute_eq_of_zero_swap f s s' hd hd' hX hY
  unfold FAddV7.closeTopOne
  rw [hAbs]

private theorem FAddV10.closeResSign_eq_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f) (rm : RoundingMode)
    (hd : s.expDiff.toNat = 0) (hd' : s'.expDiff.toNat = 0)
    (hsub : s.subtract = true) (hsub' : s'.subtract = true)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual)
    (hSign : s'.signX = !s.signX) :
    FAddV7.closeResSign f s rm = FAddV7.closeResSign f s' rm := by
  have hnegS := FAddV10.closeSumNegative_eq_decide_lt_of_zero f s hd
  have hnegS' := FAddV10.closeSumNegative_eq_decide_lt_of_zero f s' hd'
  have hnegS'lt : FAddV7.closeSumNegative f s' =
      decide (s.manYActual.toNat < s.manXActual.toNat) := by
    rw [hnegS', hX, hY]
  have hZero := FAddV10.closeSumIsZero_eq_of_zero_swap f s s' hd hd' hX hY
  unfold FAddV7.closeResSign
  by_cases hlt : s.manXActual.toNat < s.manYActual.toNat
  · have hnegT : FAddV7.closeSumNegative f s = true := by
      rw [hnegS]; simp [hlt]
    have hnot : ¬ s.manYActual.toNat < s.manXActual.toNat := by omega
    have hnegF' : FAddV7.closeSumNegative f s' = false := by
      rw [hnegS'lt]; simp [hnot]
    refine ite_bool_congr _ _ hZero _ _ _ _ ?_ ?_
    · rw [hsub, hsub']
    · rw [hSign, hnegT, hnegF']
      cases s.signX <;> rfl
  · by_cases hgt : s.manYActual.toNat < s.manXActual.toNat
    · have hnegF : FAddV7.closeSumNegative f s = false := by
        rw [hnegS]; simp [hlt]
      have hnegT' : FAddV7.closeSumNegative f s' = true := by
        rw [hnegS'lt]; simp [hgt]
      refine ite_bool_congr _ _ hZero _ _ _ _ ?_ ?_
      · rw [hsub, hsub']
      · rw [hSign, hnegF, hnegT']
        cases s.signX <;> rfl
    · have hEqNat : s.manXActual.toNat = s.manYActual.toNat := by omega
      have hEq : s.manXActual = s.manYActual := by
        apply BitVec.toNat_inj.mp
        exact hEqNat
      have hEq' : s'.manXActual = s'.manYActual := by
        rw [hX, hY]
        exact hEq.symm
      have hZeroS : FAddV7.closeSumIsZero f s = true :=
        FAddV10.closeSumIsZero_true_of_man_eq f s hd hEq
      have hZeroS' : FAddV7.closeSumIsZero f s' = true :=
        FAddV10.closeSumIsZero_true_of_man_eq f s' hd' hEq'
      simp [hZeroS, hZeroS', hsub, hsub']

private theorem FAddV10.closeResMan_eq_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f) (rm : RoundingMode)
    (hd : s.expDiff.toNat = 0) (hd' : s'.expDiff.toNat = 0)
    (hsub : s.subtract = true) (hsub' : s'.subtract = true)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual)
    (hSign : s'.signX = !s.signX) (hEY : s'.expYActual = s.expYActual) :
    FAddV7.closeResMan f s rm = FAddV7.closeResMan f s' rm := by
  have hAbs := FAddV10.closeSumAbsolute_eq_of_zero_swap f s s' hd hd' hX hY
  have hZero := FAddV10.closeSumIsZero_eq_of_zero_swap f s s' hd hd' hX hY
  have hLead := FAddV10.closeLeadingZeros_eq_of_zero_swap f s s' hd hd' hX hY
  have hTop := FAddV10.closeTopOne_eq_of_zero_swap f s s' hd hd' hX hY
  have hOut := FAddV10.closeOutputSubnormal_eq_of_zero_swap f s s' hd hd' hX hY hEY
  have hResSign := FAddV10.closeResSign_eq_of_zero_swap f s s' rm hd hd' hsub hsub' hX hY hSign
  unfold FAddV7.closeResMan
  simp only [hAbs, hZero, hLead, hTop, hOut, hResSign, hEY]

private theorem FAddV10.closeResExp_eq_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f)
    (hd : s.expDiff.toNat = 0) (hd' : s'.expDiff.toNat = 0)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual)
    (hEY : s'.expYActual = s.expYActual) :
    FAddV7.closeResExp f s = FAddV7.closeResExp f s' := by
  have hZero := FAddV10.closeSumIsZero_eq_of_zero_swap f s s' hd hd' hX hY
  have hTop := FAddV10.closeTopOne_eq_of_zero_swap f s s' hd hd' hX hY
  have hOut := FAddV10.closeOutputSubnormal_eq_of_zero_swap f s s' hd hd' hX hY hEY
  have hNorm := FAddV10.closeExpNorm_eq_of_zero_swap f s s' hd hd' hX hY hEY
  unfold FAddV7.closeResExp
  simp only [hZero, hTop, hOut, hNorm, hEY]

private theorem FAddV10.closeRoundBit_eq_of_zero_swap (f : Format)
    (s s' : FAddV7.Step1 f)
    (hd : s.expDiff.toNat = 0) (hd' : s'.expDiff.toNat = 0)
    (hX : s'.manXActual = s.manYActual) (hY : s'.manYActual = s.manXActual) :
    FAddV7.closeRoundBitAfterShift f s = FAddV7.closeRoundBitAfterShift f s' := by
  have hAbs := FAddV10.closeSumAbsolute_eq_of_zero_swap f s s' hd hd' hX hY
  have hZero := FAddV10.closeSumIsZero_eq_of_zero_swap f s s' hd hd' hX hY
  have hTop := FAddV10.closeTopOne_eq_of_zero_swap f s s' hd hd' hX hY
  unfold FAddV7.closeRoundBitAfterShift
  simp only [hAbs, hZero, hTop]


private theorem FAddV10.mappedNatLtIff (a b : Nat)
    (h : ¬ (a = 0 ∧ b = 1)) :
    (if a = 0 then 1 else a) < (if b = 0 then 1 else b) ↔ a < b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [ha, hb]
  · have hb1 : b ≠ 1 := by
      intro hb1
      exact h ⟨ha, hb1⟩
    simp [ha, hb]
    omega
  · simp [ha, hb]
  · simp [ha, hb]

private theorem FAddV10.mapped_lt_iff (f : Format) (hf : f.Valid)
    (eA eB : BitVec f.eBits)
    (h : ¬ (eA.toNat = 0 ∧ eB.toNat = 1)) :
    FAddV10.expFieldMapped f eA < FAddV10.expFieldMapped f eB ↔ eA < eB := by
  rw [BitVec.lt_def, BitVec.lt_def,
    FAddV10.expFieldMapped_toNat f hf eA,
    FAddV10.expFieldMapped_toNat f hf eB]
  exact FAddV10.mappedNatLtIff eA.toNat eB.toNat h

private theorem FAddV10.ite_decide_iff {α : Type} (P Q : Prop)
    [Decidable P] [Decidable Q] (h : P ↔ Q) (x y : α) :
    (if decide P then x else y) = (if Q then x else y) := by
  by_cases hp : P
  · have hq : Q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

private theorem FAddV10.step1_signX_eq_of_not_swap (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (h : ¬ ((f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).signX =
      (FAddV9.step1 f a b).signX := by
  unfold FAddV10.toV9Step1 FAddV10.step1 FAddV9.step1 FAddV8.step1 FAddV7.step1
  dsimp only
  exact FAddV10.ite_decide_iff
    (FAddV10.expFieldMapped f (f.expField a) <
      FAddV10.expFieldMapped f (f.expField b))
    (f.expField a < f.expField b)
    (FAddV10.mapped_lt_iff f hf (f.expField a) (f.expField b) h)
    _ _

private theorem FAddV10.step1_manXActual_eq_of_not_swap (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (h : ¬ ((f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).manXActual =
      (FAddV9.step1 f a b).manXActual := by
  unfold FAddV10.toV9Step1 FAddV10.step1 FAddV9.step1 FAddV8.step1 FAddV7.step1
  dsimp only
  exact FAddV10.ite_decide_iff
    (FAddV10.expFieldMapped f (f.expField a) <
      FAddV10.expFieldMapped f (f.expField b))
    (f.expField a < f.expField b)
    (FAddV10.mapped_lt_iff f hf (f.expField a) (f.expField b) h)
    _ _

private theorem FAddV10.step1_manYActual_eq_of_not_swap (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (h : ¬ ((f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).manYActual =
      (FAddV9.step1 f a b).manYActual := by
  unfold FAddV10.toV9Step1 FAddV10.step1 FAddV9.step1 FAddV8.step1 FAddV7.step1
  dsimp only
  exact FAddV10.ite_decide_iff
    (FAddV10.expFieldMapped f (f.expField a) <
      FAddV10.expFieldMapped f (f.expField b))
    (f.expField a < f.expField b)
    (FAddV10.mapped_lt_iff f hf (f.expField a) (f.expField b) h)
    _ _

private theorem FAddV10.step1_swap_fields (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).manXActual =
      (FAddV9.step1 f a b).manYActual ∧
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).manYActual =
      (FAddV9.step1 f a b).manXActual ∧
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).signX =
      (FAddV9.step1 f a b).signA ∧
    (FAddV9.step1 f a b).signX = (FAddV9.step1 f a b).signB := by
  have hraw : f.expField a < f.expField b := by
    rw [BitVec.lt_def]
    have hA := hswap.1
    have hB := hswap.2
    omega
  have hmA : (FAddV10.expFieldMapped f (f.expField a)).toNat = 1 := by
    rw [FAddV10.expFieldMapped_toNat f hf (f.expField a), hswap.1]
    simp
  have hmB : (FAddV10.expFieldMapped f (f.expField b)).toNat = 1 := by
    rw [FAddV10.expFieldMapped_toNat f hf (f.expField b)]
    simp [hswap.2]
  have hnotm : ¬ FAddV10.expFieldMapped f (f.expField a) <
      FAddV10.expFieldMapped f (f.expField b) := by
    rw [BitVec.lt_def]
    omega
  unfold FAddV10.toV9Step1 FAddV10.step1 FAddV9.step1 FAddV8.step1 FAddV7.step1
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [decide_eq_false hnotm]
    simp [hraw]
  · rw [decide_eq_false hnotm]
    simp [hraw]
  · rw [decide_eq_false hnotm]
    simp [hraw]
  · simp [hraw]

private theorem FAddV10.expActualOf_toInt (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (he : e.toNat ≤ 2 ^ f.eBits - 2) :
    (FAddV7.expActualOf f e).toInt =
      if e.toNat = 0 then f.eMin else (e.toNat : Int) - (f.bias : Int) := by
  unfold FAddV7.expActualOf FAddV7.isSubnormalOrZeroField
  by_cases h : e.toNat = 0
  · have hcond : decide (e.toNat = 0) = true := by simp [h]
    rw [ite_eq_left hcond]
    rw [ite_eq_left h]
    exact FAddV3.ofInt_eMin_toInt f hf
  · have h1 : 1 ≤ e.toNat := by omega
    simp [h]
    simpa [Format.expActual] using expActual_toInt f hf e h1 he

private theorem FAddV10.expActualOf_bounds (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (he : e.toNat ≤ 2 ^ f.eBits - 2) :
    f.eMin ≤ (FAddV7.expActualOf f e).toInt ∧
      (FAddV7.expActualOf f e).toInt ≤ f.eMax := by
  rw [FAddV10.expActualOf_toInt f hf e he]
  have hb := bias_intCast f
  have hpow := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
  have hP2 : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
    have hNat : 2 ≤ 2 ^ (f.eBits - 1) := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
        (show 1 ≤ f.eBits - 1 by have h := hf.1; omega)
      simpa using h
    exact_mod_cast hNat
  by_cases h : e.toNat = 0
  · simp [h]
    unfold Format.eMin Format.eMax
    rw [hb]
    omega
  · simp [h]
    have h1 : 1 ≤ e.toNat := by omega
    have hpow2 : 2 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (by omega : 0 < 2)
        (show 1 ≤ f.eBits by have := hf.1; omega)
      simpa using h
    have hcast : ((2 ^ f.eBits - 2 : Nat) : Int) =
        ((2 ^ f.eBits : Nat) : Int) - 2 := Int.ofNat_sub hpow2
    have heI : (e.toNat : Int) ≤ ((2 ^ f.eBits : Nat) : Int) - 2 := by
      have h' : (e.toNat : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
        exact_mod_cast he
      rw [hcast] at h'
      exact h'
    unfold Format.eMin Format.eMax
    rw [hb]
    omega

private theorem FAddV10.ofNat_bias_toInt_wide (f : Format) (hf : f.Valid) :
    (BitVec.ofNat (f.eBits + 2) f.bias).toInt = (f.bias : Int) := by
  rw [BitVec.toInt_ofNat']
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
  · have hb := bias_intCast f
    have hpow := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
    have hP2 : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
      have hNat : 2 ≤ 2 ^ (f.eBits - 1) := by
        have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
          (show 1 ≤ f.eBits - 1 by have h := hf.1; omega)
        simpa using h
      exact_mod_cast hNat
    -- Need -2^(eBits+2) ≤ bias * 2.
    have hpowI : ((2 ^ (f.eBits + 2) : Nat) : Int) =
        4 * ((2 ^ f.eBits : Nat) : Int) := by
      have hNat : 2 ^ (f.eBits + 2) = 4 * 2 ^ f.eBits := by
        rw [show f.eBits + 2 = f.eBits + 2 by rfl, Nat.pow_add]
        have h4 : (2 : Nat) ^ 2 = 4 := by decide
        rw [h4, Nat.mul_comm]
      exact_mod_cast hNat
    rw [hb, hpowI, hpow]
    omega
  · have hb := bias_intCast f
    have hpow := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
    have hP2 : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
      have hNat : 2 ≤ 2 ^ (f.eBits - 1) := by
        have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
          (show 1 ≤ f.eBits - 1 by have h := hf.1; omega)
        simpa using h
      exact_mod_cast hNat
    have hpowI : ((2 ^ (f.eBits + 2) : Nat) : Int) =
        4 * ((2 ^ f.eBits : Nat) : Int) := by
      have hNat : 2 ^ (f.eBits + 2) = 4 * 2 ^ f.eBits := by
        rw [Nat.pow_add]
        have h4 : (2 : Nat) ^ 2 = 4 := by decide
        rw [h4, Nat.mul_comm]
      exact_mod_cast hNat
    rw [hb, hpowI, hpow]
    omega

private theorem FAddV10.zeroExtend_expFieldMapped_eq (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (he : e.toNat ≤ 2 ^ f.eBits - 2) :
    BitVec.zeroExtend (f.eBits + 2) (FAddV10.expFieldMapped f e) =
      BitVec.signExtend (f.eBits + 2) (FAddV7.expActualOf f e) +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  apply BitVec.eq_of_toInt_eq
  rw [zeroExtend_toInt_of_lt (by omega : f.eBits < f.eBits + 2), BitVec.toInt_add]
  have hA : (BitVec.signExtend (f.eBits + 2)
      (FAddV7.expActualOf f e)).toInt = (FAddV7.expActualOf f e).toInt :=
    toInt_signExtend_of_le (by have h := hf.1; omega : 1 ≤ f.eBits)
      (by omega : f.eBits ≤ f.eBits + 2) _
  rw [hA, FAddV10.ofNat_bias_toInt_wide f hf,
    FAddV10.expFieldMapped_toNat f hf e,
    FAddV10.expActualOf_toInt f hf e he]
  have hPge4 : (4 : Int) ≤ ((2 ^ (f.eBits + 2) : Nat) : Int) := by
    have hNat : 4 ≤ 2 ^ (f.eBits + 2) := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
        (show 2 ≤ f.eBits + 2 by omega)
      simpa using h
    exact_mod_cast hNat
  by_cases h0 : e.toNat = 0
  · simp [h0]
    have hsum : f.eMin + (f.bias : Int) = 1 := by
      unfold Format.eMin
      omega
    rw [hsum]
    symm
    apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
    · omega
    · omega
  · simp [h0]
    have hNat : 2 * e.toNat < 2 ^ (f.eBits + 2) := by
      have hx := e.isLt
      have h2 : 2 * e.toNat < 2 * 2 ^ f.eBits :=
        Nat.mul_lt_mul_of_pos_left hx (by omega : 0 < 2)
      have hpow : 2 * 2 ^ f.eBits ≤ 2 ^ (f.eBits + 2) := by
        have h1 : 2 * 2 ^ f.eBits = 2 ^ (f.eBits + 1) := by
          rw [Nat.pow_succ]
          omega
        rw [h1]
        exact Nat.pow_le_pow_right (by omega : 0 < 2)
          (by omega : f.eBits + 1 ≤ f.eBits + 2)
      omega
    have hleft : ((2 * e.toNat : Nat) : Int) = 2 * (e.toNat : Int) := by
      simp
    have hNatI : ((2 * e.toNat : Nat) : Int) <
        ((2 ^ (f.eBits + 2) : Nat) : Int) := by
      exact_mod_cast hNat
    rw [hleft] at hNatI
    have hPpos : (0 : Int) < ((2 ^ (f.eBits + 2) : Nat) : Int) := by
      exact_mod_cast Nat.two_pow_pos (f.eBits + 2)
    have hE0 : (0 : Int) ≤ (e.toNat : Int) := Int.natCast_nonneg _
    rw [Int.mul_comm 2 (e.toNat : Int)] at hNatI
    symm
    apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
    · omega
    · exact hNatI

private theorem FAddV10.expField_finite_bound (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    (f.expField x).toNat ≤ 2 ^ f.eBits - 2 := by
  have hlt := (f.expField x).isLt
  have hne : (f.expField x).toNat ≠ 2 ^ f.eBits - 1 := hx.1
  have hpow : 2 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2)
      (show 1 ≤ f.eBits by have := hf.1; omega)
    simpa using h
  omega

private theorem FAddV10.expFieldMax_bound (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (if f.expField a < f.expField b then f.expField b else f.expField a).toNat
      ≤ 2 ^ f.eBits - 2 := by
  have hA := FAddV10.expField_finite_bound f hf a ha
  have hB := FAddV10.expField_finite_bound f hf b hb
  by_cases h : f.expField a < f.expField b
  · rw [ite_eq_left h]
    exact hB
  · rw [ite_eq_right h]
    exact hA

private theorem FAddV10.expFieldMin_bound (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (if f.expField a < f.expField b then f.expField a else f.expField b).toNat
      ≤ 2 ^ f.eBits - 2 := by
  have hA := FAddV10.expField_finite_bound f hf a ha
  have hB := FAddV10.expField_finite_bound f hf b hb
  by_cases h : f.expField a < f.expField b
  · rw [ite_eq_left h]
    exact hA
  · rw [ite_eq_right h]
    exact hB

theorem FAddV10.expXWide_eq_v9_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FAddV10.expXWide f (FAddV10.step1 f a b) =
      FAddV9.expXWide f (FAddV9.step1 f a b) +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  unfold FAddV10.expXWide FAddV9.expXWide
  rw [FAddV10.step1_expXBiased_eq_mappedMax f hf a b,
    FAddV9.step1_expXActual_eq]
  exact FAddV10.zeroExtend_expFieldMapped_eq f hf
    (if f.expField a < f.expField b then f.expField b else f.expField a)
    (FAddV10.expFieldMax_bound f hf a b ha hb)

theorem FAddV10.expYWide_eq_v9_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    BitVec.zeroExtend (f.eBits + 2) (FAddV10.step1 f a b).expYBiased =
      BitVec.signExtend (f.eBits + 2) (FAddV9.step1 f a b).expYActual +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  rw [FAddV10.step1_expYBiased_eq_mappedMin f hf a b,
    FAddV9.step1_expYActual_eq]
  exact FAddV10.zeroExtend_expFieldMapped_eq f hf
    (if f.expField a < f.expField b then f.expField a else f.expField b)
    (FAddV10.expFieldMin_bound f hf a b ha hb)


private theorem FAddV10.bitvec_add_ofNat_zero {n : Nat} (x : BitVec n) :
    x + BitVec.ofNat n 0 = x := by
  change x + 0#n = x
  exact BitVec.add_zero x

private theorem FAddV10.bitvec_add_one_ne {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x + BitVec.ofNat w 1 ≠ x := by
  intro h
  have h1 : (x + BitVec.ofNat w 1) - x = x - x := by rw [h]
  rw [BitVec.add_comm x (BitVec.ofNat w 1)] at h1
  rw [BitVec.add_sub_cancel] at h1
  rw [BitVec.sub_self] at h1
  have hnat := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat] at hnat
  have hpow : 1 < 2 ^ w := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2)
      (show 1 ≤ w by omega)
    have h2 : (2 : Nat) ^ 1 = 2 := by decide
    rw [h2] at h
    omega
  have hmod : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt hpow
  rw [hmod] at hnat
  simp at hnat

private theorem FAddV10.decide_add_if_ne {w : Nat} (hw : 0 < w)
    (x : BitVec w) (c : Bool) :
    decide ((x + BitVec.ofNat w (if c then 1 else 0)) ≠ x) = c := by
  cases c
  · simp [FAddV10.bitvec_add_ofNat_zero]
  · have hne := FAddV10.bitvec_add_one_ne hw x
    simp only [Bool.false_eq_true, ite_true]
    exact decide_eq_true hne

private def FAddV9.roundCaseCarry (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (man : BitVec (f.mBits + 4)) : Bool :=
  (FAddV2.roundingLogic rm s.signX (man.getLsbD 2)
      (man.getLsbD 1 || man.getLsbD 0)
      ((man.extractLsb' 3 f.mBits).getLsbD 0)) &&
    FAddV9.andR (man.extractLsb' 3 f.mBits)

private theorem FAddV9.roundCase_carry_recover (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (man : BitVec (f.mBits + 4))
    (baseExp : BitVec (f.eBits + 2)) :
    decide ((FAddV9.roundCase f s rm man baseExp).2.1 ≠ baseExp) =
      FAddV9.roundCaseCarry f s rm man := by
  unfold FAddV9.roundCase
  dsimp only
  rw [FAddV10.decide_add_if_ne (w := f.eBits + 2) (by omega) baseExp _]
  rfl

private theorem FAddV9.roundCase_exp_eq (f : Format) (s : FAddV9.Step1 f)
    (rm : RoundingMode) (man : BitVec (f.mBits + 4))
    (baseExp : BitVec (f.eBits + 2)) :
    (FAddV9.roundCase f s rm man baseExp).2.1 =
      baseExp + BitVec.ofNat (f.eBits + 2)
        (if FAddV9.roundCaseCarry f s rm man then 1 else 0) := by
  unfold FAddV9.roundCase FAddV9.roundCaseCarry
  rfl

private theorem FAddV10.toInt_sub_one_of_gt_min {w : Nat} (hw : 2 ≤ w)
    (x : BitVec w) (hx : -((2 : Int) ^ (w - 1)) < x.toInt) :
    (x - BitVec.ofNat w 1).toInt = x.toInt - 1 := by
  have hof : (BitVec.ofNat w 1).toInt = 1 := FAddV4.ofNat_one_toInt w hw
  rw [BitVec.toInt_sub, hof]
  have hpow : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    have hsucc : (w - 1).succ = w := by omega
    have h := Int.pow_succ (2 : Int) (w - 1)
    rw [hsucc] at h
    rw [Int.mul_comm] at h
    exact h
  have hpowCast : ((2 ^ w : Nat) : Int) = 2 * (2 : Int) ^ (w - 1) := by
    rw [Int.natCast_pow]
    change (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1)
    exact hpow
  have hlt := x.toInt_lt
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ w)
  · rw [hpowCast]
    omega
  · rw [hpowCast]
    omega

private theorem FAddV10.signExtend_sub_one_eq (f : Format) (hf : f.Valid)
    (x : BitVec f.eBits) (hx : -((2 : Int) ^ (f.eBits - 1)) < x.toInt) :
    BitVec.signExtend (f.eBits + 2)
        (BitVec.signExtend (f.eBits + 1) (x - BitVec.ofNat f.eBits 1)) =
      BitVec.signExtend (f.eBits + 2) x - BitVec.ofNat (f.eBits + 2) 1 := by
  apply BitVec.eq_of_toInt_eq
  have hInner : (BitVec.signExtend (f.eBits + 1)
      (x - BitVec.ofNat f.eBits 1)).toInt =
      (x - BitVec.ofNat f.eBits 1).toInt :=
    toInt_signExtend_of_le (by have := hf.1; omega : 1 ≤ f.eBits)
      (by omega : f.eBits ≤ f.eBits + 1) _
  have hLHS : (BitVec.signExtend (f.eBits + 2)
      (BitVec.signExtend (f.eBits + 1) (x - BitVec.ofNat f.eBits 1))).toInt =
      (x - BitVec.ofNat f.eBits 1).toInt := by
    rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
    exact hInner
  rw [hLHS]
  rw [FAddV10.toInt_sub_one_of_gt_min (w := f.eBits) (by have := hf.1; omega) x hx]
  have hse : (BitVec.signExtend (f.eBits + 2) x).toInt = x.toInt :=
    toInt_signExtend_of_le (by have := hf.1; omega : 1 ≤ f.eBits)
      (by omega : f.eBits ≤ f.eBits + 2) x
  have hof : (BitVec.ofNat (f.eBits + 2) 1).toInt = 1 :=
    FAddV4.ofNat_one_toInt (f.eBits + 2) (by omega)
  rw [BitVec.toInt_sub, hse, hof]
  have hPpos : (0 : Int) < (2 : Int) ^ (f.eBits - 1) :=
    Int.pow_pos (by decide : (0 : Int) < 2)
  have hpowBig : ((2 ^ (f.eBits + 2) : Nat) : Int) =
      8 * (2 : Int) ^ (f.eBits - 1) := by
    have hNat : 2 ^ (f.eBits + 2) = 8 * 2 ^ (f.eBits - 1) := by
      rw [show f.eBits + 2 = (f.eBits - 1) + 3 by have h := hf.1; omega,
        Nat.pow_add]
      rw [show (2 : Nat) ^ 3 = 8 by decide]
      rw [Nat.mul_comm]
    rw [hNat, Int.natCast_mul, Int.natCast_pow]
    simp
  symm
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
  · rw [hpowBig]
    have hlt := x.toInt_lt
    omega
  · rw [hpowBig]
    have hlt := x.toInt_lt
    omega

private theorem FAddV9.step1_expXActual_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    f.eMin ≤ (FAddV9.step1 f a b).expXActual.toInt ∧
      (FAddV9.step1 f a b).expXActual.toInt ≤ f.eMax := by
  rw [FAddV9.step1_expXActual_eq]
  exact FAddV10.expActualOf_bounds f hf _ (FAddV10.expFieldMax_bound f hf a b ha hb)

theorem FAddV9.step1_expYActual_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    f.eMin ≤ (FAddV9.step1 f a b).expYActual.toInt ∧
      (FAddV9.step1 f a b).expYActual.toInt ≤ f.eMax := by
  rw [FAddV9.step1_expYActual_eq]
  exact FAddV10.expActualOf_bounds f hf _
    (FAddV10.expFieldMin_bound f hf a b ha hb)

private theorem FAddV10.neg_pow_lt_of_eMin_le (f : Format) {x : Int}
    (h : f.eMin ≤ x) :
    -((2 : Int) ^ (f.eBits - 1)) < x := by
  have hb := bias_intCast f
  unfold Format.eMin at h
  rw [hb] at h
  omega

private theorem FAddV10.bitvec_add_sub_comm {w : Nat} (a b c : BitVec w) :
    (a + b) - c = (a - c) + b := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  ac_rfl

private theorem FAddV10.farBase_case1_eq_v9 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FAddV10.expXWide f (FAddV10.step1 f a b) + BitVec.ofNat (f.eBits + 2) 1 =
      (FAddV9.expXWide f (FAddV9.step1 f a b) + BitVec.ofNat (f.eBits + 2) 1) +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  rw [FAddV10.expXWide_eq_v9_finite f hf a b ha hb]
  ac_rfl

private theorem FAddV10.farBase_case2_eq_v9 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FAddV10.expXWide f (FAddV10.step1 f a b) =
      FAddV9.expXWide f (FAddV9.step1 f a b) +
        BitVec.ofNat (f.eBits + 2) f.bias :=
  FAddV10.expXWide_eq_v9_finite f hf a b ha hb

private theorem FAddV10.farBase_case3_eq_v9 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FAddV10.expXWide f (FAddV10.step1 f a b) - BitVec.ofNat (f.eBits + 2) 1 =
      FAddV9.expBaseCase3 f (FAddV9.step1 f a b) +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  have hbounds := FAddV9.step1_expXActual_bounds f hf a b ha hb
  have hx : -((2 : Int) ^ (f.eBits - 1)) <
      (FAddV9.step1 f a b).expXActual.toInt :=
    FAddV10.neg_pow_lt_of_eMin_le f hbounds.1
  rw [FAddV10.expXWide_eq_v9_finite f hf a b ha hb,
    FAddV10.bitvec_add_sub_comm]
  unfold FAddV9.expBaseCase3 FAddV9.expXWide
  rw [← FAddV10.signExtend_sub_one_eq f hf (FAddV9.step1 f a b).expXActual hx]

private theorem FAddV10.two_pow_eBits_plus_two_eq (f : Format) (hf : f.Valid) :
    ((2 ^ (f.eBits + 2) : Nat) : Int) = 8 * (2 : Int) ^ (f.eBits - 1) := by
  have hNat : 2 ^ (f.eBits + 2) = 8 * 2 ^ (f.eBits - 1) := by
    rw [show f.eBits + 2 = (f.eBits - 1) + 3 by have h := hf.1; omega,
      Nat.pow_add]
    rw [show (2 : Nat) ^ 3 = 8 by decide]
    rw [Nat.mul_comm]
  rw [hNat, Int.natCast_mul, Int.natCast_pow]
  simp

private theorem FAddV10.infExpWide_toInt (f : Format) :
    (FAddV10.infExpWide f).toInt = ((2 ^ f.eBits - 1 : Nat) : Int) := by
  unfold FAddV10.infExpWide
  have hlt : (BitVec.ofNat (f.eBits + 2) (2 ^ f.eBits - 1)).toNat =
      2 ^ f.eBits - 1 := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have hpow : 2 ^ f.eBits < 2 ^ (f.eBits + 2) :=
      Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : f.eBits < f.eBits + 2)
    have hpos : 0 < 2 ^ f.eBits := Nat.two_pow_pos _
    omega
  rw [BitVec.toInt_eq_toNat_of_lt]
  · rw [hlt]
  · rw [hlt]
    have h1 : 2 * 2 ^ f.eBits = 2 ^ (f.eBits + 1) := by
      rw [Nat.pow_succ]
      omega
    have h2 : 2 ^ (f.eBits + 1) < 2 ^ (f.eBits + 2) :=
      Nat.pow_lt_pow_right (by omega : 1 < 2)
        (by omega : f.eBits + 1 < f.eBits + 2)
    omega

private theorem FAddV10.maxFiniteExpWide_toInt (f : Format) (hf : f.Valid) :
    (FAddV10.maxFiniteExpWide f).toInt = ((2 ^ f.eBits - 2 : Nat) : Int) := by
  unfold FAddV10.maxFiniteExpWide
  have hlt : (BitVec.ofNat (f.eBits + 2) (2 ^ f.eBits - 2)).toNat =
      2 ^ f.eBits - 2 := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have hpow : 2 ^ f.eBits < 2 ^ (f.eBits + 2) :=
      Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : f.eBits < f.eBits + 2)
    have hge2 : 2 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (by omega : 0 < 2)
        (show 1 ≤ f.eBits by have := hf.1; omega)
      simpa using h
    omega
  rw [BitVec.toInt_eq_toNat_of_lt]
  · rw [hlt]
  · rw [hlt]
    have h1 : 2 * 2 ^ f.eBits = 2 ^ (f.eBits + 1) := by
      rw [Nat.pow_succ]
      omega
    have h2 : 2 ^ (f.eBits + 1) < 2 ^ (f.eBits + 2) :=
      Nat.pow_lt_pow_right (by omega : 1 < 2)
        (by omega : f.eBits + 1 < f.eBits + 2)
    omega

private theorem FAddV10.decide_eq_decide_toInt {w : Nat} (x y : BitVec w) :
    decide (x = y) = decide (x.toInt = y.toInt) := by
  apply decide_eq_decide.mpr
  exact BitVec.toInt_inj.symm

private theorem FAddV10.or_decide_eq_decide_or {P Q : Prop}
    [Decidable P] [Decidable Q] :
    (decide P || decide Q) = decide (P ∨ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem FAddV10.farOverflow_eq
    (f : Format) (hf : f.Valid)
    (b9 b10 : BitVec (f.eBits + 2)) (c : Bool)
    (hBase : b10 = b9 + BitVec.ofNat (f.eBits + 2) f.bias)
    (hB : 0 ≤ b10.toInt ∧ b10.toInt ≤ ((2 ^ f.eBits : Nat) : Int) - 1) :
    (decide (b10 = FAddV10.infExpWide f) ||
      (c && decide (b10 = FAddV10.maxFiniteExpWide f))) =
      decide (f.eMax <
        (b9 + BitVec.ofNat (f.eBits + 2) (if c then 1 else 0)).toInt) := by
  have hpow2 := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
  have hbias := bias_intCast f
  have hpowBig := FAddV10.two_pow_eBits_plus_two_eq f hf
  have hPpos : (0 : Int) < (2 : Int) ^ (f.eBits - 1) :=
    Int.pow_pos (by decide : (0 : Int) < 2)
  have hb9eq : b9 = b10 - BitVec.ofNat (f.eBits + 2) f.bias := by
    rw [hBase, BitVec.add_sub_cancel]
  have hb9Int : b9.toInt = b10.toInt - (f.bias : Int) := by
    rw [hb9eq, BitVec.toInt_sub, FAddV10.ofNat_bias_toInt_wide f hf]
    have hBmax : b10.toInt ≤ 2 * (2 : Int) ^ (f.eBits - 1) - 1 := by
      have h := hB.2
      rw [hpow2] at h
      exact h
    apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
    · rw [hpowBig, hbias]
      omega
    · rw [hpowBig, hbias]
      omega
  have hDecInf : decide (b10 = FAddV10.infExpWide f) =
      decide (b10.toInt = ((2 ^ f.eBits - 1 : Nat) : Int)) := by
    rw [FAddV10.decide_eq_decide_toInt, FAddV10.infExpWide_toInt]
  have hDecMax : decide (b10 = FAddV10.maxFiniteExpWide f) =
      decide (b10.toInt = ((2 ^ f.eBits - 2 : Nat) : Int)) := by
    rw [FAddV10.decide_eq_decide_toInt, FAddV10.maxFiniteExpWide_toInt f hf]
  have hpow2ge2 : 2 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2)
      (show 1 ≤ f.eBits by have := hf.1; omega)
    simpa using h
  have hInfVal : ((2 ^ f.eBits - 1 : Nat) : Int) =
      ((2 ^ f.eBits : Nat) : Int) - 1 := Int.ofNat_sub (by omega)
  have hMaxVal : ((2 ^ f.eBits - 2 : Nat) : Int) =
      ((2 ^ f.eBits : Nat) : Int) - 2 := Int.ofNat_sub hpow2ge2
  cases c
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.and_false, Bool.or_false]
    rw [FAddV10.bitvec_add_ofNat_zero, hDecInf, hb9Int]
    apply decide_eq_decide.mpr
    unfold Format.eMax
    rw [hInfVal, hbias]
    constructor <;> intro h <;> omega
  · simp only [Bool.false_eq_true, ite_true, Bool.true_and, Bool.and_true]
    rw [hDecInf, hDecMax]
    have hplus : (b9 + BitVec.ofNat (f.eBits + 2) 1).toInt = b9.toInt + 1 := by
      rw [BitVec.toInt_add, FAddV4.ofNat_one_toInt (f.eBits + 2) (by omega)]
      have hb9lo : -((2 : Int) ^ (f.eBits - 1)) ≤ b9.toInt := by
        rw [hb9Int, hbias]
        have hBmax : b10.toInt ≤ 2 * (2 : Int) ^ (f.eBits - 1) - 1 := by
          have h := hB.2
          rw [hpow2] at h
          exact h
        omega
      have hb9hi : b9.toInt ≤ (2 : Int) ^ (f.eBits - 1) := by
        rw [hb9Int, hbias]
        have hBmax : b10.toInt ≤ 2 * (2 : Int) ^ (f.eBits - 1) - 1 := by
          have h := hB.2
          rw [hpow2] at h
          exact h
        omega
      apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
      · rw [hpowBig]
        omega
      · rw [hpowBig]
        omega
    rw [hplus, hb9Int, FAddV10.or_decide_eq_decide_or]
    apply decide_eq_decide.mpr
    unfold Format.eMax
    rw [hInfVal, hMaxVal, hbias]
    constructor <;> intro h <;> omega

private theorem FAddV10.roundCase_overflow_eq (f : Format) (hf : f.Valid)
    (s10 : FAddV10.Step1 f) (rm : RoundingMode)
    (man : BitVec (f.mBits + 4))
    (base10 base9 : BitVec (f.eBits + 2))
    (hBase : base10 = base9 + BitVec.ofNat (f.eBits + 2) f.bias)
    (hB : 0 ≤ base10.toInt ∧ base10.toInt ≤ ((2 ^ f.eBits : Nat) : Int) - 1) :
    (FAddV10.roundCase f s10 rm man base10).2.2.2.2 =
      decide (f.eMax <
        (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base9).2.1.toInt) := by
  unfold FAddV10.roundCase
  dsimp only
  rw [FAddV9.roundCase_carry_recover f (FAddV10.toV9Step1 f s10) rm man base10]
  rw [FAddV9.roundCase_exp_eq f (FAddV10.toV9Step1 f s10) rm man base9]
  exact FAddV10.farOverflow_eq f hf base9 base10
    (FAddV9.roundCaseCarry f (FAddV10.toV9Step1 f s10) rm man) hBase hB



private theorem FAddV10.roundCase_compare
    (f : Format) (hf : f.Valid)
    (s10 : FAddV10.Step1 f) (rm : RoundingMode)
    (man : BitVec (f.mBits + 4))
    (base10 base9 : BitVec (f.eBits + 2))
    (hBase : base10 = base9 + BitVec.ofNat (f.eBits + 2) f.bias)
    (hB : 0 ≤ base10.toInt ∧ base10.toInt ≤ ((2 ^ f.eBits : Nat) : Int) - 1) :
    (FAddV10.roundCase f s10 rm man base10).1 =
        (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base9).1 ∧
    (FAddV10.roundCase f s10 rm man base10).2.1 =
        (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base9).2.1 +
          BitVec.ofNat (f.eBits + 2) f.bias ∧
    (FAddV10.roundCase f s10 rm man base10).2.2.1 =
        (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base9).2.2.1 ∧
    (FAddV10.roundCase f s10 rm man base10).2.2.2.1 =
        (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base9).2.2.2 ∧
    (FAddV10.roundCase f s10 rm man base10).2.2.2.2 =
        decide (f.eMax <
          (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base9).2.1.toInt) := by
  have hV10man : (FAddV10.roundCase f s10 rm man base10).1 =
      (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base10).1 := by
    unfold FAddV10.roundCase
    dsimp only
  have hV10round : (FAddV10.roundCase f s10 rm man base10).2.2.1 =
      (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base10).2.2.1 := by
    unfold FAddV10.roundCase
    dsimp only
  have hV10sticky : (FAddV10.roundCase f s10 rm man base10).2.2.2.1 =
      (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base10).2.2.2 := by
    unfold FAddV10.roundCase
    dsimp only
  have hman_base : (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base10).1 =
      (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base9).1 := by
    unfold FAddV9.roundCase
    dsimp only
  have hround_base : (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base10).2.2.1 =
      (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base9).2.2.1 := by
    unfold FAddV9.roundCase
    dsimp only
  have hsticky_base : (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base10).2.2.2 =
      (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base9).2.2.2 := by
    unfold FAddV9.roundCase
    dsimp only
  have hV10exp : (FAddV10.roundCase f s10 rm man base10).2.1 =
      (FAddV9.roundCase f (FAddV10.toV9Step1 f s10) rm man base10).2.1 := by
    unfold FAddV10.roundCase
    dsimp only
  have hexp10 := FAddV9.roundCase_exp_eq f (FAddV10.toV9Step1 f s10) rm man base10
  have hexp9 := FAddV9.roundCase_exp_eq f (FAddV10.toV9Step1 f s10) rm man base9
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hV10man, hman_base]
  · rw [hV10exp, hexp10, hexp9, hBase]
    ac_rfl
  · rw [hV10round, hround_base]
  · rw [hV10sticky, hsticky_base]
  · exact FAddV10.roundCase_overflow_eq f hf s10 rm man base10 base9 hBase hB


private theorem FAddV10.expXWide_toInt_eq_v9 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FAddV10.expXWide f (FAddV10.step1 f a b)).toInt =
      (FAddV9.step1 f a b).expXActual.toInt + (f.bias : Int) := by
  have hX := FAddV10.expXWide_eq_v9_finite f hf a b ha hb
  have hbnds := FAddV9.step1_expXActual_bounds f hf a b ha hb
  rw [hX]
  have hse : (FAddV9.expXWide f (FAddV9.step1 f a b)).toInt =
      (FAddV9.step1 f a b).expXActual.toInt := by
    unfold FAddV9.expXWide
    exact toInt_signExtend_of_le (by have := hf.1; omega)
      (by omega : f.eBits ≤ f.eBits + 2) _
  rw [BitVec.toInt_add, hse, FAddV10.ofNat_bias_toInt_wide f hf]
  have hpow2 := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
  have hbias := bias_intCast f
  have hpowBig := FAddV10.two_pow_eBits_plus_two_eq f hf
  have hmin : f.eMin = 1 - (f.bias : Int) := rfl
  have hmax : f.eMax = (f.bias : Int) := rfl
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
  · rw [hpowBig]
    omega
  · rw [hpowBig]
    omega

private theorem FAddV10.farBase_case2_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    0 ≤ (FAddV10.expXWide f (FAddV10.step1 f a b)).toInt ∧
      (FAddV10.expXWide f (FAddV10.step1 f a b)).toInt ≤
        ((2 ^ f.eBits : Nat) : Int) - 1 := by
  have hE := FAddV10.expXWide_toInt_eq_v9 f hf a b ha hb
  have hbnds := FAddV9.step1_expXActual_bounds f hf a b ha hb
  have hpow2 := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
  have hbias := bias_intCast f
  have hmin : f.eMin = 1 - (f.bias : Int) := rfl
  have hmax : f.eMax = (f.bias : Int) := rfl
  rw [hE]
  constructor <;> omega

private theorem FAddV10.farBase_case1_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    0 ≤ (FAddV10.expXWide f (FAddV10.step1 f a b) +
        BitVec.ofNat (f.eBits + 2) 1).toInt ∧
      (FAddV10.expXWide f (FAddV10.step1 f a b) +
        BitVec.ofNat (f.eBits + 2) 1).toInt ≤
        ((2 ^ f.eBits : Nat) : Int) - 1 := by
  have hE := FAddV10.expXWide_toInt_eq_v9 f hf a b ha hb
  have hbnds := FAddV9.step1_expXActual_bounds f hf a b ha hb
  have hpow2 := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
  have hbias := bias_intCast f
  have hmin : f.eMin = 1 - (f.bias : Int) := rfl
  have hmax : f.eMax = (f.bias : Int) := rfl
  have hpowBig := FAddV10.two_pow_eBits_plus_two_eq f hf
  have hbase : (FAddV10.expXWide f (FAddV10.step1 f a b) +
      BitVec.ofNat (f.eBits + 2) 1).toInt =
      (FAddV10.expXWide f (FAddV10.step1 f a b)).toInt + 1 := by
    rw [BitVec.toInt_add, FAddV4.ofNat_one_toInt (f.eBits + 2) (by omega)]
    apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
    · rw [hpowBig, hE]
      omega
    · rw [hpowBig, hE]
      omega
  rw [hbase, hE]
  constructor <;> omega

private theorem FAddV10.farBase_case3_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    0 ≤ (FAddV10.expXWide f (FAddV10.step1 f a b) -
        BitVec.ofNat (f.eBits + 2) 1).toInt ∧
      (FAddV10.expXWide f (FAddV10.step1 f a b) -
        BitVec.ofNat (f.eBits + 2) 1).toInt ≤
        ((2 ^ f.eBits : Nat) : Int) - 1 := by
  have hE := FAddV10.expXWide_toInt_eq_v9 f hf a b ha hb
  have hbnds := FAddV9.step1_expXActual_bounds f hf a b ha hb
  have hpow2 := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
  have hbias := bias_intCast f
  have hmin : f.eMin = 1 - (f.bias : Int) := rfl
  have hmax : f.eMax = (f.bias : Int) := rfl
  have hpowBig := FAddV10.two_pow_eBits_plus_two_eq f hf
  have hbase : (FAddV10.expXWide f (FAddV10.step1 f a b) -
      BitVec.ofNat (f.eBits + 2) 1).toInt =
      (FAddV10.expXWide f (FAddV10.step1 f a b)).toInt - 1 := by
    rw [BitVec.toInt_sub, FAddV4.ofNat_one_toInt (f.eBits + 2) (by omega)]
    apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
    · rw [hpowBig, hE]
      omega
    · rw [hpowBig, hE]
      omega
  rw [hbase, hE]
  constructor <;> omega


private theorem FAddV10.farBase_case1_eq_generic (f : Format)
    (s10 : FAddV10.Step1 f) (s : FAddV9.Step1 f)
    (hXwide : FAddV10.expXWide f s10 =
      BitVec.signExtend (f.eBits + 2) s.expXActual +
        BitVec.ofNat (f.eBits + 2) f.bias) :
    FAddV10.expXWide f s10 + BitVec.ofNat (f.eBits + 2) 1 =
      (FAddV9.expXWide f s + BitVec.ofNat (f.eBits + 2) 1) +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  rw [hXwide]
  ac_rfl

private theorem FAddV10.farBase_case2_eq_generic (f : Format)
    (s10 : FAddV10.Step1 f) (s : FAddV9.Step1 f)
    (hXwide : FAddV10.expXWide f s10 =
      BitVec.signExtend (f.eBits + 2) s.expXActual +
        BitVec.ofNat (f.eBits + 2) f.bias) :
    FAddV10.expXWide f s10 =
      FAddV9.expXWide f s + BitVec.ofNat (f.eBits + 2) f.bias := by
  rw [hXwide]
  unfold FAddV9.expXWide
  rfl

private theorem FAddV10.farBase_case3_eq_generic (f : Format) (hf : f.Valid)
    (s10 : FAddV10.Step1 f) (s : FAddV9.Step1 f)
    (hXwide : FAddV10.expXWide f s10 =
      BitVec.signExtend (f.eBits + 2) s.expXActual +
        BitVec.ofNat (f.eBits + 2) f.bias)
    (hBounds : -((2 : Int) ^ (f.eBits - 1)) < s.expXActual.toInt) :
    FAddV10.expXWide f s10 - BitVec.ofNat (f.eBits + 2) 1 =
      FAddV9.expBaseCase3 f s + BitVec.ofNat (f.eBits + 2) f.bias := by
  rw [hXwide, FAddV10.bitvec_add_sub_comm]
  unfold FAddV9.expBaseCase3
  rw [← FAddV10.signExtend_sub_one_eq f hf s.expXActual hBounds]

private theorem FAddV10.bothSubnormal_one_eq (f : Format) (hf : f.Valid) :
    BitVec.ofNat (f.eBits + 2) 1 =
      BitVec.signExtend (f.eBits + 2)
          (BitVec.ofInt (f.eBits + 1) f.eMin) +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  apply BitVec.eq_of_toInt_eq
  rw [FAddV4.ofNat_one_toInt (f.eBits + 2) (by omega), BitVec.toInt_add]
  have hse : (BitVec.signExtend (f.eBits + 2)
      (BitVec.ofInt (f.eBits + 1) f.eMin)).toInt = f.eMin := by
    rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
    exact FAddV4.ofInt_eMin_wide_toInt f hf
  rw [hse, FAddV10.ofNat_bias_toInt_wide f hf]
  have hsum : f.eMin + (f.bias : Int) = 1 := by
    unfold Format.eMin
    omega
  rw [hsum]
  have hpowBig := FAddV10.two_pow_eBits_plus_two_eq f hf
  have hPpos : (0 : Int) < (2 : Int) ^ (f.eBits - 1) :=
    Int.pow_pos (by decide : (0 : Int) < 2)
  symm
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
  · rw [hpowBig]
    omega
  · rw [hpowBig]
    omega

private theorem FAddV10.bothSubnormal_zero_eq (f : Format) (hf : f.Valid) :
    BitVec.ofNat (f.eBits + 2) 0 =
      BitVec.signExtend (f.eBits + 2)
          (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))) +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  apply BitVec.eq_of_toInt_eq
  have hzero : (BitVec.ofNat (f.eBits + 2) 0).toInt = 0 := by
    rw [BitVec.toInt_ofNat']
    simp
  rw [hzero, BitVec.toInt_add]
  have hse : (BitVec.signExtend (f.eBits + 2)
      (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))).toInt = -(f.bias : Int) := by
    rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
    exact FAddV4.wideMinusBias_toInt f hf
  rw [hse, FAddV10.ofNat_bias_toInt_wide f hf]
  have hsum : -(f.bias : Int) + (f.bias : Int) = 0 := by omega
  rw [hsum]
  simp


private theorem FAddV10.ite3_congr {α : Type} (c1 c2 : Bool)
    (x1 x1' x2 x2' x3 x3' : α)
    (h1 : x1 = x1') (h2 : x2 = x2') (h3 : x3 = x3') :
    (if c1 then x1 else if c2 then x2 else x3) =
      (if c1 then x1' else if c2 then x2' else x3') := by
  cases c1 <;> cases c2 <;> simp [h1, h2, h3]

private theorem FAddV10.ite3_add_bias {w : Nat} (c1 c2 : Bool)
    (x1 x2 x3 bias : BitVec w) :
    (if c1 then x1 + bias else if c2 then x2 + bias else x3 + bias) =
      (if c1 then x1 else if c2 then x2 else x3) + bias := by
  cases c1 <;> cases c2 <;> simp

private theorem FAddV10.ite3_decide {α : Type} (P : α → Prop)
    [DecidablePred P] (c1 c2 : Bool) (x1 x2 x3 : α) :
    (if c1 then decide (P x1)
      else if c2 then decide (P x2) else decide (P x3)) =
    decide (P (if c1 then x1 else if c2 then x2 else x3)) := by
  cases c1 <;> cases c2 <;> simp

private theorem FAddV10.v9_bothSubnormal_exp_toInt (f : Format) (hf : f.Valid)
    (a : BitVec (f.mBits + 5)) :
    (if a.getLsbD (f.mBits + 3) then
        BitVec.signExtend (f.eBits + 2)
          (BitVec.ofInt (f.eBits + 1) f.eMin)
      else
        BitVec.signExtend (f.eBits + 2)
          (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))).toInt =
      (if a.getLsbD (f.mBits + 3) then f.eMin else -(f.bias : Int)) := by
  cases hbit : a.getLsbD (f.mBits + 3) <;> simp [hbit]
  · rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
    exact FAddV4.wideMinusBias_toInt f hf
  · rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
    exact FAddV4.ofInt_eMin_wide_toInt f hf

private theorem FAddV10.v9_bothSubnormal_not_overflow (f : Format) (hf : f.Valid)
    (a : BitVec (f.mBits + 5)) :
    decide (f.eMax <
      (if a.getLsbD (f.mBits + 3) then
        BitVec.signExtend (f.eBits + 2)
          (BitVec.ofInt (f.eBits + 1) f.eMin)
       else
        BitVec.signExtend (f.eBits + 2)
          (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))).toInt) = false := by
  rw [FAddV10.v9_bothSubnormal_exp_toInt f hf a]
  have hb := bias_intCast f
  have hmin : f.eMin = 1 - (f.bias : Int) := rfl
  have hmax : f.eMax = (f.bias : Int) := rfl
  have hP : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
      (show 1 ≤ f.eBits - 1 by have := hf.1; omega)
    exact_mod_cast (by simpa using h : 2 ≤ 2 ^ (f.eBits - 1))
  cases hbit : a.getLsbD (f.mBits + 3) <;> simp [hbit]
  · omega
  · omega

private theorem FAddV10.v9_bothSubnormal_le_eMax (f : Format) (hf : f.Valid)
    (a : BitVec (f.mBits + 5)) :
    (if a.getLsbD (f.mBits + 3) then
      BitVec.signExtend (f.eBits + 2) (BitVec.ofInt (f.eBits + 1) f.eMin)
     else
      BitVec.signExtend (f.eBits + 2)
        (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))).toInt ≤ f.eMax := by
  rw [FAddV10.v9_bothSubnormal_exp_toInt f hf a]
  have hb := bias_intCast f
  have hmin : f.eMin = 1 - (f.bias : Int) := rfl
  have hmax : f.eMax = (f.bias : Int) := rfl
  have hP : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
      (show 1 ≤ f.eBits - 1 by have := hf.1; omega)
    exact_mod_cast (by simpa using h : 2 ≤ 2 ^ (f.eBits - 1))
  cases hbit : a.getLsbD (f.mBits + 3) <;> simp [hbit] <;> omega

private theorem FAddV10.v10_bothSubnormal_exp_relation (f : Format) (hf : f.Valid)
    (a : BitVec (f.mBits + 5)) :
    (if a.getLsbD (f.mBits + 3) then BitVec.ofNat (f.eBits + 2) 1
      else BitVec.ofNat (f.eBits + 2) 0) =
      (if a.getLsbD (f.mBits + 3) then
        BitVec.signExtend (f.eBits + 2)
          (BitVec.ofInt (f.eBits + 1) f.eMin)
       else
        BitVec.signExtend (f.eBits + 2)
          (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))) +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  cases hbit : a.getLsbD (f.mBits + 3) <;> simp [hbit]
  · exact FAddV10.bothSubnormal_zero_eq f hf
  · exact FAddV10.bothSubnormal_one_eq f hf


private theorem FAddV10.bool_eq_false_of_ne_true {b : Bool} (h : ¬ b = true) :
    b = false := by
  cases b <;> simp_all

private theorem FAddV10.ite_toInt {w : Nat} (c : Bool) (x y : BitVec w) :
    (if c then x else y).toInt = if c then x.toInt else y.toInt := by
  cases c <;> rfl

private theorem FAddV10.ite_add_bias {w : Nat} (c : Bool)
    (x y bias : BitVec w) :
    (if c then x + bias else y + bias) = (if c then x else y) + bias := by
  cases c <;> simp

private theorem FAddV10.ite_decide {α : Type} (P : α → Prop)
    [DecidablePred P] (c : Bool) (x y : α) :
    (if c then decide (P x) else decide (P y)) =
      decide (P (if c then x else y)) := by
  cases c <;> simp

private theorem FAddV10.step2Far_compare
    (f : Format) (hf : f.Valid)
    (s10 : FAddV10.Step1 f) (rm : RoundingMode)
    (hXwide : FAddV10.expXWide f s10 =
      BitVec.signExtend (f.eBits + 2)
        (FAddV10.toV9Step1 f s10).expXActual +
        BitVec.ofNat (f.eBits + 2) f.bias)
    (hBounds : -((2 : Int) ^ (f.eBits - 1)) <
      (FAddV10.toV9Step1 f s10).expXActual.toInt)
    (hB1 : 0 ≤ (FAddV10.expXWide f s10 +
        BitVec.ofNat (f.eBits + 2) 1).toInt ∧
      (FAddV10.expXWide f s10 +
        BitVec.ofNat (f.eBits + 2) 1).toInt ≤
        ((2 ^ f.eBits : Nat) : Int) - 1)
    (hB2 : 0 ≤ (FAddV10.expXWide f s10).toInt ∧
      (FAddV10.expXWide f s10).toInt ≤
        ((2 ^ f.eBits : Nat) : Int) - 1)
    (hB3 : 0 ≤ (FAddV10.expXWide f s10 -
        BitVec.ofNat (f.eBits + 2) 1).toInt ∧
      (FAddV10.expXWide f s10 -
        BitVec.ofNat (f.eBits + 2) 1).toInt ≤
        ((2 ^ f.eBits : Nat) : Int) - 1) :
    (FAddV10.step2Far f s10 rm).resSign =
        (FAddV9.step2Far f (FAddV10.toV9Step1 f s10) rm).resSign ∧
    (FAddV10.step2Far f s10 rm).resManFinal =
        (FAddV9.step2Far f (FAddV10.toV9Step1 f s10) rm).resManFinal ∧
    (FAddV10.step2Far f s10 rm).expAdj =
        (FAddV9.step2Far f (FAddV10.toV9Step1 f s10) rm).expAdj +
          BitVec.ofNat (f.eBits + 2) f.bias ∧
    (FAddV10.step2Far f s10 rm).roundBitAfterShift =
        (FAddV9.step2Far f (FAddV10.toV9Step1 f s10) rm).roundBitAfterShift ∧
    (FAddV10.step2Far f s10 rm).stickyBitAfterShift =
        (FAddV9.step2Far f (FAddV10.toV9Step1 f s10) rm).stickyBitAfterShift ∧
    (FAddV10.step2Far f s10 rm).overflow =
        decide (f.eMax <
          (FAddV9.step2Far f (FAddV10.toV9Step1 f s10) rm).expAdj.toInt) := by
  have hBase1 : FAddV10.expXWide f s10 + BitVec.ofNat (f.eBits + 2) 1 =
      (FAddV9.expXWide f (FAddV10.toV9Step1 f s10) +
          BitVec.ofNat (f.eBits + 2) 1) +
        BitVec.ofNat (f.eBits + 2) f.bias :=
    FAddV10.farBase_case1_eq_generic f s10 (FAddV10.toV9Step1 f s10) hXwide
  have hBase2 : FAddV10.expXWide f s10 =
      FAddV9.expXWide f (FAddV10.toV9Step1 f s10) +
        BitVec.ofNat (f.eBits + 2) f.bias :=
    FAddV10.farBase_case2_eq_generic f s10 (FAddV10.toV9Step1 f s10) hXwide
  have hBase3 : FAddV10.expXWide f s10 - BitVec.ofNat (f.eBits + 2) 1 =
      FAddV9.expBaseCase3 f (FAddV10.toV9Step1 f s10) +
        BitVec.ofNat (f.eBits + 2) f.bias :=
    FAddV10.farBase_case3_eq_generic f hf s10
      (FAddV10.toV9Step1 f s10) hXwide hBounds
  have hCmp1 := FAddV10.roundCase_compare f hf s10 rm
    (FAddV9.case1Man f (FAddV10.toV9Step1 f s10))
    (FAddV10.expXWide f s10 + BitVec.ofNat (f.eBits + 2) 1)
    (FAddV9.expXWide f (FAddV10.toV9Step1 f s10) +
      BitVec.ofNat (f.eBits + 2) 1) hBase1 hB1
  have hCmp2 := FAddV10.roundCase_compare f hf s10 rm
    (FAddV9.case2Man f (FAddV10.toV9Step1 f s10))
    (FAddV10.expXWide f s10)
    (FAddV9.expXWide f (FAddV10.toV9Step1 f s10)) hBase2 hB2
  have hCmp3 := FAddV10.roundCase_compare f hf s10 rm
    (FAddV9.case3Man f (FAddV10.toV9Step1 f s10))
    (FAddV10.expXWide f s10 - BitVec.ofNat (f.eBits + 2) 1)
    (FAddV9.expBaseCase3 f (FAddV10.toV9Step1 f s10)) hBase3 hB3
  rcases hCmp1 with ⟨h1m, h1e, h1r, h1st, h1o⟩
  rcases hCmp2 with ⟨h2m, h2e, h2r, h2st, h2o⟩
  rcases hCmp3 with ⟨h3m, h3e, h3r, h3st, h3o⟩
  have hCase1 : FAddV10.case1 f s10 =
      FAddV9.case1 f (FAddV10.toV9Step1 f s10) := rfl
  have hCase2 : FAddV10.case2 f s10 =
      FAddV9.case2 f (FAddV10.toV9Step1 f s10) := rfl
  unfold FAddV10.step2Far FAddV9.step2Far
  dsimp only
  dsimp only [FAddV10.case1Man, FAddV10.case2Man, FAddV10.case3Man]
  simp only [hCase1, hCase2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trivial
  · rw [h1m, h2m, h3m]
  · rw [h1e, h2e, h3e,
      FAddV10.v10_bothSubnormal_exp_relation f hf
        (FAddV9.adderResult f (FAddV10.toV9Step1 f s10)),
      FAddV10.ite3_add_bias, FAddV10.ite_add_bias]
  · rw [h1r, h2r, h3r]
  · rw [h1st, h2st, h3st]
  · rw [h1o, h2o, h3o]
    by_cases hBoth : FAddV8.farBothSubnormal f (FAddV10.toV9Step1 f s10) = true
    · simp [hBoth]
      exact FAddV10.v9_bothSubnormal_le_eMax f hf
        (FAddV9.adderResult f (FAddV10.toV9Step1 f s10))
    · simp [hBoth]
      by_cases hc1 : FAddV9.case1 f (FAddV10.toV9Step1 f s10) = true
      · simp [hc1]
      · simp [hc1]
        by_cases hc2 : FAddV9.case2 f (FAddV10.toV9Step1 f s10) = true
        · simp [hc2]
        · simp [hc2]


private theorem FAddV10.step1_ext {f : Format} (s1 s2 : FAddV9.Step1 f)
    (h1 : s1.signA = s2.signA)
    (h2 : s1.signB = s2.signB)
    (h3 : s1.expA = s2.expA)
    (h4 : s1.expB = s2.expB)
    (h5 : s1.manA = s2.manA)
    (h6 : s1.manB = s2.manB)
    (h7 : s1.isZeroA = s2.isZeroA)
    (h8 : s1.isSubnormalA = s2.isSubnormalA)
    (h9 : s1.isInfA = s2.isInfA)
    (h10 : s1.isNaNA = s2.isNaNA)
    (h11 : s1.isSNaNA = s2.isSNaNA)
    (h12 : s1.isZeroB = s2.isZeroB)
    (h13 : s1.isSubnormalB = s2.isSubnormalB)
    (h14 : s1.isSubnormalOrZeroA = s2.isSubnormalOrZeroA)
    (h15 : s1.isSubnormalOrZeroB = s2.isSubnormalOrZeroB)
    (h16 : s1.isInfB = s2.isInfB)
    (h17 : s1.isNaNB = s2.isNaNB)
    (h18 : s1.isSNaNB = s2.isSNaNB)
    (h19 : s1.expAActual = s2.expAActual)
    (h20 : s1.expBActual = s2.expBActual)
    (h21 : s1.manAActual = s2.manAActual)
    (h22 : s1.manBActual = s2.manBActual)
    (h23 : s1.signX = s2.signX)
    (h24 : s1.expXActual = s2.expXActual)
    (h25 : s1.expYActual = s2.expYActual)
    (h26 : s1.manXActual = s2.manXActual)
    (h27 : s1.manYActual = s2.manYActual)
    (h28 : s1.expDiff = s2.expDiff)
    (h29 : s1.subtract = s2.subtract) :
    s1 = s2 := by
  cases s1
  cases s2
  simp_all

theorem FAddV10.toV9Step1_eq_v9_step1_of_not_swap (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hnot : ¬ ((f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)) :
    FAddV10.toV9Step1 f (FAddV10.step1 f a b) = FAddV9.step1 f a b := by
  apply FAddV10.step1_ext
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact FAddV10.step1_signX_eq_of_not_swap f hf a b hnot
  · exact FAddV10.toV9Step1_expXActual_eq f hf a b
  · exact FAddV10.toV9Step1_expYActual_eq f hf a b
  · exact FAddV10.step1_manXActual_eq_of_not_swap f hf a b hnot
  · exact FAddV10.step1_manYActual_eq_of_not_swap f hf a b hnot
  · exact FAddV10.toV9Step1_expDiff_eq f hf a b
  · rfl

private theorem FAddV10.bool_eq_of_ne_false {a b : Bool} (h : (a != b) = false) :
    a = b := by
  cases a <;> cases b <;> simp_all

private theorem FAddV10.expActualOf_eq_of_zero_one (f : Format) (hf : f.Valid)
    (e0 e1 : BitVec f.eBits) (h0 : e0.toNat = 0) (h1 : e1.toNat = 1) :
    FAddV7.expActualOf f e0 = FAddV7.expActualOf f e1 := by
  apply BitVec.eq_of_toInt_eq
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 ≤ f.eBits from hf.1)
    simpa using h
  have he0 : e0.toNat ≤ 2 ^ f.eBits - 2 := by omega
  have he1 : e1.toNat ≤ 2 ^ f.eBits - 2 := by omega
  rw [FAddV10.expActualOf_toInt f hf e0 he0, FAddV10.expActualOf_toInt f hf e1 he1]
  simp [h0, h1]
  unfold Format.eMin
  rfl

private theorem FAddV9.step1_expXActual_eq_expYActual_of_swap (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1) :
    (FAddV9.step1 f a b).expXActual = (FAddV9.step1 f a b).expYActual := by
  rw [FAddV9.step1_expXActual_eq, FAddV9.step1_expYActual_eq]
  have hraw : f.expField a < f.expField b := by
    rw [BitVec.lt_def]
    omega
  rw [ite_eq_left hraw, ite_eq_left hraw]
  exact (FAddV10.expActualOf_eq_of_zero_one f hf (f.expField a) (f.expField b)
    hswap.1 hswap.2).symm

private theorem FAddV9.step1_expDiff_toNat_eq_zero_of_swap (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1) :
    (FAddV9.step1 f a b).expDiff.toNat = 0 := by
  have hxy := FAddV9.step1_expXActual_eq_expYActual_of_swap f hf a b hswap
  have hdiff : (FAddV9.step1 f a b).expDiff = 0#(f.eBits) := by
    rw [FAddV9.step1_expDiff_eq, hxy, BitVec.sub_self]
  rw [hdiff]
  simp

theorem FAddV10.toV9Step1_subtract_eq (f : Format) (a b : BitVec f.width) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).subtract =
      (FAddV9.step1 f a b).subtract := rfl

private theorem FAddV10.toV9Step1_isSubnormalOrZeroA_eq (f : Format)
    (a b : BitVec f.width) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).isSubnormalOrZeroA =
      (FAddV9.step1 f a b).isSubnormalOrZeroA := rfl

private theorem FAddV10.toV9Step1_isSubnormalOrZeroB_eq (f : Format)
    (a b : BitVec f.width) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).isSubnormalOrZeroB =
      (FAddV9.step1 f a b).isSubnormalOrZeroB := rfl

private theorem FAddV9.step1_subtract_eq (f : Format) (a b : BitVec f.width) :
    (FAddV9.step1 f a b).subtract =
      ((FAddV9.step1 f a b).signA != (FAddV9.step1 f a b).signB) := by
  unfold FAddV9.step1 FAddV8.step1 FAddV7.step1
  rfl

private theorem FAddV10.toV9Step1_signX_eq_of_swap_sub_false (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)
    (hsub : (FAddV9.step1 f a b).subtract = false) :
    (FAddV9.step1 f a b).signX =
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).signX := by
  have hfields := FAddV10.step1_swap_fields f hf a b hswap
  rcases hfields with ⟨_, _, hsignA, hsignB⟩
  have hne : ((FAddV9.step1 f a b).signA != (FAddV9.step1 f a b).signB) = false := by
    rw [← FAddV9.step1_subtract_eq f a b]
    exact hsub
  have hAB : (FAddV9.step1 f a b).signA = (FAddV9.step1 f a b).signB :=
    FAddV10.bool_eq_of_ne_false hne
  rw [hsignA, hsignB]
  exact hAB.symm

private def FAddV10.farRel (f : Format) (s10 : FAddV10.Step1 f)
    (s9 : FAddV9.Step1 f) (rm : RoundingMode) : Prop :=
  (FAddV10.step2Far f s10 rm).resSign =
      (FAddV9.step2Far f s9 rm).resSign ∧
  (FAddV10.step2Far f s10 rm).resManFinal =
      (FAddV9.step2Far f s9 rm).resManFinal ∧
  (FAddV10.step2Far f s10 rm).expAdj =
      (FAddV9.step2Far f s9 rm).expAdj + BitVec.ofNat (f.eBits + 2) f.bias ∧
  (FAddV10.step2Far f s10 rm).roundBitAfterShift =
      (FAddV9.step2Far f s9 rm).roundBitAfterShift ∧
  (FAddV10.step2Far f s10 rm).stickyBitAfterShift =
      (FAddV9.step2Far f s9 rm).stickyBitAfterShift ∧
  (FAddV10.step2Far f s10 rm).overflow =
      decide (f.eMax < (FAddV9.step2Far f s9 rm).expAdj.toInt)

private theorem FAddV10.farRel_toV9_of_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FAddV10.farRel f (FAddV10.step1 f a b)
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm := by
  have hXwide : FAddV10.expXWide f (FAddV10.step1 f a b) =
      BitVec.signExtend (f.eBits + 2)
        (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expXActual +
        BitVec.ofNat (f.eBits + 2) f.bias := by
    rw [FAddV10.toV9Step1_expXActual_eq f hf a b]
    rw [FAddV10.expXWide_eq_v9_finite f hf a b ha hb]
    unfold FAddV9.expXWide
    rfl
  have hBounds : -((2 : Int) ^ (f.eBits - 1)) <
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expXActual.toInt := by
    rw [FAddV10.toV9Step1_expXActual_eq f hf a b]
    exact FAddV10.neg_pow_lt_of_eMin_le f
      (FAddV9.step1_expXActual_bounds f hf a b ha hb).1
  have hB1 := FAddV10.farBase_case1_bounds f hf a b ha hb
  have hB2 := FAddV10.farBase_case2_bounds f hf a b ha hb
  have hB3 := FAddV10.farBase_case3_bounds f hf a b ha hb
  unfold FAddV10.farRel
  exact FAddV10.step2Far_compare f hf (FAddV10.step1 f a b) rm
    hXwide hBounds hB1 hB2 hB3

private theorem FAddV10.farRel_of_not_swap (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hnot : ¬ ((f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)) :
    FAddV10.farRel f (FAddV10.step1 f a b) (FAddV9.step1 f a b) rm := by
  have h := FAddV10.farRel_toV9_of_finite f hf a b ha hb rm
  have hState := FAddV10.toV9Step1_eq_v9_step1_of_not_swap f hf a b hnot
  unfold FAddV10.farRel at h ⊢
  rw [hState] at h
  exact h

private theorem FAddV10.farRel_of_swap_add (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)
    (hsub : (FAddV9.step1 f a b).subtract = false) :
    FAddV10.farRel f (FAddV10.step1 f a b) (FAddV9.step1 f a b) rm := by
  have h := FAddV10.farRel_toV9_of_finite f hf a b ha hb rm
  have hfields := FAddV10.step1_swap_fields f hf a b hswap
  rcases hfields with ⟨hmx0, hmy0, hsignA, hsignB⟩
  have hsym : FAddV9.step2Far f (FAddV9.step1 f a b) rm =
      FAddV9.step2Far f (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm := by
    apply FAddV9.step2Far_eq_of_zero_add_swap f (FAddV9.step1 f a b)
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm
    · rw [FAddV10.toV9Step1_expDiff_eq f hf a b]
    · exact FAddV9.step1_expDiff_toNat_eq_zero_of_swap f hf a b hswap
    · exact hsub
    · rw [FAddV10.toV9Step1_subtract_eq]
      exact hsub
    · exact FAddV10.toV9Step1_signX_eq_of_swap_sub_false f hf a b hswap hsub
    · exact hmy0.symm
    · exact hmx0.symm
    · exact (FAddV10.toV9Step1_expXActual_eq f hf a b).symm
    · exact (FAddV10.toV9Step1_isSubnormalOrZeroA_eq f a b).symm
    · exact (FAddV10.toV9Step1_isSubnormalOrZeroB_eq f a b).symm
  unfold FAddV10.farRel at h ⊢
  rw [← hsym] at h
  exact h

theorem FAddV10.ofNat_toInt_of_lt_half {w : Nat} (n : Nat)
    (hn : 2 * n < 2 ^ w) :
    (BitVec.ofNat w n).toInt = (n : Int) := by
  rw [BitVec.toInt_ofNat']
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ w)
  · have hn0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg _
    have hpowpos : (0 : Int) < ((2 ^ w : Nat) : Int) := by
      exact_mod_cast Nat.two_pow_pos w
    omega
  · have hnI : ((2 * n : Nat) : Int) < ((2 ^ w : Nat) : Int) := by
      exact_mod_cast hn
    simpa [Int.mul_comm] using hnI

theorem FAddV10.two_pow_eBits_plus_two_mul (f : Format) :
    ((2 ^ (f.eBits + 2) : Nat) : Int) =
      4 * ((2 ^ f.eBits : Nat) : Int) := by
  have hNat : 2 ^ (f.eBits + 2) = 4 * 2 ^ f.eBits := by
    rw [Nat.pow_add]
    have h4 : (2 : Nat) ^ 2 = 4 := by decide
    rw [h4, Nat.mul_comm]
  rw [hNat]
  simp

private theorem FAddV10.signExtend_succ_eq (f : Format) (hf : f.Valid)
    (x : BitVec f.eBits) :
    BitVec.signExtend (f.eBits + 2)
        (BitVec.signExtend (f.eBits + 1) x +
          BitVec.ofNat (f.eBits + 1) 1) =
      BitVec.signExtend (f.eBits + 2) x +
        BitVec.ofNat (f.eBits + 2) 1 := by
  apply BitVec.eq_of_toInt_eq
  rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
    (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
  rw [FAddV6.toInt_signExtend_add_one (w := f.eBits)
    (by have := hf.1; omega) x]
  have hY : BitVec.signExtend (f.eBits + 2) x =
      BitVec.signExtend (f.eBits + 2) (BitVec.signExtend (f.eBits + 1) x) := by
    apply BitVec.eq_of_toInt_eq
    rw [toInt_signExtend_of_le (by have := hf.1; omega : 1 ≤ f.eBits)
      (by omega : f.eBits ≤ f.eBits + 2) x]
    rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
    rw [toInt_signExtend_of_le (by have := hf.1; omega : 1 ≤ f.eBits)
      (by omega : f.eBits ≤ f.eBits + 1) x]
  rw [hY]
  rw [FAddV6.signExtend_add_one_toInt f (BitVec.signExtend (f.eBits + 1) x)]
  rw [toInt_signExtend_of_le (by have := hf.1; omega : 1 ≤ f.eBits)
    (by omega : f.eBits ≤ f.eBits + 1) x]

theorem FAddV7.closeLeadingZeros_le_mBits (f : Format) (s : FAddV7.Step1 f) :
    FAddV7.closeLeadingZeros f s ≤ f.mBits := by
  unfold FAddV7.closeLeadingZeros
  omega

private theorem FAddV10.close_normal_exp_eq (f : Format) (hf : f.Valid)
    (expY : BitVec f.eBits) (leadingZeros : Nat)
    (hYlo : f.eMin ≤ expY.toInt) (hYhi : expY.toInt ≤ f.eMax)
    (hlz : leadingZeros ≤ f.mBits)
    (hnotsub : f.eMin ≤
      (FAddV3.closeExpNorm f expY leadingZeros).toInt) :
    BitVec.signExtend (f.eBits + 2)
        (BitVec.setWidth (f.eBits + 1)
          (FAddV3.closeExpNorm f expY leadingZeros)) =
      BitVec.signExtend (f.eBits + 2) expY -
        BitVec.ofNat (f.eBits + 2) leadingZeros := by
  have hEtoInt : (FAddV3.closeExpNorm f expY leadingZeros).toInt =
      expY.toInt - (leadingZeros : Int) := by
    exact FAddV3.close_expNorm_toInt f hf expY leadingZeros hYlo hYhi hlz
  have hEge : f.eMin ≤ (FAddV3.closeExpNorm f expY leadingZeros).toInt := hnotsub
  have hEle : (FAddV3.closeExpNorm f expY leadingZeros).toInt ≤ f.eMax := by
    rw [hEtoInt]
    have hlz0 : (0 : Int) ≤ (leadingZeros : Int) := Int.natCast_nonneg _
    omega
  have hbias := bias_intCast f
  have hPge2 : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
      (show 1 ≤ f.eBits - 1 by have := hf.1; omega)
    exact_mod_cast (by simpa using h : 2 ≤ 2 ^ (f.eBits - 1))
  have heMinEq : f.eMin = 2 - (2 : Int) ^ (f.eBits - 1) := by
    unfold Format.eMin
    omega
  have heMaxEq : f.eMax = (2 : Int) ^ (f.eBits - 1) - 1 := by
    simpa [Format.eMax] using hbias
  have hpowE := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
  have hpowBig := FAddV10.two_pow_eBits_plus_two_mul f
  have hEwlo : -((2 ^ f.eBits : Nat) : Int) ≤
      (FAddV3.closeExpNorm f expY leadingZeros).toInt := by
    have h := hEge
    rw [heMinEq] at h
    rw [hpowE]
    omega
  have hEwhi : (FAddV3.closeExpNorm f expY leadingZeros).toInt <
      ((2 ^ f.eBits : Nat) : Int) := by
    have h := hEle
    rw [heMaxEq] at h
    rw [hpowE]
    omega
  have hset : (BitVec.setWidth (f.eBits + 1)
      (FAddV3.closeExpNorm f expY leadingZeros)).toInt =
      (FAddV3.closeExpNorm f expY leadingZeros).toInt := by
    apply toInt_setWidth_eq
    · omega
    · have hmax := Nat.le_max_left f.eBits (log2Ceil (f.mBits + 2) + 1)
      exact Nat.succ_le_succ hmax
    · exact hEwlo
    · exact hEwhi
  have hlzLt : leadingZeros < 2 ^ f.eBits := by
    have h := hEge
    rw [hEtoInt, heMinEq] at h
    have hYhi' := hYhi
    rw [heMaxEq] at hYhi'
    have hInt : (leadingZeros : Int) < ((2 ^ f.eBits : Nat) : Int) := by
      rw [hpowE]
      omega
    exact_mod_cast hInt
  have hpowBig2 : 2 * leadingZeros < 2 ^ (f.eBits + 2) := by
    have h1 : 2 * leadingZeros < 2 ^ (f.eBits + 1) := by
      have hpow : 2 ^ f.eBits < 2 ^ (f.eBits + 1) :=
        Nat.pow_lt_pow_right (by omega : 1 < 2)
          (by omega : f.eBits < f.eBits + 1)
      omega
    have h2 : 2 ^ (f.eBits + 1) < 2 ^ (f.eBits + 2) :=
      Nat.pow_lt_pow_right (by omega : 1 < 2)
        (by omega : f.eBits + 1 < f.eBits + 2)
    omega
  have hyOf : (BitVec.ofNat (f.eBits + 2) leadingZeros).toInt =
      (leadingZeros : Int) :=
    FAddV10.ofNat_toInt_of_lt_half leadingZeros hpowBig2
  apply BitVec.eq_of_toInt_eq
  rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
    (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
  rw [hset, BitVec.toInt_sub]
  have hse : (BitVec.signExtend (f.eBits + 2) expY).toInt = expY.toInt :=
    toInt_signExtend_of_le (by have := hf.1; omega : 1 ≤ f.eBits)
      (by omega : f.eBits ≤ f.eBits + 2) expY
  rw [hse, hyOf, hEtoInt]
  symm
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
  · have hxlo : -((2 ^ f.eBits : Nat) : Int) ≤
        expY.toInt - (leadingZeros : Int) := by
      rw [← hEtoInt]
      exact hEwlo
    have hQpos : (0 : Int) < ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast Nat.two_pow_pos (f.eBits)
    rw [hpowBig]
    omega
  · have hxhi : expY.toInt - (leadingZeros : Int) <
        ((2 ^ f.eBits : Nat) : Int) := by
      rw [← hEtoInt]
      exact hEwhi
    have hQpos : (0 : Int) < ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast Nat.two_pow_pos (f.eBits)
    rw [hpowBig]
    omega

private theorem FAddV10.closeResExp_eq_v9
    (f : Format) (hf : f.Valid)
    (s10 : FAddV10.Step1 f) (rm : RoundingMode)
    (hYwide : BitVec.zeroExtend (f.eBits + 2) s10.expYBiased =
      BitVec.signExtend (f.eBits + 2)
        (FAddV10.toV9Step1 f s10).expYActual +
        BitVec.ofNat (f.eBits + 2) f.bias)
    (hYlo : f.eMin ≤ (FAddV10.toV9Step1 f s10).expYActual.toInt)
    (hYhi : (FAddV10.toV9Step1 f s10).expYActual.toInt ≤ f.eMax) :
    FAddV10.closeResExp f s10 rm =
      BitVec.signExtend (f.eBits + 2)
        (FAddV9.step2Close f (FAddV10.toV9Step1 f s10) rm).resExp +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  have hYB : BitVec.setWidth (f.eBits + 2) s10.expYBiased =
      BitVec.signExtend (f.eBits + 2)
        (FAddV10.toV9Step1 f s10).expYActual +
        BitVec.ofNat (f.eBits + 2) f.bias := by
    simpa [BitVec.zeroExtend] using hYwide
  unfold FAddV10.closeResExp
  unfold FAddV9.step2Close FAddV8.step2Close FAddV7.step2Close
  unfold FAddV7.closeResExp FAddV7.closeExpNorm
  dsimp only
  by_cases hZero : FAddV7.closeSumIsZero f (FAddV10.toV9Step1 f s10) = true
  · simp [hZero]
    exact FAddV10.bothSubnormal_zero_eq f hf
  · simp [hZero]
    by_cases hTop : FAddV7.closeTopOne f (FAddV10.toV9Step1 f s10) = true
    · simp [hTop]
      rw [hYB, FAddV10.signExtend_succ_eq f hf
        (FAddV10.toV9Step1 f s10).expYActual]
      ac_rfl
    · simp [hTop]
      by_cases hOut : FAddV7.closeOutputSubnormal f (FAddV10.toV9Step1 f s10) = true
      · simp [hOut]
        exact FAddV10.bothSubnormal_zero_eq f hf
      · have hOutF : FAddV7.closeOutputSubnormal f (FAddV10.toV9Step1 f s10) = false :=
          FAddV10.bool_eq_false_of_ne_true hOut
        simp [hOut]
        have hnotlt : ¬
            (FAddV3.closeExpNorm f (FAddV10.toV9Step1 f s10).expYActual
              (FAddV7.closeLeadingZeros f (FAddV10.toV9Step1 f s10))).toInt < f.eMin := by
          have h := hOutF
          unfold FAddV7.closeOutputSubnormal FAddV3.closeOutputSubnormal at h
          simpa using h
        have hnotsub : f.eMin ≤
            (FAddV3.closeExpNorm f (FAddV10.toV9Step1 f s10).expYActual
              (FAddV7.closeLeadingZeros f (FAddV10.toV9Step1 f s10))).toInt := by
          omega
        have hlz := FAddV7.closeLeadingZeros_le_mBits f (FAddV10.toV9Step1 f s10)
        rw [hYB, FAddV10.close_normal_exp_eq f hf
          (FAddV10.toV9Step1 f s10).expYActual
          (FAddV7.closeLeadingZeros f (FAddV10.toV9Step1 f s10))
          hYlo hYhi hlz hnotsub]
        rw [FAddV10.bitvec_add_sub_comm]

private theorem FAddV10.closeResExp_eq_v9_of_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FAddV10.closeResExp f (FAddV10.step1 f a b) rm =
      BitVec.signExtend (f.eBits + 2)
        (FAddV9.step2Close f
          (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm).resExp +
        BitVec.ofNat (f.eBits + 2) f.bias := by
  have hYwide : BitVec.zeroExtend (f.eBits + 2) (FAddV10.step1 f a b).expYBiased =
      BitVec.signExtend (f.eBits + 2)
        (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expYActual +
        BitVec.ofNat (f.eBits + 2) f.bias := by
    rw [FAddV10.toV9Step1_expYActual_eq f hf a b]
    exact FAddV10.expYWide_eq_v9_finite f hf a b ha hb
  have hBnds := FAddV9.step1_expYActual_bounds f hf a b ha hb
  have hBnds' : f.eMin ≤
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expYActual.toInt ∧
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expYActual.toInt ≤ f.eMax := by
    rw [FAddV10.toV9Step1_expYActual_eq f hf a b]
    exact hBnds
  exact FAddV10.closeResExp_eq_v9 f hf (FAddV10.step1 f a b) rm
    hYwide hBnds'.1 hBnds'.2

private theorem FAddV10.bool_eq_not_of_ne_true {a b : Bool} (h : (a != b) = true) :
    a = !b := by
  cases a <;> cases b <;> simp_all

private theorem FAddV10.toV9Step1_signX_eq_neg_of_swap_sub_true (f : Format)
    (hf : f.Valid) (a b : BitVec f.width)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)
    (hsub : (FAddV9.step1 f a b).subtract = true) :
    (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).signX =
      !(FAddV9.step1 f a b).signX := by
  have hfields := FAddV10.step1_swap_fields f hf a b hswap
  rcases hfields with ⟨_, _, hsignA, hsignB⟩
  have hne : ((FAddV9.step1 f a b).signA != (FAddV9.step1 f a b).signB) = true := by
    rw [← FAddV9.step1_subtract_eq f a b]
    exact hsub
  have hA := FAddV10.bool_eq_not_of_ne_true hne
  rw [hsignA, hsignB]
  exact hA

private def FAddV10.closeRel (f : Format) (s10 : FAddV10.Step1 f)
    (s9 : FAddV9.Step1 f) (rm : RoundingMode) : Prop :=
  (FAddV10.step2Close f s10 rm).resSign =
      (FAddV9.step2Close f s9 rm).resSign ∧
  (FAddV10.step2Close f s10 rm).resMan =
      (FAddV9.step2Close f s9 rm).resMan ∧
  (FAddV10.step2Close f s10 rm).resExp =
      BitVec.signExtend (f.eBits + 2)
        (FAddV9.step2Close f s9 rm).resExp +
        BitVec.ofNat (f.eBits + 2) f.bias ∧
  (FAddV10.step2Close f s10 rm).roundBitAfterShift =
      (FAddV9.step2Close f s9 rm).roundBitAfterShift ∧
  (FAddV10.step2Close f s10 rm).stickyBitAfterShift =
      (FAddV9.step2Close f s9 rm).stickyBitAfterShift

private theorem FAddV10.closeRel_toV9_of_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FAddV10.closeRel f (FAddV10.step1 f a b)
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm := by
  unfold FAddV10.closeRel
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  exact FAddV10.closeResExp_eq_v9_of_finite f hf a b ha hb rm

private theorem FAddV10.closeRel_of_not_swap (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hnot : ¬ ((f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)) :
    FAddV10.closeRel f (FAddV10.step1 f a b) (FAddV9.step1 f a b) rm := by
  have h := FAddV10.closeRel_toV9_of_finite f hf a b ha hb rm
  have hState := FAddV10.toV9Step1_eq_v9_step1_of_not_swap f hf a b hnot
  unfold FAddV10.closeRel at h ⊢
  rw [hState] at h
  exact h

private theorem FAddV10.closeRel_of_swap_sub (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)
    (hsub : (FAddV9.step1 f a b).subtract = true) :
    FAddV10.closeRel f (FAddV10.step1 f a b) (FAddV9.step1 f a b) rm := by
  have h := FAddV10.closeRel_toV9_of_finite f hf a b ha hb rm
  have hfields := FAddV10.step1_swap_fields f hf a b hswap
  rcases hfields with ⟨hmx0, hmy0, hsignA, hsignB⟩
  have hd : (FAddV9.step1 f a b).expDiff.toNat = 0 :=
    FAddV9.step1_expDiff_toNat_eq_zero_of_swap f hf a b hswap
  have hd' : (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expDiff.toNat = 0 := by
    rw [FAddV10.toV9Step1_expDiff_eq f hf a b]
    exact hd
  have hsub' : (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).subtract = true := by
    rw [FAddV10.toV9Step1_subtract_eq f a b]
    exact hsub
  have hSign : (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).signX =
      !(FAddV9.step1 f a b).signX :=
    FAddV10.toV9Step1_signX_eq_neg_of_swap_sub_true f hf a b hswap hsub
  have hEY : (FAddV10.toV9Step1 f (FAddV10.step1 f a b)).expYActual =
      (FAddV9.step1 f a b).expYActual :=
    FAddV10.toV9Step1_expYActual_eq f hf a b
  have hResSign : FAddV7.closeResSign f (FAddV9.step1 f a b) rm =
      FAddV7.closeResSign f (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm :=
    FAddV10.closeResSign_eq_of_zero_swap f (FAddV9.step1 f a b)
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm hd hd' hsub hsub' hmx0 hmy0 hSign
  have hResMan : FAddV7.closeResMan f (FAddV9.step1 f a b) rm =
      FAddV7.closeResMan f (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm :=
    FAddV10.closeResMan_eq_of_zero_swap f (FAddV9.step1 f a b)
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) rm hd hd' hsub hsub' hmx0 hmy0 hSign hEY
  have hResExp : FAddV7.closeResExp f (FAddV9.step1 f a b) =
      FAddV7.closeResExp f (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) :=
    FAddV10.closeResExp_eq_of_zero_swap f (FAddV9.step1 f a b)
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) hd hd' hmx0 hmy0 hEY
  have hRound : FAddV7.closeRoundBitAfterShift f (FAddV9.step1 f a b) =
      FAddV7.closeRoundBitAfterShift f (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) :=
    FAddV10.closeRoundBit_eq_of_zero_swap f (FAddV9.step1 f a b)
      (FAddV10.toV9Step1 f (FAddV10.step1 f a b)) hd hd' hmx0 hmy0
  unfold FAddV10.closeRel at h ⊢
  unfold FAddV9.step2Close FAddV8.step2Close FAddV7.step2Close at h ⊢
  dsimp only at h ⊢
  rw [← hResSign] at h
  rw [← hResMan] at h
  rw [← hResExp] at h
  rw [← hRound] at h
  exact h

private theorem FAddV10.toNat_eq_toInt_toNat_of_nonneg {w : Nat} (x : BitVec w)
    (h : 0 ≤ x.toInt) : x.toNat = x.toInt.toNat := by
  by_cases h2 : 2 * x.toNat < 2 ^ w
  · rw [BitVec.toInt_eq_toNat_of_lt h2]
    simp
  · have hx' : (x.toNat : Int) < ((2 ^ w : Nat) : Int) := by
      exact_mod_cast x.isLt
    have hform : x.toInt = (x.toNat : Int) - ((2 ^ w : Nat) : Int) := by
      unfold BitVec.toInt
      simp [h2]
    rw [hform] at h
    omega

private theorem FAddV10.toNat_lt_two_pow_of_toInt_nonneg_lt {w k : Nat}
    (x : BitVec w) (h0 : 0 ≤ x.toInt)
    (hlt : x.toInt < ((2 ^ k : Nat) : Int)) :
    x.toNat < 2 ^ k := by
  rw [FAddV10.toNat_eq_toInt_toNat_of_nonneg x h0]
  have hcast : ((x.toInt.toNat : Nat) : Int) = x.toInt := Int.toNat_of_nonneg h0
  have hInt : ((x.toInt.toNat : Nat) : Int) < ((2 ^ k : Nat) : Int) := by
    rw [hcast]
    exact hlt
  exact_mod_cast hInt

private theorem FAddV7.closeSumAbsolute_toNat_lt_two_pow_of_expDiff_zero
    (f : Format) (s : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0) :
    (FAddV7.closeSumAbsolute f s).toNat < 2 ^ (f.mBits + 1) := by
  let X := s.manXActual.toNat
  let Y := s.manYActual.toNat
  have hXlt : X < 2 ^ (f.mBits + 1) := s.manXActual.isLt
  have hYlt : Y < 2 ^ (f.mBits + 1) := s.manYActual.isLt
  have hneg := FAddV10.closeSumNegative_eq_decide_lt_of_zero f s hd
  have hsum1 := FAddV10.closeSum1_toInt_of_zero f s hd
  have hsum2 := FAddV10.closeSum2_toInt_of_zero f s hd
  have hpow : 2 ^ (f.mBits + 1) ≤ 2 ^ (f.mBits + 2) :=
    Nat.pow_le_pow_right (by omega : 0 < 2)
      (by omega : f.mBits + 1 ≤ f.mBits + 2)
  unfold FAddV7.closeSumAbsolute
  by_cases hlt : X < Y
  · have hltRaw : s.manXActual.toNat < s.manYActual.toNat := by
      simpa [X, Y] using hlt
    have hnegT : FAddV7.closeSumNegative f s = true := by
      rw [hneg]
      simp [hltRaw]
    simp [hnegT]
    have hInt : (FAddV7.closeSum2 f s).toInt = (Y : Int) - (X : Int) := hsum2
    have h0 : 0 ≤ (FAddV7.closeSum2 f s).toInt := by
      rw [hInt]
      have hX0 : (0 : Int) ≤ (X : Int) := Int.natCast_nonneg _
      have hYX : (X : Int) < (Y : Int) := by exact_mod_cast hlt
      omega
    have hlt2 : (FAddV7.closeSum2 f s).toInt <
        ((2 ^ (f.mBits + 1) : Nat) : Int) := by
      rw [hInt]
      have hYI : (Y : Int) < ((2 ^ (f.mBits + 1) : Nat) : Int) := by
        exact_mod_cast hYlt
      have hX0 : (0 : Int) ≤ (X : Int) := Int.natCast_nonneg _
      omega
    have htoNatLt := FAddV10.toNat_lt_two_pow_of_toInt_nonneg_lt
      (FAddV7.closeSum2 f s) h0 hlt2
    rw [Nat.mod_eq_of_lt (by omega : (FAddV7.closeSum2 f s).toNat <
        2 ^ (f.mBits + 2))]
    exact htoNatLt
  · have hltRaw : ¬ s.manXActual.toNat < s.manYActual.toNat := by
      simpa [X, Y] using hlt
    have hnegF : FAddV7.closeSumNegative f s = false := by
      rw [hneg]
      simp [hltRaw]
    simp [hnegF]
    have hInt : (FAddV7.closeSum1 f s).toInt = (X : Int) - (Y : Int) := hsum1
    have hYXnat : Y ≤ X := by omega
    have hYX : (Y : Int) ≤ (X : Int) := by exact_mod_cast hYXnat
    have h0 : 0 ≤ (FAddV7.closeSum1 f s).toInt := by
      rw [hInt]
      omega
    have hlt2 : (FAddV7.closeSum1 f s).toInt <
        ((2 ^ (f.mBits + 1) : Nat) : Int) := by
      rw [hInt]
      have hXI : (X : Int) < ((2 ^ (f.mBits + 1) : Nat) : Int) := by
        exact_mod_cast hXlt
      have hY0 : (0 : Int) ≤ (Y : Int) := Int.natCast_nonneg _
      omega
    have htoNatLt := FAddV10.toNat_lt_two_pow_of_toInt_nonneg_lt
      (FAddV7.closeSum1 f s) h0 hlt2
    rw [Nat.mod_eq_of_lt (by omega : (FAddV7.closeSum1 f s).toNat <
        2 ^ (f.mBits + 2))]
    exact htoNatLt

private theorem FAddV7.closeTopOne_eq_false_of_expDiff_zero
    (f : Format) (s : FAddV7.Step1 f) (hd : s.expDiff.toNat = 0) :
    FAddV7.closeTopOne f s = false := by
  unfold FAddV7.closeTopOne
  exact FAddV6.getLsbD_false_of_toNat_lt _
    (f.mBits + 1)
    (FAddV7.closeSumAbsolute_toNat_lt_two_pow_of_expDiff_zero f s hd)

private theorem FAddV9.step1_expYActual_le_expXActual_of_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FAddV9.step1 f a b).expYActual.toInt ≤ (FAddV9.step1 f a b).expXActual.toInt := by
  have h7 := FAddV7.step1_nonzero_eq f a b ha hb
  rcases h7 with ⟨_, _, _, _, hexpX, hexpY, _, _, _, _, _⟩
  change (FAddV7.step1 f a b).expYActual.toInt ≤
    (FAddV7.step1 f a b).expXActual.toInt
  rw [hexpX, hexpY, FAddV6.step1_expX f a b, FAddV6.step1_expY f a b]
  exact FAddV3.sortOperands_exp_order f hf a b ha hb

private theorem FAddV10.close_normal_setWidth_toInt_le (f : Format) (hf : f.Valid)
    (expY : BitVec f.eBits) (leadingZeros : Nat)
    (hYlo : f.eMin ≤ expY.toInt) (hYhi : expY.toInt ≤ f.eMax)
    (hlz : leadingZeros ≤ f.mBits)
    (hnotsub : f.eMin ≤
      (FAddV3.closeExpNorm f expY leadingZeros).toInt) :
    (BitVec.signExtend (f.eBits + 2)
        (BitVec.setWidth (f.eBits + 1)
          (FAddV3.closeExpNorm f expY leadingZeros))).toInt ≤ f.eMax := by
  have hEtoInt : (FAddV3.closeExpNorm f expY leadingZeros).toInt =
      expY.toInt - (leadingZeros : Int) := by
    exact FAddV3.close_expNorm_toInt f hf expY leadingZeros hYlo hYhi hlz
  have hEge : f.eMin ≤ (FAddV3.closeExpNorm f expY leadingZeros).toInt := hnotsub
  have hEle : (FAddV3.closeExpNorm f expY leadingZeros).toInt ≤ f.eMax := by
    rw [hEtoInt]
    have hlz0 : (0 : Int) ≤ (leadingZeros : Int) := Int.natCast_nonneg _
    omega
  have hbias := bias_intCast f
  have hPge2 : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
      (show 1 ≤ f.eBits - 1 by have := hf.1; omega)
    exact_mod_cast (by simpa using h : 2 ≤ 2 ^ (f.eBits - 1))
  have heMinEq : f.eMin = 2 - (2 : Int) ^ (f.eBits - 1) := by
    unfold Format.eMin
    omega
  have heMaxEq : f.eMax = (2 : Int) ^ (f.eBits - 1) - 1 := by
    simpa [Format.eMax] using hbias
  have hpowE := two_pow_intCast_eq_mul f.eBits (by have := hf.1; omega)
  have hEwlo : -((2 ^ f.eBits : Nat) : Int) ≤
      (FAddV3.closeExpNorm f expY leadingZeros).toInt := by
    have h := hEge
    rw [heMinEq] at h
    rw [hpowE]
    omega
  have hEwhi : (FAddV3.closeExpNorm f expY leadingZeros).toInt <
      ((2 ^ f.eBits : Nat) : Int) := by
    have h := hEle
    rw [heMaxEq] at h
    rw [hpowE]
    omega
  have hset : (BitVec.setWidth (f.eBits + 1)
      (FAddV3.closeExpNorm f expY leadingZeros)).toInt =
      (FAddV3.closeExpNorm f expY leadingZeros).toInt := by
    apply toInt_setWidth_eq
    · omega
    · have hmax := Nat.le_max_left f.eBits (log2Ceil (f.mBits + 2) + 1)
      exact Nat.succ_le_succ hmax
    · exact hEwlo
    · exact hEwhi
  rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
    (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
  rw [hset]
  exact hEle

private theorem FAddV10.v9_close_neg_bias_toInt (f : Format) (hf : f.Valid) :
    (BitVec.signExtend (f.eBits + 2)
      (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))).toInt =
      -(f.bias : Int) := by
  rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
    (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
  exact FAddV4.wideMinusBias_toInt f hf

private theorem FAddV10.v9_close_top_toInt (f : Format) (hf : f.Valid)
    (s : FAddV7.Step1 f) :
    (BitVec.signExtend (f.eBits + 2)
      (BitVec.signExtend (f.eBits + 1) s.expYActual +
        BitVec.ofNat (f.eBits + 1) 1)).toInt = s.expYActual.toInt + 1 := by
  rw [toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
    (by omega : f.eBits + 1 ≤ f.eBits + 2) _]
  exact FAddV6.toInt_signExtend_add_one (w := f.eBits)
    (by have := hf.1; omega) s.expYActual

private theorem FAddV9.step1_closeExp_le_eMax (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hd1 : (FAddV9.step1 f a b).expDiff.toNat ≤ 1)
    (rm : RoundingMode) :
    (BitVec.signExtend (f.eBits + 2)
      (FAddV9.step2Close f (FAddV9.step1 f a b) rm).resExp).toInt ≤ f.eMax := by
  unfold FAddV9.step2Close FAddV8.step2Close FAddV7.step2Close
  unfold FAddV7.closeResExp FAddV7.closeExpNorm
  dsimp only
  have hYb := FAddV9.step1_expYActual_bounds f hf a b ha hb
  have hbias := bias_intCast f
  have hPge2 : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
      (show 1 ≤ f.eBits - 1 by have := hf.1; omega)
    exact_mod_cast (by simpa using h : 2 ≤ 2 ^ (f.eBits - 1))
  have hnegBiasLe : -(f.bias : Int) ≤ f.eMax := by
    unfold Format.eMax
    omega
  by_cases hZero : FAddV7.closeSumIsZero f (FAddV9.step1 f a b) = true
  · simp [hZero]
    rw [FAddV10.v9_close_neg_bias_toInt f hf]
    exact hnegBiasLe
  · simp [hZero]
    by_cases hTop : FAddV7.closeTopOne f (FAddV9.step1 f a b) = true
    · simp [hTop]
      rw [FAddV10.v9_close_top_toInt f hf (FAddV9.step1 f a b)]
      have hdne : (FAddV9.step1 f a b).expDiff.toNat ≠ 0 := by
        intro hd0
        have hfalse := FAddV7.closeTopOne_eq_false_of_expDiff_zero f
          (FAddV9.step1 f a b) hd0
        rw [hfalse] at hTop
        simp at hTop
      have hdEq : (FAddV9.step1 f a b).expDiff.toNat = 1 := by omega
      have hXYne : (FAddV9.step1 f a b).expXActual ≠
          (FAddV9.step1 f a b).expYActual := by
        intro hxy
        have hdiff : (FAddV9.step1 f a b).expDiff = 0#(f.eBits) := by
          rw [FAddV9.step1_expDiff_eq f a b, hxy, BitVec.sub_self]
        have h0 : (FAddV9.step1 f a b).expDiff.toNat = 0 := by
          rw [hdiff]
          simp
        omega
      have hneInt : (FAddV9.step1 f a b).expXActual.toInt ≠
          (FAddV9.step1 f a b).expYActual.toInt := by
        intro h
        exact hXYne (BitVec.toInt_inj.mp h)
      have hord := FAddV9.step1_expYActual_le_expXActual_of_finite f hf a b ha hb
      have hxLe := (FAddV9.step1_expXActual_bounds f hf a b ha hb).2
      omega
    · simp [hTop]
      by_cases hOut : FAddV7.closeOutputSubnormal f (FAddV9.step1 f a b) = true
      · simp [hOut]
        rw [FAddV10.v9_close_neg_bias_toInt f hf]
        exact hnegBiasLe
      · simp [hOut]
        have hOutF : FAddV7.closeOutputSubnormal f (FAddV9.step1 f a b) = false :=
          FAddV10.bool_eq_false_of_ne_true hOut
        have hnotlt : ¬
            (FAddV3.closeExpNorm f (FAddV9.step1 f a b).expYActual
              (FAddV7.closeLeadingZeros f (FAddV9.step1 f a b))).toInt < f.eMin := by
          have h := hOutF
          unfold FAddV7.closeOutputSubnormal FAddV3.closeOutputSubnormal at h
          simpa using h
        have hnotsub : f.eMin ≤
            (FAddV3.closeExpNorm f (FAddV9.step1 f a b).expYActual
              (FAddV7.closeLeadingZeros f (FAddV9.step1 f a b))).toInt := by
          omega
        have hlz := FAddV7.closeLeadingZeros_le_mBits f (FAddV9.step1 f a b)
        exact FAddV10.close_normal_setWidth_toInt_le f hf
          (FAddV9.step1 f a b).expYActual
          (FAddV7.closeLeadingZeros f (FAddV9.step1 f a b))
          hYb.1 hYb.2 hlz hnotsub

private theorem FAddV10.ofInt_bias_eq_ofNat (f : Format) (hf : f.Valid) :
    BitVec.ofInt (f.eBits + 2) (f.bias : Int) =
      BitVec.ofNat (f.eBits + 2) f.bias := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, FAddV10.ofNat_bias_toInt_wide f hf]
  have hb := bias_intCast f
  have hP : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
      (show 1 ≤ f.eBits - 1 by have := hf.1; omega)
    exact_mod_cast (by simpa using h : 2 ≤ 2 ^ (f.eBits - 1))
  have hpowBig := FAddV10.two_pow_eBits_plus_two_eq f hf
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
  · rw [hpowBig]
    omega
  · rw [hpowBig]
    omega

private theorem FAddV10.overflowExp_eq_v8 (f : Format) (st10 : FAddV10.Step3 f)
    (st9 : FAddV8.Step3 f) (rm : RoundingMode)
    (hSign : st10.resSign = st9.resSign) :
    FAddV10.overflowExp f st10 rm = FAddV8.overflowExp f st9 rm := by
  unfold FAddV10.overflowExp FAddV8.overflowExp
  rw [hSign]

private theorem FAddV10.overflowMan_eq_v8 (f : Format) (st10 : FAddV10.Step3 f)
    (st9 : FAddV8.Step3 f) (rm : RoundingMode)
    (hSign : st10.resSign = st9.resSign) :
    FAddV10.overflowMan f st10 rm = FAddV8.overflowMan f st9 rm := by
  unfold FAddV10.overflowMan FAddV8.overflowMan
  rw [hSign]

private theorem FAddV10.finiteExp_eq_v8 (f : Format) (hf : f.Valid)
    (st10 : FAddV10.Step3 f) (st9 : FAddV8.Step3 f) (rm : RoundingMode)
    (hSign : st10.resSign = st9.resSign)
    (hExp : st10.expAdj = st9.expAdj + BitVec.ofNat (f.eBits + 2) f.bias)
    (hOv : st10.overflow = FAddV8.finiteOverflow f st9) :
    FAddV10.finiteExp f st10 rm = FAddV8.finiteExp f st9 rm := by
  unfold FAddV10.finiteExp FAddV8.finiteExp
  rw [hOv]
  by_cases h : FAddV8.finiteOverflow f st9 = true
  · simp [h, FAddV10.overflowExp_eq_v8 f st10 st9 rm hSign]
  · have hfalse : FAddV8.finiteOverflow f st9 = false := by
      cases h' : FAddV8.finiteOverflow f st9 <;> simp_all
    simp [hfalse]
    rw [hExp, ← FAddV10.ofInt_bias_eq_ofNat f hf]

private theorem FAddV10.finiteMan_eq_v8 (f : Format) (st10 : FAddV10.Step3 f)
    (st9 : FAddV8.Step3 f) (rm : RoundingMode)
    (hSign : st10.resSign = st9.resSign)
    (hMan : st10.resManFinal = st9.resManFinal)
    (hOv : st10.overflow = FAddV8.finiteOverflow f st9) :
    FAddV10.finiteMan f st10 rm = FAddV8.finiteMan f st9 rm := by
  unfold FAddV10.finiteMan FAddV8.finiteMan
  rw [hOv]
  by_cases h : FAddV8.finiteOverflow f st9 = true
  · simp [h, FAddV10.overflowMan_eq_v8 f st10 st9 rm hSign]
  · have hfalse : FAddV8.finiteOverflow f st9 = false := by
      cases h' : FAddV8.finiteOverflow f st9 <;> simp_all
    simp [hfalse, hMan]

private theorem FAddV10.finiteFlags_eq_v8 (f : Format) (st10 : FAddV10.Step3 f)
    (st9 : FAddV8.Step3 f)
    (hRound : st10.roundBitAfterShift = st9.roundBitAfterShift)
    (hSticky : st10.stickyBitAfterShift = st9.stickyBitAfterShift)
    (hOv : st10.overflow = FAddV8.finiteOverflow f st9) :
    FAddV10.finiteFlags f st10 = FAddV8.finiteFlags f st9 := by
  unfold FAddV10.finiteFlags FAddV8.finiteFlags
  rw [hRound, hSticky, hOv]

private theorem FAddV10.finiteRes_eq_v8 (f : Format) (hf : f.Valid)
    (st10 : FAddV10.Step3 f) (st9 : FAddV8.Step3 f) (rm : RoundingMode)
    (hSign : st10.resSign = st9.resSign)
    (hMan : st10.resManFinal = st9.resManFinal)
    (hExp : st10.expAdj = st9.expAdj + BitVec.ofNat (f.eBits + 2) f.bias)
    (hOv : st10.overflow = FAddV8.finiteOverflow f st9) :
    FAddV10.finiteRes f st10 rm = FAddV8.finiteRes f st9 rm := by
  unfold FAddV10.finiteRes FAddV8.finiteRes
  rw [FAddV10.finiteExp_eq_v8 f hf st10 st9 rm hSign hExp hOv,
    FAddV10.finiteMan_eq_v8 f st10 st9 rm hSign hMan hOv, hSign]

theorem FAddV10.step1_expDiff_eq_v9 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    (FAddV10.step1 f a b).expDiff = (FAddV9.step1 f a b).expDiff := by
  rw [← FAddV10.toV9Step1_expDiff_eq f hf a b]
  rfl

theorem FAddV10.step1_subtract_eq_v9 (f : Format) (a b : BitVec f.width) :
    (FAddV10.step1 f a b).subtract = (FAddV9.step1 f a b).subtract := by
  rw [← FAddV10.toV9Step1_subtract_eq f a b]
  rfl

private theorem FAddV10.step3_useFar_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (far10 : FAddV10.Far f) (close10 : FAddV10.Close f)
    (far9 : FAddV9.Far f) (close9 : FAddV9.Close f) :
    (FAddV10.step3 f (FAddV10.step1 f a b) far10 close10).useFar =
      (FAddV9.step3 f (FAddV9.step1 f a b) far9 close9).useFar := by
  have hExpDiff := FAddV10.step1_expDiff_eq_v9 f hf a b
  have hSubtract := FAddV10.step1_subtract_eq_v9 f a b
  unfold FAddV10.step3 FAddV9.step3
  dsimp only
  rw [hExpDiff, hSubtract]

private def FAddV10.step3Rel (f : Format) (st10 : FAddV10.Step3 f)
    (st9 : FAddV8.Step3 f) : Prop :=
  st10.useFar = st9.useFar ∧
  st10.resSign = st9.resSign ∧
  st10.resManFinal = st9.resManFinal ∧
  st10.expAdj = st9.expAdj + BitVec.ofNat (f.eBits + 2) f.bias ∧
  st10.roundBitAfterShift = st9.roundBitAfterShift ∧
  st10.stickyBitAfterShift = st9.stickyBitAfterShift ∧
  st10.overflow = FAddV8.finiteOverflow f st9

private theorem FAddV10.step3Rel_of_useFar
    (f : Format) (s10 : FAddV10.Step1 f) (s9 : FAddV9.Step1 f)
    (rm : RoundingMode)
    (hUse10 : (FAddV10.step3 f s10
      (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).useFar = true)
    (hUse9 : (FAddV9.step3 f s9
      (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).useFar = true)
    (hFar : FAddV10.farRel f s10 s9 rm) :
    FAddV10.step3Rel f
      (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm))
      (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)) := by
  have hcond10 : (decide (2 ≤ s10.expDiff.toNat) || !s10.subtract) = true := by
    have h := hUse10
    unfold FAddV10.step3 at h
    simpa using h
  have hcond9 : (decide (2 ≤ s9.expDiff.toNat) || !s9.subtract) = true := by
    have h := hUse9
    unfold FAddV9.step3 at h
    simpa using h
  rcases hFar with ⟨hSign, hMan, hExp, hRound, hSticky, hOv⟩
  unfold FAddV10.step3Rel
  refine ⟨hUse10.trans hUse9.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).resSign =
        (FAddV10.step2Far f s10 rm).resSign := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).resSign =
        (FAddV9.step2Far f s9 rm).resSign := by
      simp [FAddV9.step3, hcond9]
    rw [h10, h9, hSign]
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).resManFinal =
        (FAddV10.step2Far f s10 rm).resManFinal := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).resManFinal =
        (FAddV9.step2Far f s9 rm).resManFinal := by
      simp [FAddV9.step3, hcond9]
    rw [h10, h9, hMan]
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).expAdj =
        (FAddV10.step2Far f s10 rm).expAdj := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).expAdj =
        (FAddV9.step2Far f s9 rm).expAdj := by
      simp [FAddV9.step3, hcond9]
    rw [h10, h9, hExp]
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).roundBitAfterShift =
        (FAddV10.step2Far f s10 rm).roundBitAfterShift := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).roundBitAfterShift =
        (FAddV9.step2Far f s9 rm).roundBitAfterShift := by
      simp [FAddV9.step3, hcond9]
    rw [h10, h9, hRound]
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).stickyBitAfterShift =
        (FAddV10.step2Far f s10 rm).stickyBitAfterShift := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).stickyBitAfterShift =
        (FAddV9.step2Far f s9 rm).stickyBitAfterShift := by
      simp [FAddV9.step3, hcond9]
    rw [h10, h9, hSticky]
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).overflow =
        (FAddV10.step2Far f s10 rm).overflow := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).expAdj =
        (FAddV9.step2Far f s9 rm).expAdj := by
      simp [FAddV9.step3, hcond9]
    rw [h10]
    change (FAddV10.step2Far f s10 rm).overflow =
      decide (f.eMax < (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).expAdj.toInt)
    rw [h9, hOv]

private theorem FAddV10.step3Rel_of_useClose
    (f : Format) (s10 : FAddV10.Step1 f) (s9 : FAddV9.Step1 f)
    (rm : RoundingMode)
    (hUse10 : (FAddV10.step3 f s10
      (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).useFar = false)
    (hUse9 : (FAddV9.step3 f s9
      (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).useFar = false)
    (hClose : FAddV10.closeRel f s10 s9 rm)
    (hNoOv : FAddV8.finiteOverflow f
      (FAddV9.step3 f s9 (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)) = false) :
    FAddV10.step3Rel f
      (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm))
      (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)) := by
  have hcond10 : (decide (2 ≤ s10.expDiff.toNat) || !s10.subtract) = false := by
    have h := hUse10
    unfold FAddV10.step3 at h
    simpa using h
  have hcond9 : (decide (2 ≤ s9.expDiff.toNat) || !s9.subtract) = false := by
    have h := hUse9
    unfold FAddV9.step3 at h
    simpa using h
  rcases hClose with ⟨hSign, hMan, hExp, hRound, hSticky⟩
  unfold FAddV10.step3Rel
  refine ⟨hUse10.trans hUse9.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).resSign =
        (FAddV10.step2Close f s10 rm).resSign := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).resSign =
        (FAddV9.step2Close f s9 rm).resSign := by
      simp [FAddV9.step3, hcond9]
    rw [h10, h9, hSign]
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).resManFinal =
        (FAddV10.step2Close f s10 rm).resMan := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).resManFinal =
        (FAddV9.step2Close f s9 rm).resMan := by
      simp [FAddV9.step3, hcond9]
    rw [h10, h9, hMan]
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).expAdj =
        (FAddV10.step2Close f s10 rm).resExp := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).expAdj =
        BitVec.signExtend (f.eBits + 2)
          (FAddV9.step2Close f s9 rm).resExp := by
      simp [FAddV9.step3, hcond9]
    rw [h10, h9, hExp]
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).roundBitAfterShift =
        (FAddV10.step2Close f s10 rm).roundBitAfterShift := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).roundBitAfterShift =
        (FAddV9.step2Close f s9 rm).roundBitAfterShift := by
      simp [FAddV9.step3, hcond9]
    rw [h10, h9, hRound]
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).stickyBitAfterShift =
        (FAddV10.step2Close f s10 rm).stickyBitAfterShift := by
      simp [FAddV10.step3, hcond10]
    have h9 : (FAddV9.step3 f s9
        (FAddV9.step2Far f s9 rm) (FAddV9.step2Close f s9 rm)).stickyBitAfterShift =
        (FAddV9.step2Close f s9 rm).stickyBitAfterShift := by
      simp [FAddV9.step3, hcond9]
    rw [h10, h9, hSticky]
  · have h10 : (FAddV10.step3 f s10
        (FAddV10.step2Far f s10 rm) (FAddV10.step2Close f s10 rm)).overflow = false := by
      simp [FAddV10.step3, hcond10]
    rw [h10, hNoOv]

private theorem FAddV9.step3_useFar_of_swap (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1)
    (far9 : FAddV9.Far f) (close9 : FAddV9.Close f) :
    (FAddV9.step3 f (FAddV9.step1 f a b) far9 close9).useFar =
      !(FAddV9.step1 f a b).subtract := by
  have hd0 := FAddV9.step1_expDiff_toNat_eq_zero_of_swap f hf a b hswap
  unfold FAddV9.step3
  simp [hd0]

private theorem FAddV9.step3_finiteOverflow_false_of_useFar_false
    (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hUse : (FAddV9.step3 f (FAddV9.step1 f a b)
        (FAddV9.step2Far f (FAddV9.step1 f a b) rm)
        (FAddV9.step2Close f (FAddV9.step1 f a b) rm)).useFar = false) :
    FAddV8.finiteOverflow f
      (FAddV9.step3 f (FAddV9.step1 f a b)
        (FAddV9.step2Far f (FAddV9.step1 f a b) rm)
        (FAddV9.step2Close f (FAddV9.step1 f a b) rm)) = false := by
  have hcond : (decide (2 ≤ (FAddV9.step1 f a b).expDiff.toNat) ||
      !(FAddV9.step1 f a b).subtract) = false := by
    have h := hUse
    unfold FAddV9.step3 at h
    simpa using h
  have hnot2 : ¬ 2 ≤ (FAddV9.step1 f a b).expDiff.toNat := by
    intro h2
    have hdec : decide (2 ≤ (FAddV9.step1 f a b).expDiff.toNat) = true := by
      simp [h2]
    rw [hdec] at hcond
    simp at hcond
  have hd1 : (FAddV9.step1 f a b).expDiff.toNat ≤ 1 := by omega
  have hExpAdj : (FAddV9.step3 f (FAddV9.step1 f a b)
      (FAddV9.step2Far f (FAddV9.step1 f a b) rm)
      (FAddV9.step2Close f (FAddV9.step1 f a b) rm)).expAdj =
      BitVec.signExtend (f.eBits + 2)
        (FAddV9.step2Close f (FAddV9.step1 f a b) rm).resExp := by
    simp [FAddV9.step3, hcond]
  have hle := FAddV9.step1_closeExp_le_eMax f hf a b ha hb hd1 rm
  unfold FAddV8.finiteOverflow
  rw [hExpAdj]
  apply decide_eq_false
  omega

private theorem FAddV10.step3Rel_of_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FAddV10.step3Rel f
      (FAddV10.step3 f (FAddV10.step1 f a b)
        (FAddV10.step2Far f (FAddV10.step1 f a b) rm)
        (FAddV10.step2Close f (FAddV10.step1 f a b) rm))
      (FAddV9.step3 f (FAddV9.step1 f a b)
        (FAddV9.step2Far f (FAddV9.step1 f a b) rm)
        (FAddV9.step2Close f (FAddV9.step1 f a b) rm)) := by
  let s10 := FAddV10.step1 f a b
  let s9 := FAddV9.step1 f a b
  let far10 := FAddV10.step2Far f s10 rm
  let close10 := FAddV10.step2Close f s10 rm
  let far9 := FAddV9.step2Far f s9 rm
  let close9 := FAddV9.step2Close f s9 rm
  let st10 := FAddV10.step3 f s10 far10 close10
  let st9 := FAddV9.step3 f s9 far9 close9
  change FAddV10.step3Rel f st10 st9
  have hUseEq : st10.useFar = st9.useFar :=
    FAddV10.step3_useFar_eq f hf a b far10 close10 far9 close9
  by_cases hUse9 : st9.useFar = true
  · have hUse10 : st10.useFar = true := by
      rw [hUseEq]
      exact hUse9
    have hFar : FAddV10.farRel f s10 s9 rm := by
      by_cases hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1
      · have hUseSwap := FAddV9.step3_useFar_of_swap f hf a b hswap far9 close9
        have hsubFalse : (FAddV9.step1 f a b).subtract = false := by
          have h := hUse9
          rw [hUseSwap] at h
          cases hb : (FAddV9.step1 f a b).subtract
          · rfl
          · simp [hb] at h
        exact FAddV10.farRel_of_swap_add f hf a b ha hb rm hswap hsubFalse
      · exact FAddV10.farRel_of_not_swap f hf a b ha hb rm hswap
    exact FAddV10.step3Rel_of_useFar f s10 s9 rm hUse10 hUse9 hFar
  · have hUse9False : st9.useFar = false := FAddV10.bool_eq_false_of_ne_true hUse9
    have hUse10False : st10.useFar = false := by
      rw [hUseEq]
      exact hUse9False
    have hClose : FAddV10.closeRel f s10 s9 rm := by
      by_cases hswap : (f.expField a).toNat = 0 ∧ (f.expField b).toNat = 1
      · have hUseSwap := FAddV9.step3_useFar_of_swap f hf a b hswap far9 close9
        have hsubTrue : (FAddV9.step1 f a b).subtract = true := by
          have h := hUse9False
          rw [hUseSwap] at h
          cases hb : (FAddV9.step1 f a b).subtract
          · simp [hb] at h
          · rfl
        exact FAddV10.closeRel_of_swap_sub f hf a b ha hb rm hswap hsubTrue
      · exact FAddV10.closeRel_of_not_swap f hf a b ha hb rm hswap
    have hNoOv : FAddV8.finiteOverflow f st9 = false := by
      exact FAddV9.step3_finiteOverflow_false_of_useFar_false f hf a b ha hb rm hUse9False
    exact FAddV10.step3Rel_of_useClose f s10 s9 rm hUse10False hUse9False hClose hNoOv

theorem FAddV10.step1_common_eq_v9 (f : Format) (a b : BitVec f.width) :
    (FAddV10.step1 f a b).signA = (FAddV9.step1 f a b).signA ∧
    (FAddV10.step1 f a b).signB = (FAddV9.step1 f a b).signB ∧
    (FAddV10.step1 f a b).expA = (FAddV9.step1 f a b).expA ∧
    (FAddV10.step1 f a b).expB = (FAddV9.step1 f a b).expB ∧
    (FAddV10.step1 f a b).manA = (FAddV9.step1 f a b).manA ∧
    (FAddV10.step1 f a b).manB = (FAddV9.step1 f a b).manB ∧
    (FAddV10.step1 f a b).isZeroA = (FAddV9.step1 f a b).isZeroA ∧
    (FAddV10.step1 f a b).isZeroB = (FAddV9.step1 f a b).isZeroB ∧
    (FAddV10.step1 f a b).isInfA = (FAddV9.step1 f a b).isInfA ∧
    (FAddV10.step1 f a b).isInfB = (FAddV9.step1 f a b).isInfB ∧
    (FAddV10.step1 f a b).isNaNA = (FAddV9.step1 f a b).isNaNA ∧
    (FAddV10.step1 f a b).isNaNB = (FAddV9.step1 f a b).isNaNB ∧
    (FAddV10.step1 f a b).isSNaNA = (FAddV9.step1 f a b).isSNaNA ∧
    (FAddV10.step1 f a b).isSNaNB = (FAddV9.step1 f a b).isSNaNB := by
  simp [FAddV10.step1, FAddV9.step1, FAddV8.step1, FAddV7.step1]

private theorem FAddV9.step1_isZeroA_eq_false_of_finite (f : Format)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) :
    (FAddV9.step1 f a b).isZeroA = false := by
  unfold FAddV9.step1 FAddV8.step1 FAddV7.step1 Format.isZero
  rcases ha.2 with h | h
  · have hdec : decide ((f.expField a).toNat = 0) = false := by simp [h]
    simp [hdec]
  · have hdec : decide ((f.manField a).toNat = 0) = false := by simp [h]
    simp [hdec]

private theorem FAddV9.step1_isZeroB_eq_false_of_finite (f : Format)
    (a b : BitVec f.width) (hb : f.isFiniteNonzero b) :
    (FAddV9.step1 f a b).isZeroB = false := by
  unfold FAddV9.step1 FAddV8.step1 FAddV7.step1 Format.isZero
  rcases hb.2 with h | h
  · have hdec : decide ((f.expField b).toNat = 0) = false := by simp [h]
    simp [hdec]
  · have hdec : decide ((f.manField b).toNat = 0) = false := by simp [h]
    simp [hdec]

private theorem FAddV9.step1_isInfA_eq_false_of_finite (f : Format)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) :
    (FAddV9.step1 f a b).isInfA = false := by
  unfold FAddV9.step1 FAddV8.step1 FAddV7.step1 Format.isInf
  have hdec : decide ((f.expField a).toNat = 2 ^ f.eBits - 1) = false := by
    simp [ha.1]
  simp [hdec]

private theorem FAddV9.step1_isInfB_eq_false_of_finite (f : Format)
    (a b : BitVec f.width) (hb : f.isFiniteNonzero b) :
    (FAddV9.step1 f a b).isInfB = false := by
  unfold FAddV9.step1 FAddV8.step1 FAddV7.step1 Format.isInf
  have hdec : decide ((f.expField b).toNat = 2 ^ f.eBits - 1) = false := by
    simp [hb.1]
  simp [hdec]

private theorem FAddV9.step1_isNaNA_eq_false_of_finite (f : Format)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) :
    (FAddV9.step1 f a b).isNaNA = false := by
  unfold FAddV9.step1 FAddV8.step1 FAddV7.step1 Format.isNaN
  have hdec : decide ((f.expField a).toNat = 2 ^ f.eBits - 1) = false := by
    simp [ha.1]
  simp [hdec]

private theorem FAddV9.step1_isNaNB_eq_false_of_finite (f : Format)
    (a b : BitVec f.width) (hb : f.isFiniteNonzero b) :
    (FAddV9.step1 f a b).isNaNB = false := by
  unfold FAddV9.step1 FAddV8.step1 FAddV7.step1 Format.isNaN
  have hdec : decide ((f.expField b).toNat = 2 ^ f.eBits - 1) = false := by
    simp [hb.1]
  simp [hdec]

private theorem FAddV10.step4_finite_eq_v8 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (st10 : FAddV10.Step3 f) (st9 : FAddV8.Step3 f) (rm : RoundingMode)
    (hStep : FAddV10.step3Rel f st10 st9) :
    FAddV10.step4 f (FAddV10.step1 f a b) st10 rm =
      FAddV9.step4 f (FAddV9.step1 f a b) st9 rm := by
  rcases hStep with ⟨hUse, hSign, hMan, hExp, hRound, hSticky, hOv⟩
  rcases FAddV10.step1_common_eq_v9 f a b with
    ⟨hsignA, hsignB, hexpA, hexpB, hmanA, hmanB, hzeroA, hzeroB,
      hinfA, hinfB, hnaNA, hnaNB, hSNaNA, hSNaNB⟩
  have h9ZeroA := FAddV9.step1_isZeroA_eq_false_of_finite f a b ha
  have h9ZeroB := FAddV9.step1_isZeroB_eq_false_of_finite f a b hb
  have h9InfA := FAddV9.step1_isInfA_eq_false_of_finite f a b ha
  have h9InfB := FAddV9.step1_isInfB_eq_false_of_finite f a b hb
  have h9NaNA := FAddV9.step1_isNaNA_eq_false_of_finite f a b ha
  have h9NaNB := FAddV9.step1_isNaNB_eq_false_of_finite f a b hb
  have h10ZeroA : (FAddV10.step1 f a b).isZeroA = false := by
    rw [hzeroA]; exact h9ZeroA
  have h10ZeroB : (FAddV10.step1 f a b).isZeroB = false := by
    rw [hzeroB]; exact h9ZeroB
  have h10InfA : (FAddV10.step1 f a b).isInfA = false := by
    rw [hinfA]; exact h9InfA
  have h10InfB : (FAddV10.step1 f a b).isInfB = false := by
    rw [hinfB]; exact h9InfB
  have h10NaNA : (FAddV10.step1 f a b).isNaNA = false := by
    rw [hnaNA]; exact h9NaNA
  have h10NaNB : (FAddV10.step1 f a b).isNaNB = false := by
    rw [hnaNB]; exact h9NaNB
  unfold FAddV10.step4 FAddV9.step4 FAddV8.step4
  simp [h10NaNA, h10NaNB, h10InfA, h10InfB, h10ZeroA, h10ZeroB,
    h9NaNA, h9NaNB, h9InfA, h9InfB, h9ZeroA, h9ZeroB]
  have hRes := FAddV10.finiteRes_eq_v8 f hf st10 st9 rm hSign hMan hExp hOv
  have hFlags := FAddV10.finiteFlags_eq_v8 f st10 st9 hRound hSticky hOv
  rw [hRes, hFlags]
  exact ⟨rfl, rfl⟩

private theorem FAddV10.eq_v9_of_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (tm : TininessMode) :
    FAddV10 f a b rm tm = FAddV9 f a b rm tm := by
  unfold FAddV10 FAddV9
  dsimp only
  exact FAddV10.step4_finite_eq_v8 f hf a b ha hb
    (FAddV10.step3 f (FAddV10.step1 f a b)
      (FAddV10.step2Far f (FAddV10.step1 f a b) rm)
      (FAddV10.step2Close f (FAddV10.step1 f a b) rm))
    (FAddV9.step3 f (FAddV9.step1 f a b)
      (FAddV9.step2Far f (FAddV9.step1 f a b) rm)
      (FAddV9.step2Close f (FAddV9.step1 f a b) rm))
    rm (FAddV10.step3Rel_of_finite f hf a b ha hb rm)

private theorem FAddV10.isFiniteNonzero_of_not_special (f : Format)
    (x : BitVec f.width)
    (hz : f.isZero x = false) (hi : f.isInf x = false) (hn : f.isNaN x = false) :
    f.isFiniteNonzero x := by
  unfold Format.isFiniteNonzero
  constructor
  · intro hExp
    by_cases hm : (f.manField x).toNat = 0
    · have hinf : f.isInf x = true := by
        unfold Format.isInf
        have h1 : decide ((f.expField x).toNat = 2 ^ f.eBits - 1) = true := by
          simp [hExp]
        have h2 : decide ((f.manField x).toNat = 0) = true := by
          simp [hm]
        simp [h1, h2]
      simp [hinf] at hi
    · have hnan : f.isNaN x = true := by
        unfold Format.isNaN
        have h1 : decide ((f.expField x).toNat = 2 ^ f.eBits - 1) = true := by
          simp [hExp]
        have h2 : decide ((f.manField x).toNat ≠ 0) = true := by
          simp [hm]
        simp [h1, h2]
      simp [hnan] at hn
  · by_cases hExp0 : (f.expField x).toNat = 0
    · right
      by_cases hMan0 : (f.manField x).toNat = 0
      · have hzero : f.isZero x = true := by
          unfold Format.isZero
          have h1 : decide ((f.expField x).toNat = 0) = true := by
            simp [hExp0]
          have h2 : decide ((f.manField x).toNat = 0) = true := by
            simp [hMan0]
          simp [h1, h2]
        simp [hzero] at hz
      · exact hMan0
    · left
      exact hExp0

private theorem FAddV10.special_of_not_finite (f : Format) (x : BitVec f.width)
    (h : ¬ f.isFiniteNonzero x) :
    f.isZero x = true ∨ f.isInf x = true ∨ f.isNaN x = true := by
  by_cases hz : f.isZero x = true
  · exact Or.inl hz
  · have hzf : f.isZero x = false := FAddV10.bool_eq_false_of_ne_true hz
    by_cases hi : f.isInf x = true
    · exact Or.inr (Or.inl hi)
    · have hif : f.isInf x = false := FAddV10.bool_eq_false_of_ne_true hi
      by_cases hn : f.isNaN x = true
      · exact Or.inr (Or.inr hn)
      · have hnf : f.isNaN x = false := FAddV10.bool_eq_false_of_ne_true hn
        exact absurd (FAddV10.isFiniteNonzero_of_not_special f x hzf hif hnf) h

private theorem FAddV10.bool_false_of_or_false_left {a b : Bool}
    (h : (a || b) = false) : a = false := by
  cases ha : a
  · rfl
  · simp [ha] at h

private theorem FAddV10.bool_false_of_or_false_right {a b : Bool}
    (h : (a || b) = false) : b = false := by
  cases hb : b
  · rfl
  · simp [hb] at h


theorem FAddV10.step4_eq_v9_of_special (f : Format)
    (a b : BitVec f.width) (rm : RoundingMode)
    (st10 : FAddV10.Step3 f) (st9 : FAddV8.Step3 f)
    (hNotFin : ¬ (f.isFiniteNonzero a ∧ f.isFiniteNonzero b)) :
    FAddV10.step4 f (FAddV10.step1 f a b) st10 rm =
      FAddV9.step4 f (FAddV9.step1 f a b) st9 rm := by
  rcases FAddV10.step1_common_eq_v9 f a b with
    ⟨hsignA, hsignB, hexpA, hexpB, hmanA, hmanB, hzeroA, hzeroB,
      hinfA, hinfB, hnaNA, hnaNB, hSNaNA, hSNaNB⟩
  unfold FAddV10.step4 FAddV9.step4 FAddV8.step4
  dsimp only
  simp only [hsignA, hsignB, hexpA, hexpB, hmanA, hmanB, hzeroA, hzeroB,
    hinfA, hinfB, hnaNA, hnaNB, hSNaNA, hSNaNB]
  by_cases h1 : ((FAddV9.step1 f a b).isNaNA ||
      (FAddV9.step1 f a b).isNaNB) = true
  · simp [h1]
  · have h1f : ((FAddV9.step1 f a b).isNaNA ||
        (FAddV9.step1 f a b).isNaNB) = false :=
      FAddV10.bool_eq_false_of_ne_true h1
    by_cases h2 : ((FAddV9.step1 f a b).isInfA &&
        (FAddV9.step1 f a b).isInfB) = true
    · simp [h1f, h2]
    · have h2f : ((FAddV9.step1 f a b).isInfA &&
          (FAddV9.step1 f a b).isInfB) = false :=
        FAddV10.bool_eq_false_of_ne_true h2
      by_cases h3 : (FAddV9.step1 f a b).isInfA = true
      · simp [h1f, h2f, h3]
      · have h3f : (FAddV9.step1 f a b).isInfA = false :=
          FAddV10.bool_eq_false_of_ne_true h3
        by_cases h4 : (FAddV9.step1 f a b).isInfB = true
        · simp [h1f, h2f, h3f, h4]
        · have h4f : (FAddV9.step1 f a b).isInfB = false :=
            FAddV10.bool_eq_false_of_ne_true h4
          by_cases h5 : ((FAddV9.step1 f a b).isZeroA &&
              (FAddV9.step1 f a b).isZeroB) = true
          · simp [h1f, h2f, h3f, h4f, h5]
          · have h5f : ((FAddV9.step1 f a b).isZeroA &&
                (FAddV9.step1 f a b).isZeroB) = false :=
              FAddV10.bool_eq_false_of_ne_true h5
            by_cases h6 : (FAddV9.step1 f a b).isZeroA = true
            · simp [h1f, h2f, h3f, h4f, h5f, h6]
            · have h6f : (FAddV9.step1 f a b).isZeroA = false :=
                FAddV10.bool_eq_false_of_ne_true h6
              by_cases h7 : (FAddV9.step1 f a b).isZeroB = true
              · simp [h1f, h2f, h3f, h4f, h5f, h6f, h7]
              · have h7f : (FAddV9.step1 f a b).isZeroB = false :=
                  FAddV10.bool_eq_false_of_ne_true h7
                have hnaNAF : (FAddV9.step1 f a b).isNaNA = false :=
                  FAddV10.bool_false_of_or_false_left h1f
                have hnaNBF : (FAddV9.step1 f a b).isNaNB = false :=
                  FAddV10.bool_false_of_or_false_right h1f
                have haFin : f.isFiniteNonzero a :=
                  FAddV10.isFiniteNonzero_of_not_special f a h6f h3f hnaNAF
                have hbFin : f.isFiniteNonzero b :=
                  FAddV10.isFiniteNonzero_of_not_special f b h7f h4f hnaNBF
                exact absurd ⟨haFin, hbFin⟩ hNotFin

private theorem FAddV10.eq_v9 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FAddV10 f a b rm tm = FAddV9 f a b rm tm := by
  by_cases hFin : f.isFiniteNonzero a ∧ f.isFiniteNonzero b
  · exact FAddV10.eq_v9_of_finite f hf a b hFin.1 hFin.2 rm tm
  · unfold FAddV10 FAddV9
    dsimp only
    exact FAddV10.step4_eq_v9_of_special f a b rm
      (FAddV10.step3 f (FAddV10.step1 f a b)
        (FAddV10.step2Far f (FAddV10.step1 f a b) rm)
        (FAddV10.step2Close f (FAddV10.step1 f a b) rm))
      (FAddV9.step3 f (FAddV9.step1 f a b)
        (FAddV9.step2Far f (FAddV9.step1 f a b) rm)
        (FAddV9.step2Close f (FAddV9.step1 f a b) rm))
      hFin

theorem FAddV10_correct : FAddV10_correct_statement := by
  unfold FAddV10_correct_statement
  intro f hf a b rm tm
  rw [FAddV10.eq_v9 f hf a b rm tm]
  change FAddV9 f a b rm tm = FAddV9.spec f a b rm
  exact FAddV9_correct f hf a b rm tm

end Fpu
