import Fpu.FMul.Impl.FMulV9
import Fpu.FMul.Spec.FMulV9Spec
import Fpu.FMul.Impl.FMulV6
import Fpu.FMul.Spec.FMulV6Spec
import Fpu.FMul.Proof.FMulV6Proof
import Fpu.FMul.Proof.FMulV5Proof
import Fpu.FMul.Proof.FMulV4Proof
import Fpu.FMul.Proof.FMulV3Proof
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 2000000

namespace Fpu

/-! ## Basic bit-vector helpers -/

private theorem toInt_ofNat_small_v9 {w d : Nat} (hw : 2 ≤ w)
    (hd : d < 2 ^ (w - 1)) :
    (BitVec.ofNat w d).toInt = (d : Int) := by
  rw [BitVec.toInt_ofNat']
  have hpow : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
    have h := pow_two_eq_two_mul_pred w (by omega : 1 ≤ w)
    exact_mod_cast h
  have hd' : (d : Int) < ((2 ^ (w - 1) : Nat) : Int) := by exact_mod_cast hd
  have hd0 : (0 : Int) ≤ d := by exact_mod_cast Nat.zero_le d
  apply Int.bmod_eq_of_le_mul_two
  · rw [hpow]; omega
  · rw [hpow]; omega

private theorem toInt_add_of_range_v9 {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
      have h := pow_two_eq_two_mul_pred w hw
      exact_mod_cast h
    rw [hpow]; omega
  · have hpow : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
      have h := pow_two_eq_two_mul_pred w hw
      exact_mod_cast h
    rw [hpow]; omega

private theorem toInt_sub_of_range_v9 {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt - y.toInt)
    (hhi : x.toInt - y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
      have h := pow_two_eq_two_mul_pred w hw
      exact_mod_cast h
    rw [hpow]; omega
  · have hpow : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
      have h := pow_two_eq_two_mul_pred w hw
      exact_mod_cast h
    rw [hpow]; omega

private theorem pow_eBits_eq_two_bias_add_two_v9 (f : Format) (hf : f.Valid) :
    2 ^ f.eBits = 2 * f.bias + 2 := by
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have h := pow_two_eq_two_mul_pred f.eBits he1
  have hb := Nat.one_le_two_pow (n := f.eBits - 1)
  unfold Format.bias
  omega

private theorem eMin_eq_v9 (f : Format) : f.eMin = 1 - (f.bias : Int) := rfl

private theorem pow_eBits_add_one_eq_v9 (f : Format) (hf : f.Valid) :
    2 ^ (f.eBits + 1) = 4 * f.bias + 4 := by
  have h := pow_eBits_eq_two_bias_add_two_v9 f hf
  rw [Nat.pow_succ, h]
  omega

private theorem manLeftShiftOf_le_v9 (f : Format) (m : BitVec f.mBits) :
    FMulV3.manLeftShiftOf f m ≤ f.mBits := by
  unfold FMulV3.manLeftShiftOf
  by_cases hm : m.toNat = 0
  · simp [hm]
  · simp [hm]

/-! ## Step 1 and step 2 equivalences with FMulV6 -/

private theorem isSubnormalA_eq_v6 (f : Format) (a : BitVec f.width) :
    FMulV9.isSubnormalA f a = FMulV6.isSubnormalA f a := rfl

private theorem isSubnormalB_eq_v6 (f : Format) (b : BitVec f.width) :
    FMulV9.isSubnormalB f b = FMulV6.isSubnormalB f b := rfl

private theorem finite_exp_zero_iff (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    ((f.expField x).toNat = 0) ↔
      FMulV6.isSubnormalA f x = true := by
  unfold FMulV6.isSubnormalA FMulV3.isSubnormalField
  by_cases he : (f.expField x).toNat = 0
  · have hmne : (f.manField x).toNat ≠ 0 := by
      have hne := hx.2
      intro hm
      rcases hne with h | h
      · exact h he
      · exact h hm
    simp [he, hmne]
  · have hnot : ¬ ((f.expField x).toNat = 0 ∧ (f.manField x).toNat ≠ 0) := by
      intro h; exact he h.1
    have hdec : decide ((f.expField x).toNat = 0) = false := by simp [he]
    simp [he]

private theorem manAActual_eq_v6 (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    FMulV9.manAActualOf f x = FMulV6.manAActualOf f x := by
  unfold FMulV9.manAActualOf FMulV6.manAActualOf
  by_cases he : (f.expField x).toNat = 0
  · have hsub : FMulV6.isSubnormalA f x = true :=
      (finite_exp_zero_iff f x hx).mp he
    simp only [he, ite_true]
    rw [ite_eq_left hsub]
  · have hsub : FMulV6.isSubnormalA f x = false :=
      Bool.eq_false_iff.mpr (fun h => he ((finite_exp_zero_iff f x hx).mpr h))
    simp only [he, ite_false]
    rw [ite_eq_right (by simp [hsub])]

private theorem manBActual_eq_v6 (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    FMulV9.manBActualOf f x = FMulV6.manBActualOf f x := by
  unfold FMulV9.manBActualOf FMulV6.manBActualOf
  by_cases he : (f.expField x).toNat = 0
  · have hsub : FMulV6.isSubnormalB f x = true :=
      (finite_exp_zero_iff f x hx).mp he
    simp only [he, ite_true]
    rw [ite_eq_left hsub]
  · have hsub : FMulV6.isSubnormalB f x = false :=
      Bool.eq_false_iff.mpr (fun h => he ((finite_exp_zero_iff f x hx).mpr h))
    simp only [he, ite_false]
    rw [ite_eq_right (by simp [hsub])]

private theorem mul_eq_v6 (f : Format) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV9.mulOf f a b = FMulV6.mulOf f a b := by
  unfold FMulV9.mulOf FMulV6.mulOf FMulV3.mulOf
  rw [manAActual_eq_v6 f a ha, manBActual_eq_v6 f b hb]

private theorem manLeftShift_eq_v6_if_hasSub (f : Format)
    (a b : BitVec f.width)
    (h : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = true) :
    FMulV9.manLeftShiftOf f a b = FMulV6.manLeftShiftOf f a b := by
  unfold FMulV9.manLeftShiftOf FMulV6.manLeftShiftOf FMulV9.manSubnormalOf
  rw [ite_eq_left h]
  by_cases hA : FMulV9.isSubnormalA f a = true
  · have hA6 : FMulV6.isSubnormalA f a = true := by
      simpa [isSubnormalA_eq_v6] using hA
    simp [hA, hA6]
  · have hAf : FMulV9.isSubnormalA f a = false := Bool.eq_false_iff.mpr hA
    have hA6 : FMulV6.isSubnormalA f a = false := by
      simpa [isSubnormalA_eq_v6] using hAf
    simp [hAf, hA6]

private theorem manLeftShift_eq_zero_if_not_hasSub (f : Format)
    (a b : BitVec f.width)
    (h : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = false) :
    FMulV9.manLeftShiftOf f a b = 0 := by
  unfold FMulV9.manLeftShiftOf
  rw [ite_eq_right (by simp [h])]

private theorem mulAdjusted_eq_shift (f : Format) (a b : BitVec f.width)
    (_ha : f.isFiniteNonzero a) (_hb : f.isFiniteNonzero b) :
    FMulV6.mulLeftShiftedOf f a b =
      BitVec.shiftLeft (FMulV6.mulOf f a b) (FMulV9.manLeftShiftOf f a b) := by
  unfold FMulV6.mulLeftShiftedOf
  by_cases h : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = true
  · have h6 : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true := by
      simpa [isSubnormalA_eq_v6, isSubnormalB_eq_v6] using h
    rw [ite_eq_left h6, manLeftShift_eq_v6_if_hasSub f a b h]
  · have hf : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = false :=
      Bool.eq_false_iff.mpr h
    have h6 : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false := by
      simpa [isSubnormalA_eq_v6, isSubnormalB_eq_v6] using hf
    rw [ite_eq_right (by simp [h6])]
    rw [manLeftShift_eq_zero_if_not_hasSub f a b hf]
    simp

private theorem toInt_ofInt_of_range_v9 {w : Nat} (hw : 1 ≤ w) (x : Int)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x)
    (hhi : x < ((2 ^ (w - 1) : Nat) : Int)) :
    (BitVec.ofInt w x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
      have h := pow_two_eq_two_mul_pred w hw
      exact_mod_cast h
    rw [hpow]; omega
  · have hpow : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
      have h := pow_two_eq_two_mul_pred w hw
      exact_mod_cast h
    rw [hpow]; omega

private theorem bias_ge_one_v9 (f : Format) (hf : f.Valid) : 1 ≤ f.bias := by
  unfold Format.bias
  have hgexp : 1 ≤ f.eBits - 1 := by have := hf.1; omega
  have hle : 2 ^ 1 ≤ 2 ^ (f.eBits - 1) :=
    Nat.pow_le_pow_right (by decide) hgexp
  simp at hle
  omega

private theorem expABiased_toNat_eq_v6 (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    ((FMulV9.expABiasedOf f x).toNat : Int) =
      (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)).toInt
        + (f.bias : Int) := by
  unfold FMulV9.expABiasedOf FMulV3.expUnbiasedOf
  by_cases he : (f.expField x).toNat = 0
  · have hmne : (f.manField x).toNat ≠ 0 := by
      have hne := hx.2
      intro hm
      rcases hne with h | h
      · exact h he
      · exact h hm
    have hsub : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = true := by
      unfold FMulV3.isSubnormalField
      simp [he, hmne]
    simp only [he, ite_true, hsub, ite_true]
    have hb1 := bias_ge_one_v9 f hf
    have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
    have hbiasNat : 2 ^ (f.eBits - 1) = f.bias + 1 := by
      have h1 : 1 ≤ 2 ^ (f.eBits - 1) := Nat.one_le_two_pow
      unfold Format.bias
      omega
    have hbiasHalf : ((2 ^ (f.eBits - 1) : Nat) : Int) = (f.bias : Int) + 1 := by
      exact_mod_cast hbiasNat
    have htoInt : (BitVec.ofInt f.eBits f.eMin).toInt = f.eMin := by
      apply toInt_ofInt_of_range_v9 (w := f.eBits) (by have := hf.1; omega) f.eMin
      · rw [hbiasHalf, eMin_eq_v9]; omega
      · rw [hbiasHalf, eMin_eq_v9]; omega
    have h1 : ((BitVec.ofNat f.eBits 1).toNat : Int) = 1 := by
      rw [BitVec.toNat_ofNat]
      have hpow2 : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hf.1
      have hmod : 1 % 2 ^ f.eBits = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp
    rw [htoInt, h1, eMin_eq_v9]
    omega
  · have hepos : 1 ≤ (f.expField x).toNat := Nat.pos_of_ne_zero he
    have hmax : (f.expField x).toNat ≠ 2 ^ f.eBits - 1 := hx.1
    have hle : (f.expField x).toNat ≤ 2 ^ f.eBits - 2 := by omega
    have hnot : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false := by
      unfold FMulV3.isSubnormalField
      have hne' : ¬ ((f.expField x).toNat = 0 ∧ (f.manField x).toNat ≠ 0) := by
        intro h; exact he h.1
      simp [he]
    simp only [he, ite_false, hnot, Bool.false_eq_true]
    have hact := expActual_toInt f hf (f.expField x) hepos hle
    omega

private theorem expABiased_toNat_bounds (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    1 ≤ (FMulV9.expABiasedOf f x).toNat ∧
      (FMulV9.expABiasedOf f x).toNat ≤ 2 * f.bias := by
  unfold FMulV9.expABiasedOf
  by_cases he : (f.expField x).toNat = 0
  · have hpow2 : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hf.1
    have hto : (BitVec.ofNat f.eBits 1).toNat = 1 := by
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      omega
    have hb1 := bias_ge_one_v9 f hf
    simp only [he, ite_true, hto]
    omega
  · have hpos : 1 ≤ (f.expField x).toNat := Nat.pos_of_ne_zero he
    have hmax : (f.expField x).toNat ≠ 2 ^ f.eBits - 1 := hx.1
    have hlt : (f.expField x).toNat < 2 ^ f.eBits := expField_toNat_lt f x
    have hpow := pow_eBits_eq_two_bias_add_two_v9 f hf
    simp only [he, ite_false]
    omega

private theorem expABiased_toInt_le_two_bias (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    ((FMulV9.expABiasedOf f x).toNat : Int) ≤ 2 * (f.bias : Int) := by
  exact_mod_cast (expABiased_toNat_bounds f hf x hx).2

private theorem expABiased_toInt_ge_one (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    (1 : Int) ≤ ((FMulV9.expABiasedOf f x).toNat : Int) := by
  exact_mod_cast (expABiased_toNat_bounds f hf x hx).1

private theorem expMulOf_toInt_formula (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV9.expMulOf f a b).toInt =
      ((FMulV9.expABiasedOf f a).toNat : Int) +
        ((FMulV9.expABiasedOf f b).toNat : Int) - (f.bias : Int) := by
  let w := f.eBits + 2
  have hw : 1 ≤ w := by have := hf.1; omega
  have hpow1 := pow_eBits_add_one_eq_v9 f hf
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpow1
  have hb1 := bias_ge_one_v9 f hf
  have haB := expABiased_toNat_bounds f hf a ha
  have hbB := expABiased_toNat_bounds f hf b hb
  let xA := BitVec.zeroExtend w (FMulV9.expABiasedOf f a)
  let xB := BitVec.zeroExtend w (FMulV9.expABiasedOf f b)
  let bb := BitVec.ofNat w f.bias
  have hxA : xA.toInt = ((FMulV9.expABiasedOf f a).toNat : Int) :=
    zeroExtend_toInt_of_lt (by omega : f.eBits < w) _
  have hxB : xB.toInt = ((FMulV9.expABiasedOf f b).toNat : Int) :=
    zeroExtend_toInt_of_lt (by omega : f.eBits < w) _
  have hbb : bb.toInt = (f.bias : Int) := by
    apply toInt_ofNat_small_v9 (w := w) (by omega)
    rw [show w - 1 = f.eBits + 1 by omega, hpow1]
    omega
  have haI : ((FMulV9.expABiasedOf f a).toNat : Int) ≤ 2 * (f.bias : Int) := by
    exact_mod_cast haB.2
  have hbI : ((FMulV9.expABiasedOf f b).toNat : Int) ≤ 2 * (f.bias : Int) := by
    exact_mod_cast hbB.2
  have ha1 : (1 : Int) ≤ ((FMulV9.expABiasedOf f a).toNat : Int) := by
    exact_mod_cast haB.1
  have hb1I : (1 : Int) ≤ ((FMulV9.expABiasedOf f b).toNat : Int) := by
    exact_mod_cast hbB.1
  have hbI' : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  have haddLo :
      -((2 ^ (w - 1) : Nat) : Int) ≤ xA.toInt + xB.toInt := by
    rw [hxA, hxB, show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  have haddHi :
      xA.toInt + xB.toInt < ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hxA, hxB, show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  have hsum : (xA + xB).toInt = xA.toInt + xB.toInt :=
    toInt_add_of_range_v9 hw xA xB haddLo haddHi
  have hsubLo :
      -((2 ^ (w - 1) : Nat) : Int) ≤ (xA + xB).toInt - bb.toInt := by
    rw [hsum, hxA, hxB, hbb, show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  have hsubHi :
      (xA + xB).toInt - bb.toInt < ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hsum, hxA, hxB, hbb, show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  unfold FMulV9.expMulOf
  change (xA + xB - bb).toInt =
    ((FMulV9.expABiasedOf f a).toNat : Int) +
      ((FMulV9.expABiasedOf f b).toNat : Int) - (f.bias : Int)
  rw [toInt_sub_of_range_v9 hw (xA + xB) bb hsubLo hsubHi, hsum, hxA, hxB, hbb]

private theorem expMul_toInt_eq_v6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV9.expMulOf f a b).toInt =
      (FMulV6.expMulOf f a b).toInt + (f.bias : Int) := by
  let uA := FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)
  let uB := FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)
  have hA := expABiased_toNat_eq_v6 f hf a ha
  have hB := expABiased_toNat_eq_v6 f hf b hb
  have hA' : ((FMulV9.expABiasedOf f a).toNat : Int) =
      uA.toInt + (f.bias : Int) := hA
  have hB' : ((FMulV9.expABiasedOf f b).toNat : Int) =
      uB.toInt + (f.bias : Int) := hB
  have haB := expABiased_toNat_bounds f hf a ha
  have hbB := expABiased_toNat_bounds f hf b hb
  have hpowE := pow_eBits_eq_two_bias_add_two_v9 f hf
  have hpowEI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpowE
  have haI : ((FMulV9.expABiasedOf f a).toNat : Int) ≤ 2 * (f.bias : Int) := by
    exact_mod_cast haB.2
  have hbI : ((FMulV9.expABiasedOf f b).toNat : Int) ≤ 2 * (f.bias : Int) := by
    exact_mod_cast hbB.2
  have hb1 := bias_ge_one_v9 f hf
  have hb1I : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  have ha1 : (1 : Int) ≤ ((FMulV9.expABiasedOf f a).toNat : Int) := by
    exact_mod_cast haB.1
  have hb1' : (1 : Int) ≤ ((FMulV9.expABiasedOf f b).toNat : Int) := by
    exact_mod_cast hbB.1
  -- Bounds for the unbiased operands.
  have huaB : f.eMin ≤ uA.toInt ∧ uA.toInt ≤ (f.bias : Int) := by
    rw [eMin_eq_v9]
    constructor <;> omega
  have hubB : f.eMin ≤ uB.toInt ∧ uB.toInt ≤ (f.bias : Int) := by
    rw [eMin_eq_v9]
    constructor <;> omega
  let yA := BitVec.signExtend (f.eBits + 1) uA
  let yB := BitVec.signExtend (f.eBits + 1) uB
  have hyA : yA.toInt = uA.toInt :=
    toInt_signExtend_of_le (by have := hf.1; omega) (by omega) uA
  have hyB : yB.toInt = uB.toInt :=
    toInt_signExtend_of_le (by have := hf.1; omega) (by omega) uB
  have hw1 : 1 ≤ f.eBits + 1 := by have := hf.1; omega
  have hsumLo :
      -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤ yA.toInt + yB.toInt := by
    rw [hyA, hyB, show f.eBits + 1 - 1 = f.eBits by omega]
    have h1 := huaB.1
    have h2 := hubB.1
    rw [eMin_eq_v9] at h1 h2
    omega
  have hsumHi :
      yA.toInt + yB.toInt < ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
    rw [hyA, hyB, show f.eBits + 1 - 1 = f.eBits by omega]
    have h1 := huaB.2
    have h2 := hubB.2
    omega
  have hV6 : (FMulV6.expMulOf f a b).toInt = yA.toInt + yB.toInt := by
    unfold FMulV6.expMulOf
    rw [toInt_add_of_range_v9 hw1 yA yB hsumLo hsumHi]
  have hV9 := expMulOf_toInt_formula f hf a b ha hb
  have hua : uA.toInt =
      ((FMulV9.expABiasedOf f a).toNat : Int) - (f.bias : Int) := by omega
  have hub : uB.toInt =
      ((FMulV9.expABiasedOf f b).toNat : Int) - (f.bias : Int) := by omega
  rw [hV6, hyA, hyB, hua, hub, hV9]
  omega

private theorem expMulAfterShift_toInt_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV9.expMulAfterShiftOf f a b).toInt =
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt + (f.bias : Int) := by
  let s := FMulV9.manLeftShiftOf f a b
  let w := f.eBits + 2
  have hw : 1 ≤ w := by have := hf.1; omega
  have hpow1 := pow_eBits_add_one_eq_v9 f hf
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpow1
  have hb1 := bias_ge_one_v9 f hf
  have hb1I : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  have hmbNat : f.mBits ≤ f.bias - 2 := by omega
  have hmbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hmb
  have haB := expABiased_toNat_bounds f hf a ha
  have hbB := expABiased_toNat_bounds f hf b hb
  have hE := expMulOf_toInt_formula f hf a b ha hb
  let E := FMulV9.expMulOf f a b
  have hEto : E.toInt =
      ((FMulV9.expABiasedOf f a).toNat : Int) +
        ((FMulV9.expABiasedOf f b).toNat : Int) - (f.bias : Int) := hE
  have haI : ((FMulV9.expABiasedOf f a).toNat : Int) ≤ 2 * (f.bias : Int) := by
    exact_mod_cast haB.2
  have hbI : ((FMulV9.expABiasedOf f b).toNat : Int) ≤ 2 * (f.bias : Int) := by
    exact_mod_cast hbB.2
  have ha1 : (1 : Int) ≤ ((FMulV9.expABiasedOf f a).toNat : Int) := by
    exact_mod_cast haB.1
  have hb1' : (1 : Int) ≤ ((FMulV9.expABiasedOf f b).toNat : Int) := by
    exact_mod_cast hbB.1
  have hElo : 2 - (f.bias : Int) ≤ E.toInt := by
    rw [hEto]; omega
  have hEhi : E.toInt ≤ 3 * (f.bias : Int) := by
    rw [hEto]; omega
  have hsleNat : s ≤ f.mBits := by
    unfold s FMulV9.manLeftShiftOf
    by_cases h : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = true
    · rw [ite_eq_left h]
      unfold FMulV9.manSubnormalOf
      by_cases hA : FMulV9.isSubnormalA f a = true
      · have := manLeftShiftOf_le_v9 f (f.manField a)
        simpa [hA] using this
      · have hAf : FMulV9.isSubnormalA f a = false := Bool.eq_false_iff.mpr hA
        have := manLeftShiftOf_le_v9 f (f.manField b)
        simpa [hAf] using this
    · simp [h]
  have hsle : (s : Int) ≤ (f.mBits : Int) := by exact_mod_cast hsleNat
  let xs := BitVec.ofNat w s
  have hxs : xs.toInt = (s : Int) := by
    apply toInt_ofNat_small_v9 (w := w) (by omega)
    rw [show w - 1 = f.eBits + 1 by omega, hpow1]
    omega
  have hsubLo : -((2 ^ (w - 1) : Nat) : Int) ≤ E.toInt - xs.toInt := by
    rw [hxs, show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  have hsubHi : E.toInt - xs.toInt < ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hxs, show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  have hV9 : (FMulV9.expMulAfterShiftOf f a b).toInt = E.toInt - (s : Int) := by
    unfold FMulV9.expMulAfterShiftOf
    change (E - xs).toInt = E.toInt - (s : Int)
    rw [toInt_sub_of_range_v9 hw E xs hsubLo hsubHi, hxs]
  let X := FMulV6.expMulOf f a b
  let Y := BitVec.signExtend w X
  have hYto : Y.toInt = X.toInt := by
    apply toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1) (by omega : f.eBits + 1 ≤ w) X
  have hExto : E.toInt = X.toInt + (f.bias : Int) := by
    have h := expMul_toInt_eq_v6 f hf a b ha hb
    exact h
  have hXlo : 2 - 2 * (f.bias : Int) ≤ X.toInt := by omega
  have hXhi : X.toInt ≤ 2 * (f.bias : Int) := by omega
  have hXsubLo : -((2 ^ (w - 1) : Nat) : Int) ≤ X.toInt - (s : Int) := by
    rw [show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  have hXsubHi : X.toInt - (s : Int) < ((2 ^ (w - 1) : Nat) : Int) := by
    rw [show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  have hV6sub :
      (BitVec.signExtend w X - BitVec.ofNat w s).toInt =
        X.toInt - (s : Int) := by
    have hlo' : -((2 ^ (w - 1) : Nat) : Int) ≤ Y.toInt - (BitVec.ofNat w s).toInt := by
      rw [hYto, hxs]; exact hXsubLo
    have hhi' : Y.toInt - (BitVec.ofNat w s).toInt < ((2 ^ (w - 1) : Nat) : Int) := by
      rw [hYto, hxs]; exact hXsubHi
    rw [toInt_sub_of_range_v9 hw Y (BitVec.ofNat w s) hlo' hhi']
    rw [hYto, hxs]
  by_cases h : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = true
  · have h6 : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true := by
      simpa [isSubnormalA_eq_v6, isSubnormalB_eq_v6] using h
    have hsEq : s = FMulV6.manLeftShiftOf f a b :=
      manLeftShift_eq_v6_if_hasSub f a b h
    unfold FMulV6.expMulAfterLeftShiftOf
    dsimp only
    rw [ite_eq_left h6]
    rw [hV9]
    rw [← hsEq]
    rw [hV6sub]
    rw [hExto]
    omega
  · have hf : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = false :=
      Bool.eq_false_iff.mpr h
    have h6 : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false := by
      simpa [isSubnormalA_eq_v6, isSubnormalB_eq_v6] using hf
    have hs0 : s = 0 := manLeftShift_eq_zero_if_not_hasSub f a b hf
    unfold FMulV6.expMulAfterLeftShiftOf
    dsimp only
    rw [ite_eq_right (by simp [h6])]
    rw [hV9, hs0]
    change E.toInt - 0 = Y.toInt + (f.bias : Int)
    rw [hYto]
    omega

private theorem mBits_lt_two_pow_eBits_v9 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) : f.mBits < 2 ^ f.eBits := by
  have hpow := pow_eBits_eq_two_bias_add_two_v9 f hf
  omega

private theorem manLeftShiftOf_le_v9' (f : Format) (a b : BitVec f.width) :
    FMulV9.manLeftShiftOf f a b ≤ f.mBits := by
  unfold FMulV9.manLeftShiftOf
  by_cases h : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = true
  · rw [ite_eq_left h]
    unfold FMulV9.manSubnormalOf
    by_cases hA : FMulV9.isSubnormalA f a = true
    · simpa [hA] using manLeftShiftOf_le_v9 f (f.manField a)
    · have hAf : FMulV9.isSubnormalA f a = false := Bool.eq_false_iff.mpr hA
      simpa [hAf] using manLeftShiftOf_le_v9 f (f.manField b)
  · simp [h]

private theorem expMulOf_toInt_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    2 - (f.bias : Int) ≤ (FMulV9.expMulOf f a b).toInt ∧
      (FMulV9.expMulOf f a b).toInt ≤ 3 * (f.bias : Int) := by
  have h := expMulOf_toInt_formula f hf a b ha hb
  have haB := expABiased_toNat_bounds f hf a ha
  have hbB := expABiased_toNat_bounds f hf b hb
  have haI : (1 : Int) ≤ ((FMulV9.expABiasedOf f a).toNat : Int) := by
    exact_mod_cast haB.1
  have hb1 : (1 : Int) ≤ ((FMulV9.expABiasedOf f b).toNat : Int) := by
    exact_mod_cast hbB.1
  have haU : ((FMulV9.expABiasedOf f a).toNat : Int) ≤ 2 * (f.bias : Int) := by
    exact_mod_cast haB.2
  have hbU : ((FMulV9.expABiasedOf f b).toNat : Int) ≤ 2 * (f.bias : Int) := by
    exact_mod_cast hbB.2
  rw [h]
  omega

private theorem expMulAfterShiftOf_toInt_formula (f : Format) (hf : f.Valid)
    (hmb : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV9.expMulAfterShiftOf f a b).toInt =
      (FMulV9.expMulOf f a b).toInt -
        (FMulV9.manLeftShiftOf f a b : Int) := by
  let w := f.eBits + 2
  have hw : 1 ≤ w := by have := hf.1; omega
  have hpow := pow_eBits_eq_two_bias_add_two_v9 f hf
  have hpow1 := pow_eBits_add_one_eq_v9 f hf
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpow1
  have hb1 := bias_ge_one_v9 f hf
  have hb1I : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  have hmbNat : f.mBits ≤ f.bias - 2 := by omega
  have hmbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hmb
  have hE := expMulOf_toInt_bounds f hf a b ha hb
  let s := FMulV9.manLeftShiftOf f a b
  have hsleNat := manLeftShiftOf_le_v9' f a b
  have hsle : (s : Int) ≤ (f.mBits : Int) := by exact_mod_cast hsleNat
  let xs := BitVec.ofNat w s
  have hxs : xs.toInt = (s : Int) := by
    apply toInt_ofNat_small_v9 (w := w) (by omega)
    rw [show w - 1 = f.eBits + 1 by omega, hpow1]
    omega
  have hsubLo : -((2 ^ (w - 1) : Nat) : Int) ≤
      (FMulV9.expMulOf f a b).toInt - xs.toInt := by
    rw [hxs, show w - 1 = f.eBits + 1 by omega, hpow1I]
    have := hE.1; omega
  have hsubHi : (FMulV9.expMulOf f a b).toInt - xs.toInt <
      ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hxs, show w - 1 = f.eBits + 1 by omega, hpow1I]
    have := hE.2; omega
  unfold FMulV9.expMulAfterShiftOf
  rw [toInt_sub_of_range_v9 hw (FMulV9.expMulOf f a b) xs hsubLo hsubHi, hxs]

private theorem rightShiftOf_normal_toNat (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (h : FMulV9.outputSubnormalOf f a b = false) :
    (FMulV9.rightShiftOf f a b).toNat =
      f.mBits - FMulV9.manLeftShiftOf f a b := by
  unfold FMulV9.rightShiftOf FMulV9.normalRightShiftOf
  rw [ite_eq_right (by simp [h])]
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hm_lt := mBits_lt_two_pow_eBits_v9 f hf hm
  have hle : 2 ^ f.eBits ≤ 2 ^ (f.eBits + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem toNat_eq_of_toInt_nonneg_v9 {w : Nat} {x : BitVec w} {d : Nat}
    (h : x.toInt = (d : Int)) (hd : d < 2 ^ w) : x.toNat = d := by
  rw [bitvec_toNat_eq_mod_toInt, h]
  have hmod : ((d : Int) % ((2 ^ w : Nat) : Int)) = (d : Int) := by
    apply Int.emod_eq_of_lt
    · exact_mod_cast Nat.zero_le d
    · exact_mod_cast hd
  rw [hmod]
  simp

private theorem rightShiftOf_subnormal_toNat (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (h : FMulV9.outputSubnormalOf f a b = true) :
    (FMulV9.rightShiftOf f a b).toNat =
      (f.mBits + 1 - (FMulV9.expMulOf f a b).toInt).toNat := by
  let w := f.eBits + 2
  have hw : 1 ≤ w := by have := hf.1; omega
  have hpow := pow_eBits_eq_two_bias_add_two_v9 f hf
  have hpow1 := pow_eBits_add_one_eq_v9 f hf
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpow1
  have hb1 := bias_ge_one_v9 f hf
  have hb1I : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  have hmbNat : f.mBits ≤ f.bias - 2 := by omega
  have hmbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
  have hE := expMulOf_toInt_bounds f hf a b ha hb
  have hsleNat := manLeftShiftOf_le_v9' f a b
  have hsle : (FMulV9.manLeftShiftOf f a b : Int) ≤ (f.mBits : Int) := by
    exact_mod_cast hsleNat
  have hEafter := expMulAfterShiftOf_toInt_formula f hf hm a b ha hb
  -- outputSubnormalStep3 = true means Eafter <= 0
  have hExpLe : (FMulV9.expMulOf f a b).toInt ≤
      (FMulV9.manLeftShiftOf f a b : Int) := by
    have hdec : decide ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0) = true := h
    have hle : (FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0 := by
      simpa using hdec
    omega
  let mm := f.mBits + 1
  let ex := FMulV9.expMulOf f a b
  have hexLo : 2 - (f.bias : Int) ≤ ex.toInt := hE.1
  have hexHi : ex.toInt ≤ 3 * (f.bias : Int) := hE.2
  have hexLe : ex.toInt ≤ (FMulV9.manLeftShiftOf f a b : Int) := by
    have : ex.toInt = (FMulV9.expMulOf f a b).toInt := rfl
    omega
  have hmm : (mm : Int) < ((2 ^ (w - 1) : Nat) : Int) := by
    rw [show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  have hof : (BitVec.ofNat w mm).toInt = (mm : Int) := by
    apply toInt_ofNat_small_v9 (w := w) (by omega)
    exact_mod_cast hmm
  have hsubLo : -((2 ^ (w - 1) : Nat) : Int) ≤
      (BitVec.ofNat w mm).toInt - ex.toInt := by
    rw [hof, show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  have hsubHi : (BitVec.ofNat w mm).toInt - ex.toInt <
      ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hof, show w - 1 = f.eBits + 1 by omega, hpow1I]
    omega
  have hzInt : (BitVec.ofNat w mm - ex).toInt = ((mm : Int) - ex.toInt) := by
    rw [toInt_sub_of_range_v9 hw (BitVec.ofNat w mm) ex hsubLo hsubHi, hof]
  unfold FMulV9.rightShiftOf FMulV9.subnormalRightShiftOf
  rw [ite_eq_left h]
  change (BitVec.ofNat w mm - ex).toNat = (mm - ex.toInt).toNat
  have hdNonneg : 0 ≤ (mm : Int) - ex.toInt := by omega
  have hdLtI : (mm : Int) - ex.toInt < ((2 ^ w : Nat) : Int) := by
    have hH : ((2 ^ (f.eBits + 1) : Nat) : Int) ≤ ((2 ^ w : Nat) : Int) := by
      apply Int.ofNat_le.mpr
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [hpow1I] at hH
    omega
  -- Use toInt equality to convert toNat.
  have hzInt' : (BitVec.ofNat w mm - ex).toInt =
      (((mm : Int) - ex.toInt).toNat : Int) := by
    rw [hzInt]
    exact (Int.toNat_of_nonneg hdNonneg).symm
  have hdltNat : ((mm : Int) - ex.toInt).toNat < 2 ^ w := by
    have h1 : (((mm : Int) - ex.toInt).toNat : Int) < ((2 ^ w : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hdNonneg]
      exact hdLtI
    exact_mod_cast h1
  exact toNat_eq_of_toInt_nonneg_v9 hzInt' hdltNat

private theorem getLsbD_shiftedOf_exact (f : Format) (a b : BitVec f.width) (k : Nat) :
    (FMulV9.shiftedOf f a b).getLsbD k =
      (decide ((FMulV9.rightShiftOf f a b).toNat + k < 2 * f.mBits + 4) &&
        !decide ((FMulV9.rightShiftOf f a b).toNat + k < 2) &&
        (decide ((FMulV9.rightShiftOf f a b).toNat + k - 2 < 2 * f.mBits + 4) &&
          (FMulV9.mulOf f a b).getLsbD
            ((FMulV9.rightShiftOf f a b).toNat + k - 2))) := by
  unfold FMulV9.shiftedOf
  rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  simp only [BitVec.shiftLeft_eq, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]

private theorem getLsbD_shiftedOf (f : Format) (a b : BitVec f.width) (k : Nat) :
    (FMulV9.shiftedOf f a b).getLsbD k =
      (decide ((FMulV9.rightShiftOf f a b).toNat + k < 2 * f.mBits + 4) &&
        !decide ((FMulV9.rightShiftOf f a b).toNat + k < 2) &&
        (FMulV9.mulOf f a b).getLsbD
          ((FMulV9.rightShiftOf f a b).toNat + k - 2)) := by
  rw [getLsbD_shiftedOf_exact]
  by_cases h : (FMulV9.rightShiftOf f a b).toNat + k < 2 * f.mBits + 4
  · have h2 : (FMulV9.rightShiftOf f a b).toNat + k - 2 < 2 * f.mBits + 4 := by
      omega
    simp [h, h2]
  · simp [h]

private theorem shifted_getLsbD_normal (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (h : FMulV9.outputSubnormalOf f a b = false)
    (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ f.mBits + 2) :
    (FMulV9.shiftedOf f a b).getLsbD k =
      (BitVec.shiftLeft (FMulV9.mulOf f a b)
        (FMulV9.manLeftShiftOf f a b)).getLsbD (k + f.mBits - 2) := by
  have hR := rightShiftOf_normal_toNat f hf hm a b h
  have hsle := manLeftShiftOf_le_v9' f a b
  have hm1 := hf.2
  rw [getLsbD_shiftedOf, hR]
  rw [BitVec.shiftLeft_eq, BitVec.getLsbD_shiftLeft]
  rw [show f.mBits - FMulV9.manLeftShiftOf f a b + k =
      k + (f.mBits - FMulV9.manLeftShiftOf f a b) by omega]
  have hwidth : k + f.mBits - 2 < 2 * f.mBits + 2 := by omega
  by_cases hlt : k + (f.mBits - FMulV9.manLeftShiftOf f a b) < 2
  · have hfirst : k + (f.mBits - FMulV9.manLeftShiftOf f a b) < 2 * f.mBits + 4 := by omega
    have hltS : k + f.mBits - 2 < FMulV9.manLeftShiftOf f a b := by omega
    have hdecL : decide (k + (f.mBits - FMulV9.manLeftShiftOf f a b) < 2 * f.mBits + 4) = true := by
      simp [hfirst]
    have hdecLt : decide (k + (f.mBits - FMulV9.manLeftShiftOf f a b) < 2) = true := by
      simp [hlt]
    have hdecW : decide (k + f.mBits - 2 < 2 * f.mBits + 2) = true := by
      simp [hwidth]
    have hdecS : decide (k + f.mBits - 2 < FMulV9.manLeftShiftOf f a b) = true := by
      simp [hltS]
    rw [hdecL, hdecLt, hdecW, hdecS]
    simp
  · have hfirst : k + (f.mBits - FMulV9.manLeftShiftOf f a b) < 2 * f.mBits + 4 := by omega
    have hnotS : ¬ (k + f.mBits - 2 < FMulV9.manLeftShiftOf f a b) := by omega
    have hdecL : decide (k + (f.mBits - FMulV9.manLeftShiftOf f a b) < 2 * f.mBits + 4) = true := by
      simp [hfirst]
    have hdecLt : decide (k + (f.mBits - FMulV9.manLeftShiftOf f a b) < 2) = false := by
      simp [hlt]
    have hdecW : decide (k + f.mBits - 2 < 2 * f.mBits + 2) = true := by
      simp [hwidth]
    have hdecS : decide (k + f.mBits - 2 < FMulV9.manLeftShiftOf f a b) = false := by
      simp [hnotS]
    have hsub : k + (f.mBits - FMulV9.manLeftShiftOf f a b) - 2 =
        k + f.mBits - 2 - FMulV9.manLeftShiftOf f a b := by omega
    rw [hdecL, hdecLt, hdecW, hdecS, hsub]

private theorem zeroExtend_toNat_eq_v9 {w v : Nat} (h : w ≤ v) (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  calc
    x.toNat < 2 ^ w := x.isLt
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h

private theorem manAActual_lt_two_pow (f : Format) (x : BitVec f.width) :
    (FMulV9.manAActualOf f x).toNat < 2 ^ (f.mBits + 1) := by
  have := (FMulV9.manAActualOf f x).isLt
  exact this

private theorem manBActual_lt_two_pow (f : Format) (x : BitVec f.width) :
    (FMulV9.manBActualOf f x).toNat < 2 ^ (f.mBits + 1) := by
  have := (FMulV9.manBActualOf f x).isLt
  exact this

private theorem isSub_normal_eq_false (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x)
    (h : FMulV9.isSubnormalA f x = false) :
    (f.expField x).toNat = 0 → False := by
  intro he
  have hsub : FMulV9.isSubnormalA f x = true := by
    have h6 : FMulV6.isSubnormalA f x = true := (finite_exp_zero_iff f x hx).mp he
    simpa [isSubnormalA_eq_v6] using h6
  rw [h] at hsub
  exact Bool.noConfusion hsub

private theorem manAActual_subnormal_lt (f : Format) (x : BitVec f.width)
    (hx : FMulV9.isSubnormalA f x = true) :
    (FMulV9.manAActualOf f x).toNat <
      2 ^ (f.mBits - FMulV3.manLeftShiftOf f (f.manField x) + 1) := by
  have hdec : decide ((f.expField x).toNat = 0) = true ∧
      decide ((f.manField x).toNat ≠ 0) = true := by
    unfold FMulV9.isSubnormalA FMulV3.isSubnormalField at hx
    simpa using hx
  have he : (f.expField x).toNat = 0 := by simpa using hdec.1
  have hmanne : (f.manField x).toNat ≠ 0 := by simpa using hdec.2
  have hAA : (FMulV9.manAActualOf f x).toNat = (f.manField x).toNat := by
    unfold FMulV9.manAActualOf
    simp only [he, ite_true]
    rw [zeroExtend_toNat_eq_v9 (by omega : f.mBits ≤ f.mBits + 1)]
  rw [hAA]
  have hlog : Nat.log2 (f.manField x).toNat < f.mBits := by
    apply (Nat.log2_lt hmanne).mpr
    exact manField_toNat_lt f x
  have hlt := Nat.lt_log2_self (n := (f.manField x).toNat)
  have hsh : FMulV3.manLeftShiftOf f (f.manField x) =
      f.mBits - Nat.log2 (f.manField x).toNat := by
    unfold FMulV3.manLeftShiftOf
    simp [hmanne]
  have hexp : f.mBits - (f.mBits - Nat.log2 (f.manField x).toNat) + 1 =
      Nat.log2 (f.manField x).toNat + 1 := by omega
  rw [hsh, hexp]
  exact hlt

private theorem manBActual_subnormal_lt (f : Format) (x : BitVec f.width)
    (hx : FMulV9.isSubnormalB f x = true) :
    (FMulV9.manBActualOf f x).toNat <
      2 ^ (f.mBits - FMulV3.manLeftShiftOf f (f.manField x) + 1) := by
  have hdec : decide ((f.expField x).toNat = 0) = true ∧
      decide ((f.manField x).toNat ≠ 0) = true := by
    unfold FMulV9.isSubnormalB FMulV3.isSubnormalField at hx
    simpa using hx
  have he : (f.expField x).toNat = 0 := by simpa using hdec.1
  have hmanne : (f.manField x).toNat ≠ 0 := by simpa using hdec.2
  have hBB : (FMulV9.manBActualOf f x).toNat = (f.manField x).toNat := by
    unfold FMulV9.manBActualOf
    simp only [he, ite_true]
    rw [zeroExtend_toNat_eq_v9 (by omega : f.mBits ≤ f.mBits + 1)]
  rw [hBB]
  have hlog : Nat.log2 (f.manField x).toNat < f.mBits := by
    apply (Nat.log2_lt hmanne).mpr
    exact manField_toNat_lt f x
  have hlt := Nat.lt_log2_self (n := (f.manField x).toNat)
  have hsh : FMulV3.manLeftShiftOf f (f.manField x) =
      f.mBits - Nat.log2 (f.manField x).toNat := by
    unfold FMulV3.manLeftShiftOf
    simp [hmanne]
  have hexp : f.mBits - (f.mBits - Nat.log2 (f.manField x).toNat) + 1 =
      Nat.log2 (f.manField x).toNat + 1 := by omega
  rw [hsh, hexp]
  exact hlt

private theorem manLeftShift_when_A_subnormal (f : Format) (a b : BitVec f.width)
    (hA : FMulV9.isSubnormalA f a = true) :
    FMulV9.manLeftShiftOf f a b = FMulV3.manLeftShiftOf f (f.manField a) := by
  unfold FMulV9.manLeftShiftOf FMulV9.manSubnormalOf
  have hsub : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = true := by
    simp [hA]
  rw [ite_eq_left hsub, ite_eq_left hA]

private theorem manLeftShift_when_B_subnormal (f : Format) (a b : BitVec f.width)
    (hA : FMulV9.isSubnormalA f a = false)
    (hB : FMulV9.isSubnormalB f b = true) :
    FMulV9.manLeftShiftOf f a b = FMulV3.manLeftShiftOf f (f.manField b) := by
  unfold FMulV9.manLeftShiftOf FMulV9.manSubnormalOf
  have hsub : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = true := by
    simp [hA, hB]
  have hnot : ¬ (FMulV9.isSubnormalA f a = true) := by simp [hA]
  rw [ite_eq_left hsub, ite_eq_right hnot]

private theorem mul_lt_two_pow_of_finite (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width)
    (_ha : f.isFiniteNonzero a) (_hb : f.isFiniteNonzero b) :
    (FMulV9.mulOf f a b).toNat <
      2 ^ (2 * f.mBits - FMulV9.manLeftShiftOf f a b + 2) := by
  have hmul : FMulV9.mulOf f a b =
      FMulV3.mulOf f (FMulV9.manAActualOf f a) (FMulV9.manBActualOf f b) := rfl
  have hprod : (FMulV9.mulOf f a b).toNat =
      (FMulV9.manAActualOf f a).toNat * (FMulV9.manBActualOf f b).toNat := by
    rw [hmul, FMulV3.mulOf_toNat]
  rw [hprod]
  have hAlo := manAActual_lt_two_pow f a
  have hBlo := manBActual_lt_two_pow f b
  by_cases hsub : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = true
  · by_cases hA : FMulV9.isSubnormalA f a = true
    · have hA_lt := manAActual_subnormal_lt f a hA
      have hs : FMulV9.manLeftShiftOf f a b =
          FMulV3.manLeftShiftOf f (f.manField a) :=
        manLeftShift_when_A_subnormal f a b hA
      have hprodlt := Nat.mul_lt_mul'' hA_lt hBlo
      rw [hs]
      have hpow : 2 ^ (f.mBits - FMulV3.manLeftShiftOf f (f.manField a) + 1) *
          2 ^ (f.mBits + 1) =
          2 ^ (2 * f.mBits - FMulV3.manLeftShiftOf f (f.manField a) + 2) := by
        rw [← Nat.pow_add]
        congr 1
        have hsle := manLeftShiftOf_le_v9 f (f.manField a)
        omega
      rw [← hpow]
      exact hprodlt
    · have hAf : FMulV9.isSubnormalA f a = false := Bool.eq_false_iff.mpr hA
      have hB : FMulV9.isSubnormalB f b = true := by
        rcases Bool.or_eq_true_iff.mp hsub with h | h
        · exact absurd h hA
        · exact h
      have hB_lt := manBActual_subnormal_lt f b hB
      have hs : FMulV9.manLeftShiftOf f a b =
          FMulV3.manLeftShiftOf f (f.manField b) :=
        manLeftShift_when_B_subnormal f a b hAf hB
      rw [hs]
      rw [Nat.mul_comm]
      have hprodlt := Nat.mul_lt_mul'' hB_lt hAlo
      have hpow : 2 ^ (f.mBits - FMulV3.manLeftShiftOf f (f.manField b) + 1) *
          2 ^ (f.mBits + 1) =
          2 ^ (2 * f.mBits - FMulV3.manLeftShiftOf f (f.manField b) + 2) := by
        rw [← Nat.pow_add]
        congr 1
        have hsle := manLeftShiftOf_le_v9 f (f.manField b)
        omega
      rw [← hpow]
      exact hprodlt
  · have hsubf : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = false :=
      Bool.eq_false_iff.mpr hsub
    have hs0 := manLeftShift_eq_zero_if_not_hasSub f a b hsubf
    have hprodlt := Nat.mul_lt_mul'' hAlo hBlo
    rw [hs0]
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) =
        2 ^ (2 * f.mBits - 0 + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [← hpow]
    exact hprodlt

private theorem mul_getLsbD_ge_false (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (i : Nat)
    (hi : 2 * f.mBits - FMulV9.manLeftShiftOf f a b + 2 ≤ i) :
    (FMulV9.mulOf f a b).getLsbD i = false := by
  have hlt := mul_lt_two_pow_of_finite f hf a b ha hb
  have hi' : 2 ^ (2 * f.mBits - FMulV9.manLeftShiftOf f a b + 2) ≤ 2 ^ i :=
    Nat.pow_le_pow_right (by decide) hi
  have hxl : (FMulV9.mulOf f a b).toNat < 2 ^ i := Nat.lt_of_lt_of_le hlt hi'
  rw [getLsbD_eq_decide_mod]
  have hmodlt : (FMulV9.mulOf f a b).toNat % 2 ^ (i + 1) < 2 ^ i := by
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hxl
  have hnot : ¬ (2 ^ i ≤ (FMulV9.mulOf f a b).toNat % 2 ^ (i + 1)) := by omega
  simp [hnot]

private theorem shifted_getLsbD_subnormal (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (h : FMulV9.outputSubnormalOf f a b = true)
    (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ f.mBits + 2) :
    (FMulV9.shiftedOf f a b).getLsbD k =
      (BitVec.shiftLeft (FMulV9.mulOf f a b)
        (FMulV9.manLeftShiftOf f a b)).getLsbD
        ((((k + f.mBits - 1 : Nat) : Int) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat) := by
  have hR := rightShiftOf_subnormal_toNat f hf hm a b ha hb h
  have hEafter := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hAfterFormula := expMulAfterShiftOf_toInt_formula f hf hm a b ha hb
  have hAfterLe : (FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0 := by
    have hd : decide ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0) = true := h
    simpa using hd
  have hE6le : (FMulV6.expMulAfterLeftShiftOf f a b).toInt + (f.bias : Int) ≤ 0 := by
    omega
  have hEMeq : (FMulV9.expMulOf f a b).toInt =
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt + (f.bias : Int) +
        (FMulV9.manLeftShiftOf f a b : Int) := by omega
  have hSleNat := manLeftShiftOf_le_v9' f a b
  have hSle : (FMulV9.manLeftShiftOf f a b : Int) ≤ (f.mBits : Int) := by
    exact_mod_cast hSleNat
  have hEMleS : (FMulV9.expMulOf f a b).toInt ≤
      (FMulV9.manLeftShiftOf f a b : Int) := by omega
  have hRintNonneg : 0 ≤ ((f.mBits : Int) + 1 -
      (FMulV9.expMulOf f a b).toInt) := by omega
  have hRint : ((FMulV9.rightShiftOf f a b).toNat : Int) =
      ((f.mBits : Int) + 1 - (FMulV9.expMulOf f a b).toInt) := by
    rw [hR]
    exact Int.toNat_of_nonneg hRintNonneg
  have hKn : 1 ≤ k + f.mBits - 1 := by have := hf.2; omega
  have hKI : (1 : Int) ≤ ((k + f.mBits - 1 : Nat) : Int) := by exact_mod_cast hKn
  have hJnonneg : 0 ≤ (((k + f.mBits - 1 : Nat) : Int) -
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)) := by omega
  have hJtoNat :
      (((((k + f.mBits - 1 : Nat) : Int) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat : Nat) : Int) =
        (((k + f.mBits - 1 : Nat) : Int) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)) :=
    Int.toNat_of_nonneg hJnonneg
  let j := ((((k + f.mBits - 1 : Nat) : Int) -
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat)
  have hjInt : (j : Int) = (((k + f.mBits - 1 : Nat) : Int) -
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)) := hJtoNat
  have hRjk : ((FMulV9.rightShiftOf f a b).toNat : Int) + (k : Int) =
      (j : Int) - (FMulV9.manLeftShiftOf f a b : Int) + 2 := by
    omega
  have hIdx : (FMulV9.rightShiftOf f a b).toNat + k - 2 =
      j - FMulV9.manLeftShiftOf f a b := by omega
  have hRkHi : (FMulV9.rightShiftOf f a b).toNat + k < 2 * f.mBits + 4 ↔
      j < 2 * f.mBits + 2 + FMulV9.manLeftShiftOf f a b := by omega
  change (FMulV9.shiftedOf f a b).getLsbD k =
    (BitVec.shiftLeft (FMulV9.mulOf f a b)
      (FMulV9.manLeftShiftOf f a b)).getLsbD j
  rw [getLsbD_shiftedOf]
  rw [BitVec.shiftLeft_eq, BitVec.getLsbD_shiftLeft]
  by_cases hlt : (FMulV9.rightShiftOf f a b).toNat + k < 2
  · have hjS : j < FMulV9.manLeftShiftOf f a b := by omega
    have hdec : decide ((FMulV9.rightShiftOf f a b).toNat + k < 2) = true := by
      simp [hlt]
    have hdecj : decide (j < FMulV9.manLeftShiftOf f a b) = true := by
      simp [hjS]
    rw [hdec, hdecj]
    simp
  · have hge : 2 ≤ (FMulV9.rightShiftOf f a b).toNat + k := by omega
    have hjS : FMulV9.manLeftShiftOf f a b ≤ j := by omega
    have hnotS : ¬ (j < FMulV9.manLeftShiftOf f a b) := by omega
    have hdec : decide ((FMulV9.rightShiftOf f a b).toNat + k < 2) = false := by
      simp [hlt]
    have hdecj : decide (j < FMulV9.manLeftShiftOf f a b) = false := by
      simp [hnotS]
    have hIdx' : (FMulV9.rightShiftOf f a b).toNat + k - 2 =
        j - FMulV9.manLeftShiftOf f a b := hIdx
    rw [hdec, hdecj, hIdx']
    by_cases hjw : j < 2 * f.mBits + 2
    · have hRw : (FMulV9.rightShiftOf f a b).toNat + k < 2 * f.mBits + 4 := by
        omega
      have hdecL : decide ((FMulV9.rightShiftOf f a b).toNat + k < 2 * f.mBits + 4) = true := by
        simp [hRw]
      have hdecR : decide (j < 2 * f.mBits + 2) = true := by simp [hjw]
      rw [hdecL, hdecR]
    · have hdecR : decide (j < 2 * f.mBits + 2) = false := by simp [hjw]
      rw [hdecR]
      by_cases hRcond : (FMulV9.rightShiftOf f a b).toNat + k < 2 * f.mBits + 4
      · have hdecL : decide ((FMulV9.rightShiftOf f a b).toNat + k < 2 * f.mBits + 4) = true := by
          simp [hRcond]
        have hbit : (FMulV9.mulOf f a b).getLsbD
            (j - FMulV9.manLeftShiftOf f a b) = false := by
          apply mul_getLsbD_ge_false f hf a b ha hb
          omega
        rw [hdecL, hbit]
        simp
      · have hdecL : decide ((FMulV9.rightShiftOf f a b).toNat + k < 2 * f.mBits + 4) = false := by
          simp [hRcond]
        rw [hdecL]

private theorem stepCarry_eq_v6_mulAdjusted (f : Format) (_hf : f.Valid)
    (_hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV9.stepCarryOf f a b =
      (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) := by
  unfold FMulV9.stepCarryOf FMulV9.carryOf
  rw [mul_eq_v6 f a b ha hb, mulAdjusted_eq_shift f a b ha hb]
  rw [BitVec.shiftLeft_eq, BitVec.getLsbD_shiftLeft]
  have hsle := manLeftShiftOf_le_v9' f a b
  have hwidth : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
  have hnot : ¬ (2 * f.mBits + 1 < FMulV9.manLeftShiftOf f a b) := by omega
  simp [hnot, hwidth]

private theorem expMulAfterShiftOf_toInt_bounds (f : Format) (hf : f.Valid)
    (hmb : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    2 - (f.bias : Int) - (f.mBits : Int) ≤
        (FMulV9.expMulAfterShiftOf f a b).toInt ∧
      (FMulV9.expMulAfterShiftOf f a b).toInt ≤ 3 * (f.bias : Int) := by
  have hform := expMulAfterShiftOf_toInt_formula f hf hmb a b ha hb
  have hE := expMulOf_toInt_bounds f hf a b ha hb
  have hsNat := manLeftShiftOf_le_v9' f a b
  have hsI : (FMulV9.manLeftShiftOf f a b : Int) ≤ (f.mBits : Int) := by
    exact_mod_cast hsNat
  omega

private theorem v6_step3_expMulAdj_toInt (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV6.step3Of f a b).expMulAdj.toInt =
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt +
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1)
          then (1 : Int) else 0) := by
  have hw : 1 ≤ f.eBits + 2 := by have := hf.1; omega
  have hpow1 := pow_eBits_add_one_eq_v9 f hf
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpow1
  have hb1 := bias_ge_one_v9 f hf
  have hb1I : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  have hmBI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
  have hEafter := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hEb := expMulAfterShiftOf_toInt_bounds f hf hm a b ha hb
  have h1 : (BitVec.ofNat (f.eBits + 2) 1).toInt = 1 := by
    apply toInt_ofNat_small_v9 (w := f.eBits + 2) (by omega)
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1]
    omega
  unfold FMulV6.step3Of
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    rw [toInt_add_of_range_v9 hw (FMulV6.expMulAfterLeftShiftOf f a b)
      (BitVec.ofNat (f.eBits + 2) 1)]
    · rw [h1]
    · -- lower bound
      rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1I]
      have := hEb.1
      omega
    · -- upper bound
      rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1I]
      have := hEb.2
      omega
  · have hcf : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    omega

private theorem tinyAfterShift_eq_v6_outputSubnormal (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV9.tinyAfterShiftOf f a b = FMulV6.outputSubnormalOf f a b := by
  have hEafter := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hcarry := stepCarry_eq_v6_mulAdjusted f hf hm a b ha hb
  have hAdj := v6_step3_expMulAdj_toInt f hf hm a b ha hb
  have hout : FMulV6.outputSubnormalOf f a b =
      decide ((FMulV6.expMulAfterLeftShiftOf f a b).toInt +
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1)
          then (1 : Int) else 0) < f.eMin) := by
    unfold FMulV6.outputSubnormalOf
    rw [hAdj]
  unfold FMulV9.tinyAfterShiftOf
  rw [hout, hcarry]
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rw [eMin_eq_v9]
    constructor
    · intro h
      rcases h with hneg | ⟨hzero, hnot⟩
      · omega
      · simp at hnot
    · intro hlt
      left; omega
  · have hcf : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rw [eMin_eq_v9]
    constructor
    · intro h
      rcases h with hneg | ⟨hzero, hnot⟩
      · omega
      · omega
    · intro hlt
      by_cases hneg : (FMulV9.expMulAfterShiftOf f a b).toInt < 0
      · exact Or.inl hneg
      · right
        constructor
        · omega
        · simp

private theorem manAActual_toNat_formula (f : Format) (x : BitVec f.width) :
    (FMulV9.manAActualOf f x).toNat =
      if (f.expField x).toNat = 0 then (f.manField x).toNat
      else 2 ^ f.mBits + (f.manField x).toNat := by
  unfold FMulV9.manAActualOf
  by_cases he : (f.expField x).toNat = 0
  · simp only [he, ite_true]
    rw [zeroExtend_toNat_eq_v9 (by omega : f.mBits ≤ f.mBits + 1)]
  · simp only [he, ite_false]
    have hlt : (f.manField x).toNat < 2 ^ f.mBits := manField_toNat_lt f x
    have hsumlt : (BitVec.zeroExtend (f.mBits + 1) (f.manField x)).toNat +
        (BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)).toNat < 2 ^ (f.mBits + 1) := by
      rw [zeroExtend_toNat_eq_v9 (by omega : f.mBits ≤ f.mBits + 1)]
      rw [BitVec.toNat_ofNat]
      have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
        rw [Nat.pow_succ]; have := Nat.two_pow_pos f.mBits; omega
      have hmod : 2 ^ f.mBits % 2 ^ (f.mBits + 1) = 2 ^ f.mBits := Nat.mod_eq_of_lt hpow
      rw [hmod]
      have h2 : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by rw [Nat.pow_succ]; omega
      omega
    rw [BitVec.toNat_add_of_lt hsumlt]
    rw [zeroExtend_toNat_eq_v9 (by omega : f.mBits ≤ f.mBits + 1)]
    rw [BitVec.toNat_ofNat]
    have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos f.mBits; omega
    rw [Nat.mod_eq_of_lt hpow]
    omega

private theorem manBActual_toNat_formula (f : Format) (x : BitVec f.width) :
    (FMulV9.manBActualOf f x).toNat =
      if (f.expField x).toNat = 0 then (f.manField x).toNat
      else 2 ^ f.mBits + (f.manField x).toNat := by
  unfold FMulV9.manBActualOf
  by_cases he : (f.expField x).toNat = 0
  · simp only [he, ite_true]
    rw [zeroExtend_toNat_eq_v9 (by omega : f.mBits ≤ f.mBits + 1)]
  · simp only [he, ite_false]
    have hlt : (f.manField x).toNat < 2 ^ f.mBits := manField_toNat_lt f x
    have hsumlt : (BitVec.zeroExtend (f.mBits + 1) (f.manField x)).toNat +
        (BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)).toNat < 2 ^ (f.mBits + 1) := by
      rw [zeroExtend_toNat_eq_v9 (by omega : f.mBits ≤ f.mBits + 1)]
      rw [BitVec.toNat_ofNat]
      have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
        rw [Nat.pow_succ]; have := Nat.two_pow_pos f.mBits; omega
      have hmod : 2 ^ f.mBits % 2 ^ (f.mBits + 1) = 2 ^ f.mBits := Nat.mod_eq_of_lt hpow
      rw [hmod]
      have h2 : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by rw [Nat.pow_succ]; omega
      omega
    rw [BitVec.toNat_add_of_lt hsumlt]
    rw [zeroExtend_toNat_eq_v9 (by omega : f.mBits ≤ f.mBits + 1)]
    rw [BitVec.toNat_ofNat]
    have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos f.mBits; omega
    rw [Nat.mod_eq_of_lt hpow]
    omega

private theorem normMan_eq_mul_shift_v9 (f : Format) (_hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hsub : FMulV3.isSubnormalField f e m = true) :
    FMulV3.normMan f e m =
      m.toNat * 2 ^ FMulV3.manLeftShiftOf f m := by
  have hmne : m.toNat ≠ 0 := by
    simp [FMulV3.isSubnormalField, decide_eq_true_eq] at hsub
    exact hsub.2
  have hspec : FMulV3.specIsSubnormal f e m = true := by
    simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hsub
  unfold FMulV3.normMan FMulV3.manLeftShiftOf
  simp [hspec, hmne]

private theorem normMan_normal_eq_v9 (f : Format) (_hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hnot : FMulV3.isSubnormalField f e m = false) :
    FMulV3.normMan f e m = 2 ^ f.mBits + m.toNat := by
  have hspec : FMulV3.specIsSubnormal f e m = false := by
    simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hnot
  unfold FMulV3.normMan
  simp [hspec]

private theorem normMan_mul_lt_v9 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    FMulV3.normMan f (f.expField a) (f.manField a) *
        FMulV3.normMan f (f.expField b) (f.manField b) <
      2 ^ (2 * f.mBits + 2) := by
  have ha := (FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)).2
  have hb := (FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)).2
  have h := Nat.mul_lt_mul'' ha hb
  have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) =
      2 ^ (2 * f.mBits + 2) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rwa [hpow] at h

private theorem mulAdjusted_eq_v3_v9 (f : Format) (hf : f.Valid)
    (_hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true)) :
    FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)) := by
  apply BitVec.eq_of_toNat_eq
  rw [FMulV3.mulOf_toNat,
    FMulV3.manActualOf_toNat f hf (f.expField a) (f.manField a),
    FMulV3.manActualOf_toNat f hf (f.expField b) (f.manField b)]
  have hlt := normMan_mul_lt_v9 f hf a b
  have hAexp : ((f.expField a).toNat = 0) ↔ FMulV9.isSubnormalA f a = true := by
    have h := finite_exp_zero_iff f a ha
    simpa [isSubnormalA_eq_v6] using h
  have hBexp : ((f.expField b).toNat = 0) ↔ FMulV9.isSubnormalB f b = true := by
    have h := finite_exp_zero_iff f b hb
    change ((f.expField b).toNat = 0) ↔ FMulV6.isSubnormalB f b = true at h
    simpa [isSubnormalB_eq_v6] using h
  rw [mulAdjusted_eq_shift f a b ha hb]
  rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmulToNat : (FMulV6.mulOf f a b).toNat =
      (FMulV9.manAActualOf f a).toNat * (FMulV9.manBActualOf f b).toNat := by
    have h : FMulV6.mulOf f a b =
        FMulV3.mulOf f (FMulV6.manAActualOf f a) (FMulV6.manBActualOf f b) := rfl
    rw [h, FMulV3.mulOf_toNat, ← manAActual_eq_v6 f a ha, ← manBActual_eq_v6 f b hb]
  rw [hmulToNat]
  by_cases hA : FMulV9.isSubnormalA f a = true
  · have hB : FMulV9.isSubnormalB f b = false := by
      by_cases hBt : FMulV9.isSubnormalB f b = true
      · exfalso; exact hnotboth ⟨hA, hBt⟩
      · exact Bool.eq_false_iff.mpr hBt
    have heA : (f.expField a).toNat = 0 := hAexp.mpr hA
    have heB : (f.expField b).toNat ≠ 0 := fun h => by
      have hB' := hBexp.mp h; rw [hB] at hB'; exact Bool.noConfusion hB'
    have hAfield : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
      simpa [FMulV9.isSubnormalA] using hA
    have hBfield : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = false := by
      simpa [FMulV9.isSubnormalB] using hB
    have hhas : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = true := by
      simp [hA]
    have hs : FMulV9.manLeftShiftOf f a b =
        FMulV3.manLeftShiftOf f (f.manField a) :=
      manLeftShift_when_A_subnormal f a b hA
    rw [manAActual_toNat_formula, manBActual_toNat_formula]
    simp only [heA, ite_true, heB, ite_false]
    rw [hs]
    have hAnorm := normMan_eq_mul_shift_v9 f hf _ _ hAfield
    have hBnorm := normMan_normal_eq_v9 f hf _ _ hBfield
    rw [show ((f.manField a).toNat * (2 ^ f.mBits + (f.manField b).toNat)) *
          2 ^ FMulV3.manLeftShiftOf f (f.manField a) =
        FMulV3.normMan f (f.expField a) (f.manField a) *
          FMulV3.normMan f (f.expField b) (f.manField b) by
      rw [hAnorm, hBnorm]; ac_rfl]
    rw [Nat.mod_eq_of_lt hlt]
  · have hAf : FMulV9.isSubnormalA f a = false := Bool.eq_false_iff.mpr hA
    have heA : (f.expField a).toNat ≠ 0 := fun h => by
      have hA' := hAexp.mp h; rw [hAf] at hA'; exact Bool.noConfusion hA'
    have hAfield : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = false := by
      simpa [FMulV9.isSubnormalA] using hAf
    by_cases hB : FMulV9.isSubnormalB f b = true
    · have heB : (f.expField b).toNat = 0 := hBexp.mpr hB
      have hBfield : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = true := by
        simpa [FMulV9.isSubnormalB] using hB
      have hhas : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = true := by
        simp [hB]
      have hs : FMulV9.manLeftShiftOf f a b =
          FMulV3.manLeftShiftOf f (f.manField b) :=
        manLeftShift_when_B_subnormal f a b hAf hB
      rw [manAActual_toNat_formula, manBActual_toNat_formula]
      simp only [heA, ite_false, heB, ite_true]
      rw [hs]
      have hAnorm := normMan_normal_eq_v9 f hf _ _ hAfield
      have hBnorm := normMan_eq_mul_shift_v9 f hf _ _ hBfield
      rw [show ((2 ^ f.mBits + (f.manField a).toNat) * (f.manField b).toNat) *
            2 ^ FMulV3.manLeftShiftOf f (f.manField b) =
          FMulV3.normMan f (f.expField a) (f.manField a) *
            FMulV3.normMan f (f.expField b) (f.manField b) by
        rw [hAnorm, hBnorm]; ac_rfl]
      rw [Nat.mod_eq_of_lt hlt]
    · have hBf : FMulV9.isSubnormalB f b = false := Bool.eq_false_iff.mpr hB
      have heB : (f.expField b).toNat ≠ 0 := fun h => by
        have hB' := hBexp.mp h; rw [hBf] at hB'; exact Bool.noConfusion hB'
      have hBfield : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = false := by
        simpa [FMulV9.isSubnormalB] using hBf
      have hhasf : (FMulV9.isSubnormalA f a || FMulV9.isSubnormalB f b) = false := by
        simp [hAf, hBf]
      have hs0 : FMulV9.manLeftShiftOf f a b = 0 :=
        manLeftShift_eq_zero_if_not_hasSub f a b hhasf
      rw [manAActual_toNat_formula, manBActual_toNat_formula]
      simp only [heA, ite_false, heB, ite_false]
      rw [hs0]
      have hAnorm := normMan_normal_eq_v9 f hf _ _ hAfield
      have hBnorm := normMan_normal_eq_v9 f hf _ _ hBfield
      have hlt' := hlt
      rw [hAnorm, hBnorm] at hlt'
      rw [hAnorm, hBnorm]
      simp only [Nat.pow_zero, Nat.mul_one]
      rw [Nat.mod_eq_of_lt hlt']

private theorem mulAdjusted_getLsbD_lead (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false) :
    (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits) = true := by
  let A := FMulV3.manActualOf f (f.expField a) (f.manField a)
  let B := FMulV3.manActualOf f (f.expField b) (f.manField b)
  have hmul := mulAdjusted_eq_v3_v9 f hf hm a b ha hb hnotboth
  have hAt : A.toNat = FMulV3.normMan f (f.expField a) (f.manField a) :=
    FMulV3.manActualOf_toNat f hf _ _
  have hBt : B.toNat = FMulV3.normMan f (f.expField b) (f.manField b) :=
    FMulV3.manActualOf_toNat f hf _ _
  have hAlo : 2 ^ f.mBits ≤ A.toNat := by
    rw [hAt]; exact (FMulV3.normMan_bounds f hf _ _).1
  have hBlo : 2 ^ f.mBits ≤ B.toNat := by
    rw [hBt]; exact (FMulV3.normMan_bounds f hf _ _).1
  have hMlo : 2 ^ (2 * f.mBits) ≤ A.toNat * B.toNat := by
    calc
      2 ^ (2 * f.mBits) = 2 ^ f.mBits * 2 ^ f.mBits := by
        rw [show 2 * f.mBits = f.mBits + f.mBits by omega, Nat.pow_add]
      _ ≤ A.toNat * B.toNat := Nat.mul_le_mul hAlo hBlo
  have hMhi : A.toNat * B.toNat < 2 ^ (2 * f.mBits + 2) := by
    have h := normMan_mul_lt_v9 f hf a b
    rw [← hAt, ← hBt] at h
    exact h
  have hc' : (FMulV3.mulOf f A B).getLsbD (2 * f.mBits + 1) = false := by
    rw [← hmul]; exact hc
  have hnotle : ¬ 2 ^ (2 * f.mBits + 1) ≤ A.toNat * B.toNat := by
    intro hle
    have htrue := (FMulV3.mulOf_carry_iff f A B).mpr hle
    rw [hc'] at htrue
    exact Bool.noConfusion htrue
  have hlt : A.toNat * B.toNat < 2 ^ (2 * f.mBits + 1) := by omega
  rw [hmul]
  refine (getLsbD_eq_true_iff_two_pow_le (FMulV3.mulOf f A B)
    (2 * f.mBits) ?_).mpr ?_
  · rw [FMulV3.mulOf_toNat]; exact hlt
  · rw [FMulV3.mulOf_toNat]; exact hMlo

private theorem v6_step3_resMan_getLsbD (f : Format) (a b : BitVec f.width)
    (i : Nat) (hi : i < f.mBits) :
    (FMulV6.step3Of f a b).resMan.getLsbD i =
      if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
      then (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits + 1 + i)
      else (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits + i) := by
  unfold FMulV6.step3Of FMulV2.resManOf FMulV1.resMan FMulV1.mulAdj
  dsimp only
  have hcond : f.mBits + i < 2 * f.mBits + 1 := by omega
  have hidx : 1 + (f.mBits + i) = f.mBits + 1 + i := by omega
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp [hi, hcond, hidx]
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp [hi, hcond]

private theorem v6_step3_roundBit_eq (f : Format) (a b : BitVec f.width) :
    (FMulV6.step3Of f a b).roundBit =
      if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
      then (FMulV6.mulLeftShiftedOf f a b).getLsbD f.mBits
      else (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits - 1) := by
  unfold FMulV6.step3Of FMulV2.roundBitOf
  dsimp only
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]

private theorem v6_step3_stickyBit_eq (f : Format) (a b : BitVec f.width) :
    (FMulV6.step3Of f a b).stickyBit =
      if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
      then decide ((FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ f.mBits ≠ 0)
      else decide ((FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ (f.mBits - 1) ≠ 0) := by
  unfold FMulV6.step3Of FMulV2.stickyBitOf
  dsimp only
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]

private theorem getLsbD_false_of_lt_pow_v9 {w : Nat} (x : BitVec w) (i : Nat)
    (h : x.toNat < 2 ^ i) : x.getLsbD i = false := by
  rw [getLsbD_eq_decide_mod]
  have hmod : x.toNat % 2 ^ (i + 1) ≤ x.toNat := Nat.mod_le _ _
  have hnot : ¬ (2 ^ i ≤ x.toNat % 2 ^ (i + 1)) := by omega
  simp [hnot]

private theorem manWithOne_getLsbD_low (f : Format) (hf : f.Valid)
    (r : BitVec f.mBits) (j : Nat) (hj : j < f.mBits) :
    (f.manWithOne r).getLsbD j = r.getLsbD j := by
  rw [getLsbD_eq_decide_mod, getLsbD_eq_decide_mod,
    manWithOne_toNat f hf]
  have hdvd : 2 ^ (j + 1) ∣ 2 ^ f.mBits := by
    apply Nat.pow_dvd_pow
    omega
  have hmod0 : 2 ^ f.mBits % 2 ^ (j + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmod : (2 ^ f.mBits + r.toNat) % 2 ^ (j + 1) =
      r.toNat % 2 ^ (j + 1) := by
    rw [Nat.add_mod, hmod0, Nat.zero_add, Nat.mod_mod]
  rw [hmod]

private theorem manWithOne_getLsbD_top (f : Format) (hf : f.Valid)
    (r : BitVec f.mBits) :
    (f.manWithOne r).getLsbD f.mBits = true := by
  rw [getLsbD_eq_decide_mod, manWithOne_toNat f hf]
  have hr := r.isLt
  have hlt : 2 ^ f.mBits + r.toNat < 2 ^ (f.mBits + 1) := by
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  rw [Nat.mod_eq_of_lt hlt]
  have : 2 ^ f.mBits ≤ 2 ^ f.mBits + r.toNat := Nat.le_add_right _ _
  simp [this]

private theorem v6_manWithLeadingOne_eq (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true)) :
    FMulV3.manWithLeadingOneOf f (FMulV6.step3Of f a b).resMan =
      BitVec.setWidth (f.mBits + 1)
        ((FMulV6.mulLeftShiftedOf f a b) >>>
          (f.mBits + (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
            (2 * f.mBits + 1) = true then 1 else 0))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hw : FMulV3.manWithLeadingOneOf f (FMulV6.step3Of f a b).resMan =
      f.manWithOne (FMulV6.step3Of f a b).resMan := rfl
  rw [hw, BitVec.getLsbD_setWidth]
  have hjlt : decide (j < f.mBits + 1) = true := by simp [hj]
  rw [hjlt, Bool.true_and, BitVec.getLsbD_ushiftRight]
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · have hbit : (f.manWithOne (FMulV6.step3Of f a b).resMan).getLsbD j =
        (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits + 1 + j) := by
      by_cases hjm : j < f.mBits
      · rw [manWithOne_getLsbD_low f hf _ j hjm,
          v6_step3_resMan_getLsbD f a b j hjm]
        simp only [hc, ite_true]
      · have hjmeq : j = f.mBits := by omega
        subst hjmeq
        rw [manWithOne_getLsbD_top f hf]
        have hidx : f.mBits + 1 + f.mBits = 2 * f.mBits + 1 := by omega
        rw [hidx, hc]
    rw [hbit]
    simp [hc]
  · have hcf := Bool.eq_false_iff.mpr hc
    have hcfe : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
      rw [← BitVec.getLsbD_eq_getElem (x := FMulV6.mulLeftShiftedOf f a b)
        (i := 2 * f.mBits + 1) (by omega)]
      exact hcf
    have hlead := mulAdjusted_getLsbD_lead f hf hm a b ha hb hnotboth hcf
    have hbit : (f.manWithOne (FMulV6.step3Of f a b).resMan).getLsbD j =
        (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits + j) := by
      by_cases hjm : j < f.mBits
      · rw [manWithOne_getLsbD_low f hf _ j hjm,
          v6_step3_resMan_getLsbD f a b j hjm]
        simp only [hcf, Bool.false_eq_true, ite_false]
      · have hjmeq : j = f.mBits := by omega
        subst hjmeq
        rw [manWithOne_getLsbD_top f hf]
        have hidx : f.mBits + f.mBits = 2 * f.mBits := by omega
        rw [hidx, hlead]
    rw [hbit]
    have hidx2 : f.mBits + (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
        (2 * f.mBits + 1) = true then 1 else 0) + j = f.mBits + j := by
      simp [hcfe]
    rw [hidx2]

private theorem toInt_ofInt_eMin_w_v9 (f : Format) (hf : f.Valid) :
    (BitVec.ofInt (f.eBits + 2) f.eMin).toInt = f.eMin := by
  have hpow1 := pow_eBits_add_one_eq_v9 f hf
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpow1
  have hb1 := bias_ge_one_v9 f hf
  have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  apply toInt_ofInt_of_range_v9 (w := f.eBits + 2) (by have := hf.1; omega) f.eMin
  · rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1I, eMin_eq_v9]; omega
  · rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1I, eMin_eq_v9]; omega

private theorem v6_expMulAdj_toInt_bounds (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    2 - 2 * (f.bias : Int) - (f.mBits : Int) ≤
        (FMulV6.step3Of f a b).expMulAdj.toInt ∧
      (FMulV6.step3Of f a b).expMulAdj.toInt ≤ 2 * (f.bias : Int) + 1 := by
  have hAdj := v6_step3_expMulAdj_toInt f hf hm a b ha hb
  have hEafter := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hEb := expMulAfterShiftOf_toInt_bounds f hf hm a b ha hb
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true <;>
    simp [hc] at hAdj <;> omega

private theorem v6_rightShift_toNat (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (h : FMulV6.outputSubnormalOf f a b = true) :
    (FMulV3.rightShiftOf f (FMulV6.step3Of f a b).expMulAdj).toNat =
      (f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt).toNat := by
  have hw : 1 ≤ f.eBits + 2 := by have := hf.1; omega
  have hpow1 := pow_eBits_add_one_eq_v9 f hf
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpow1
  have hb1 := bias_ge_one_v9 f hf
  have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  have hK := v6_expMulAdj_toInt_bounds f hf hm a b ha hb
  have hlt : (FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin := by
    have hd : decide ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin) = true := h
    simpa using hd
  have hdpos : 0 < f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt := by omega
  have hdlo : -((2 ^ (f.eBits + 1) : Nat) : Int) ≤
      f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt := by
    rw [hpow1I, eMin_eq_v9]; omega
  have hdhi : f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt <
      ((2 ^ (f.eBits + 1) : Nat) : Int) := by
    rw [hpow1I, eMin_eq_v9]; omega
  have hKto := (toInt_ofInt_eMin_w_v9 f hf)
  have hsub : (BitVec.ofInt (f.eBits + 2) f.eMin -
      (FMulV6.step3Of f a b).expMulAdj).toInt =
      f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt := by
    rw [toInt_sub_of_range_v9 hw (BitVec.ofInt (f.eBits + 2) f.eMin)
      (FMulV6.step3Of f a b).expMulAdj]
    · rw [hKto]
    · rw [hKto]; exact hdlo
    · rw [hKto]; exact hdhi
  unfold FMulV3.rightShiftOf
  let d := (f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt).toNat
  have hdNat : ((d : Int) = f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt) :=
    Int.toNat_of_nonneg (by omega)
  have hdlt : d < 2 ^ (f.eBits + 2) := by
    dsimp [d]
    have h1 : ((f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt).toNat : Int) <
        ((2 ^ (f.eBits + 2) : Nat) : Int) := by
      have hhalf : ((2 ^ (f.eBits + 1) : Nat) : Int) ≤
          ((2 ^ (f.eBits + 2) : Nat) : Int) := by
        apply Int.ofNat_le.mpr
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    exact_mod_cast h1
  have htoInt : (BitVec.ofInt (f.eBits + 2) f.eMin -
      (FMulV6.step3Of f a b).expMulAdj).toInt = (d : Int) := by
    rw [hsub, hdNat]
  exact toNat_eq_of_toInt_nonneg_v9 htoInt hdlt

private theorem v6_mulAdjusted_lt_two_pow (f : Format) (a b : BitVec f.width) :
    (FMulV6.mulLeftShiftedOf f a b).toNat <
      2 ^ (2 * f.mBits +
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
          then 1 else 0) + 1) := by
  have hlt := (FMulV6.mulLeftShiftedOf f a b).isLt
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp [hc]; exact hlt
  · have hcf := Bool.eq_false_iff.mpr hc
    have hcfe : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
      rw [← BitVec.getLsbD_eq_getElem (x := FMulV6.mulLeftShiftedOf f a b)
        (i := 2 * f.mBits + 1) (by omega)]
      exact hcf
    have hbit := (getLsbD_eq_true_iff_two_pow_le
      (FMulV6.mulLeftShiftedOf f a b) (2 * f.mBits + 1) hlt)
    have hnot : ¬ (2 ^ (2 * f.mBits + 1) ≤
        (FMulV6.mulLeftShiftedOf f a b).toNat) := by
      intro hle
      have ht := hbit.mpr hle
      rw [hcf] at ht
      exact Bool.noConfusion ht
    simp [hcfe]
    omega

private theorem v6_resManAfterShift_getLsbD (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (i : Nat) (hi : i < f.mBits) :
    (FMulV6.resManAfterShiftOf f a b).getLsbD i =
      if FMulV6.outputSubnormalOf f a b = true then
        (FMulV6.mulLeftShiftedOf f a b).getLsbD
          ((((i + f.mBits + 1 : Nat) : Int) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat)
      else
        (FMulV6.mulLeftShiftedOf f a b).getLsbD
          (f.mBits +
            (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
              (2 * f.mBits + 1) = true then 1 else 0) + i) := by
  unfold FMulV6.resManAfterShiftOf
  dsimp only
  by_cases hsub : FMulV6.outputSubnormalOf f a b = true
  · simp only [hsub, ite_true]
    unfold FMulV3.resManAfterShiftOf
    rw [BitVec.getLsbD_setWidth]
    have him : decide (i < f.mBits) = true := by simp [hi]
    rw [him, Bool.true_and]
    rw [BitVec.ushiftRight_eq', v6_rightShift_toNat f hf hm a b ha hb hsub]
    rw [BitVec.getLsbD_ushiftRight]
    rw [v6_manWithLeadingOne_eq f hf hm a b ha hb hnotboth]
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    let c0 : Nat := (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
      (2 * f.mBits + 1) = true then 1 else 0)
    let d : Nat := (f.eMin -
      (FMulV6.step3Of f a b).expMulAdj.toInt).toNat
    change (decide (d + i < f.mBits + 1) &&
      (FMulV6.mulLeftShiftedOf f a b).getLsbD ((f.mBits + c0) + (d + i))) =
      (FMulV6.mulLeftShiftedOf f a b).getLsbD
        ((((i + f.mBits + 1 : Nat) : Int) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat)
    have hc0eq : c0 = (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
        (2 * f.mBits + 1) = true then 1 else 0) := rfl
    have hdeq : d = (f.eMin -
        (FMulV6.step3Of f a b).expMulAdj.toInt).toNat := rfl
    have hAdj := v6_step3_expMulAdj_toInt f hf hm a b ha hb
    have hc0Int : (c0 : Int) =
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
          then (1 : Int) else 0) := by
      rw [hc0eq]
      split <;> simp_all
    have hAdj' : (FMulV6.step3Of f a b).expMulAdj.toInt =
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt + (c0 : Int) := by
      rw [hAdj, ← hc0Int]
    have hdNonneg : 0 ≤ f.eMin -
        (FMulV6.step3Of f a b).expMulAdj.toInt := by
      have hlt : (FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin := by
        have hd : decide ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin) = true := hsub
        simpa using hd
      omega
    have hdInt : (d : Int) = f.eMin -
        (FMulV6.step3Of f a b).expMulAdj.toInt := by
      rw [hdeq]
      exact Int.toNat_of_nonneg hdNonneg
    have hdInt' : (d : Int) = 1 - (f.bias : Int) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (c0 : Int) := by
      rw [hdInt, hAdj', eMin_eq_v9]
      omega
    have hJeq : ((((i + f.mBits + 1 : Nat) : Int) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)) :
          Int) = ((i + f.mBits + c0 + d : Nat) : Int) := by
      simp only [Int.natCast_add]
      omega
    have hJnat : ((((i + f.mBits + 1 : Nat) : Int) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat) =
        i + f.mBits + c0 + d := by
      rw [hJeq]
      exact Int.toNat_natCast _
    by_cases hle : d + i < f.mBits + 1
    · have hdec : decide (d + i < f.mBits + 1) = true := by simp [hle]
      rw [hdec, Bool.true_and, hJnat]
      have hidx : f.mBits + c0 + (d + i) = i + f.mBits + c0 + d := by omega
      rw [hidx]
    · have hdec : decide (d + i < f.mBits + 1) = false := by
        have : ¬ (d + i < f.mBits + 1) := hle
        simp [this]
      rw [hdec]
      simp only [Bool.false_and]
      rw [hJnat]
      symm
      apply getLsbD_false_of_lt_pow_v9
      have hbound := v6_mulAdjusted_lt_two_pow f a b
      have hbound' : (FMulV6.mulLeftShiftedOf f a b).toNat <
          2 ^ (2 * f.mBits + c0 + 1) := by
        have hb := hbound
        rw [← hc0eq] at hb
        exact hb
      have hgt : 2 * f.mBits + c0 + 1 ≤ i + f.mBits + c0 + d := by omega
      exact Nat.lt_of_lt_of_le hbound'
        (Nat.pow_le_pow_right (by decide) hgt)
  · have hsubf := Bool.eq_false_iff.mpr hsub
    simp only [hsubf, Bool.false_eq_true, ite_false]
    rw [v6_step3_resMan_getLsbD f a b i hi]
    by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
    · have hct : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = true := by
        rw [← BitVec.getLsbD_eq_getElem (x := FMulV6.mulLeftShiftedOf f a b)
          (i := 2 * f.mBits + 1) (by omega)]
        exact hc
      simp [hct]
    · have hcf := Bool.eq_false_iff.mpr hc
      have hcfe : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
        rw [← BitVec.getLsbD_eq_getElem (x := FMulV6.mulLeftShiftedOf f a b)
          (i := 2 * f.mBits + 1) (by omega)]
        exact hcf
      simp [hcfe]

private theorem v9_resManAfterShift_getLsbD (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (i : Nat) (hi : i < f.mBits) :
    (FMulV9.resManAfterShiftOf f a b).getLsbD i =
      if FMulV9.outputSubnormalOf f a b = false then
        (FMulV6.mulLeftShiftedOf f a b).getLsbD
          (f.mBits +
            (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
              (2 * f.mBits + 1) = true then 1 else 0) + i)
      else
        (FMulV6.mulLeftShiftedOf f a b).getLsbD
          ((((i + f.mBits + 1 : Nat) : Int) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat) := by
  have hcarry := stepCarry_eq_v6_mulAdjusted f hf hm a b ha hb
  have hml : BitVec.shiftLeft (FMulV9.mulOf f a b)
      (FMulV9.manLeftShiftOf f a b) = FMulV6.mulLeftShiftedOf f a b := by
    rw [mulAdjusted_eq_shift f a b ha hb, mul_eq_v6 f a b ha hb]
  unfold FMulV9.resManAfterShiftOf
  by_cases hstep : FMulV9.outputSubnormalOf f a b = false
  · rw [ite_eq_left hstep]
    have hshiftOne : FMulV9.shiftOneOf f a b =
        (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) := by
      unfold FMulV9.shiftOneOf
      simp [hstep, hcarry]
    rw [hshiftOne]
    by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
    · rw [ite_eq_left hc]
      simp only [hc, ite_true]
      rw [BitVec.getLsbD_extractLsb']
      simp only [hi, decide_true, Bool.true_and]
      have hk1 : 1 ≤ i + 3 := by omega
      have hk2 : i + 3 ≤ f.mBits + 2 := by omega
      rw [show 3 + i = i + 3 by omega]
      rw [shifted_getLsbD_normal f hf hm a b hstep (i + 3) hk1 hk2, hml]
      have hidx : i + 3 + f.mBits - 2 = f.mBits + 1 + i := by omega
      rw [hidx]
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [ite_eq_right hc]
      simp only [hcf, Bool.false_eq_true, ite_false]
      rw [BitVec.getLsbD_extractLsb']
      simp only [hi, decide_true, Bool.true_and]
      have hk1 : 1 ≤ i + 2 := by omega
      have hk2 : i + 2 ≤ f.mBits + 2 := by omega
      rw [show 2 + i = i + 2 by omega]
      rw [shifted_getLsbD_normal f hf hm a b hstep (i + 2) hk1 hk2, hml]
      have hidx : i + 2 + f.mBits - 2 = f.mBits + i := by omega
      rw [hidx]
      simp
  · have hstepTrue : FMulV9.outputSubnormalOf f a b = true := by
      cases h : FMulV9.outputSubnormalOf f a b <;> simp_all
    rw [ite_eq_right hstep]
    have hshiftOne : FMulV9.shiftOneOf f a b = false := by
      unfold FMulV9.shiftOneOf
      simp [hstepTrue]
    rw [hshiftOne]
    rw [ite_eq_right (by simp)]
    rw [BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and]
    have hk1 : 1 ≤ i + 2 := by omega
    have hk2 : i + 2 ≤ f.mBits + 2 := by omega
    rw [show 2 + i = i + 2 by omega]
    rw [shifted_getLsbD_subnormal f hf hm a b ha hb hstepTrue (i + 2) hk1 hk2, hml]
    have hq : i + 2 + f.mBits - 1 = i + f.mBits + 1 := by omega
    rw [hq]

private theorem tinyAfterShift_true_of_neg (f : Format) (a b : BitVec f.width)
    (h : (FMulV9.expMulAfterShiftOf f a b).toInt < 0) :
    FMulV9.tinyAfterShiftOf f a b = true := by
  unfold FMulV9.tinyAfterShiftOf
  simp [h]

private theorem tinyAfterShift_false_of_pos (f : Format) (a b : BitVec f.width)
    (h : 0 < (FMulV9.expMulAfterShiftOf f a b).toInt) :
    FMulV9.tinyAfterShiftOf f a b = false := by
  unfold FMulV9.tinyAfterShiftOf
  have hn : ¬ ((FMulV9.expMulAfterShiftOf f a b).toInt < 0) := by omega
  have hne : ¬ ((FMulV9.expMulAfterShiftOf f a b).toInt = 0) := by omega
  simp [hn, hne]

private theorem resManAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true)) :
    FMulV9.resManAfterShiftOf f a b = FMulV6.resManAfterShiftOf f a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [v9_resManAfterShift_getLsbD f hf hm a b ha hb i hi,
    v6_resManAfterShift_getLsbD f hf hm a b ha hb hnotboth i hi]
  have htiny := tinyAfterShift_eq_v6_outputSubnormal f hf hm a b ha hb
  have hcarry := stepCarry_eq_v6_mulAdjusted f hf hm a b ha hb
  by_cases hstep : FMulV9.outputSubnormalOf f a b = false
  · have hgt : 0 < (FMulV9.expMulAfterShiftOf f a b).toInt := by
      have hdec : decide ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0) = false := by
        simpa [FMulV9.outputSubnormalOf] using hstep
      have hnot : ¬ ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0) := by
        simpa using hdec
      omega
    have htiny_false := tinyAfterShift_false_of_pos f a b hgt
    have hv6out : FMulV6.outputSubnormalOf f a b = false := by
      rw [← htiny]; exact htiny_false
    rw [ite_eq_left hstep]
    simp only [hv6out, Bool.false_eq_true, ite_false]
  · have hstepTrue : FMulV9.outputSubnormalOf f a b = true := by
      cases h : FMulV9.outputSubnormalOf f a b <;> simp_all
    rw [ite_eq_right hstep]
    by_cases hv6out : FMulV6.outputSubnormalOf f a b = true
    · rw [ite_eq_left hv6out]
    · have hv6outf : FMulV6.outputSubnormalOf f a b = false :=
        Bool.eq_false_iff.mpr hv6out
      rw [ite_eq_right (by simp [hv6outf])]
      have htiny_false : FMulV9.tinyAfterShiftOf f a b = false := by
        rw [htiny]; exact hv6outf
      have hE9le : (FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0 := by
        have hdec : decide ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0) = true := by
          simpa [FMulV9.outputSubnormalOf] using hstepTrue
        simpa using hdec
      have hcarry_true : FMulV9.stepCarryOf f a b = true := by
        by_cases hct : FMulV9.stepCarryOf f a b = true
        · exact hct
        · have hcf : FMulV9.stepCarryOf f a b = false :=
            Bool.eq_false_iff.mpr hct
          exfalso
          by_cases hlt : (FMulV9.expMulAfterShiftOf f a b).toInt < 0
          · have ht := tinyAfterShift_true_of_neg f a b hlt
            rw [ht] at htiny_false
            exact Bool.noConfusion htiny_false
          · have he0 : (FMulV9.expMulAfterShiftOf f a b).toInt = 0 := by omega
            have ht : FMulV9.tinyAfterShiftOf f a b = true := by
              unfold FMulV9.tinyAfterShiftOf
              simp [he0, hcf]
            rw [ht] at htiny_false
            exact Bool.noConfusion htiny_false
      have hE9eq : (FMulV9.expMulAfterShiftOf f a b).toInt = 0 := by
        by_cases hlt : (FMulV9.expMulAfterShiftOf f a b).toInt < 0
        · have ht := tinyAfterShift_true_of_neg f a b hlt
          rw [ht] at htiny_false
          exact Bool.noConfusion htiny_false
        · omega
      have hE6eq : (FMulV6.expMulAfterLeftShiftOf f a b).toInt = -(f.bias : Int) := by
        have hE := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
        omega
      have hc6 : (FMulV6.mulLeftShiftedOf f a b).getLsbD
          (2 * f.mBits + 1) = true := by
        rw [← hcarry]; exact hcarry_true
      have hc6one : (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
          (2 * f.mBits + 1) = true then 1 else 0) = 1 := by
        simp [hc6]
      have hJ : ((((i + f.mBits + 1 : Nat) : Int) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat) =
          i + f.mBits + 1 := by
        have hcast : ((((i + f.mBits + 1 : Nat) : Int) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)) =
            ((i + f.mBits + 1 : Nat) : Int)) := by omega
        rw [hcast]
        exact Int.toNat_natCast _
      rw [hJ, hc6one]
      have hidx : i + f.mBits + 1 = f.mBits + 1 + i := by omega
      rw [hidx]

private theorem v6_roundAfterShift_get (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true)) :
    FMulV6.roundBitAfterShiftOf f a b =
      if FMulV6.outputSubnormalOf f a b = true then
        (FMulV6.mulLeftShiftedOf f a b).getLsbD
          ((((f.mBits : Int) - (f.bias : Int)) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat)
      else
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
          then (FMulV6.mulLeftShiftedOf f a b).getLsbD f.mBits
          else (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits - 1)) := by
  unfold FMulV6.roundBitAfterShiftOf
  by_cases hsub : FMulV6.outputSubnormalOf f a b = true
  · simp only [hsub, ite_true]
    unfold FMulV3.roundBitAfterShiftOf
    dsimp only
    have hd := v6_rightShift_toNat f hf hm a b ha hb hsub
    rw [hd]
    let c0 : Nat := (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
      (2 * f.mBits + 1) = true then 1 else 0)
    let d : Nat := (f.eMin -
      (FMulV6.step3Of f a b).expMulAdj.toInt).toNat
    let Ridx : Nat := ((((f.mBits : Int) - (f.bias : Int)) -
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat)
    change (if d = 0 then false
      else if d ≤ f.mBits + 1 then
        (FMulV3.manWithLeadingOneOf f (FMulV6.step3Of f a b).resMan).getLsbD (d - 1)
      else false) = (FMulV6.mulLeftShiftedOf f a b).getLsbD Ridx
    have hc0eq : c0 = (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
        (2 * f.mBits + 1) = true then 1 else 0) := rfl
    have hdc0eq : d = (f.eMin -
        (FMulV6.step3Of f a b).expMulAdj.toInt).toNat := rfl
    have hRidxe : Ridx = ((((f.mBits : Int) - (f.bias : Int)) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) := rfl
    have hAdj := v6_step3_expMulAdj_toInt f hf hm a b ha hb
    have hc0Int : (c0 : Int) =
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
          then (1 : Int) else 0) := by
      rw [hc0eq]
      split <;> simp_all
    have hAdj' : (FMulV6.step3Of f a b).expMulAdj.toInt =
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt + (c0 : Int) := by
      rw [hAdj, ← hc0Int]
    have hltExp : (FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin := by
      have hd' : decide ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin) = true := hsub
      simpa using hd'
    have hdNonneg : 0 ≤ f.eMin -
        (FMulV6.step3Of f a b).expMulAdj.toInt := by omega
    have hdInt : (d : Int) = f.eMin -
        (FMulV6.step3Of f a b).expMulAdj.toInt := by
      rw [hdc0eq]
      exact Int.toNat_of_nonneg hdNonneg
    have hdInt' : (d : Int) = 1 - (f.bias : Int) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (c0 : Int) := by
      rw [hdInt, hAdj', eMin_eq_v9]; omega
    have hdPosInt : (0 : Int) < (d : Int) := by
      rw [hdInt]; omega
    have hdpos : d ≠ 0 := by
      have hpos : 0 < d := by exact_mod_cast hdPosInt
      exact Nat.ne_of_gt hpos
    have hmPosI : (1 : Int) ≤ (f.mBits : Int) := by exact_mod_cast hf.2
    have hRnonneg : 0 ≤ ((((f.mBits : Int) - (f.bias : Int)) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt)) := by omega
    have hRe : ((Ridx : Int)) = ((((f.mBits : Int) - (f.bias : Int)) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt)) := by
      rw [hRidxe]; exact Int.toNat_of_nonneg hRnonneg
    have hRvalue : Ridx = f.mBits + c0 + d - 1 := by
      have hcastR : ((f.mBits + c0 + d - 1 : Nat) : Int) =
          (f.mBits : Int) + (c0 : Int) + (d : Int) - 1 := by
        omega
      have hInt : (Ridx : Int) = ((f.mBits + c0 + d - 1 : Nat) : Int) := by
        rw [hRe, hcastR]
        omega
      exact Int.ofNat.inj hInt
    by_cases hdle : d ≤ f.mBits + 1
    · rw [ite_eq_right hdpos, ite_eq_left hdle]
      rw [v6_manWithLeadingOne_eq f hf hm a b ha hb hnotboth]
      rw [BitVec.getLsbD_setWidth]
      have hlt : d - 1 < f.mBits + 1 := by omega
      have hdec : decide (d - 1 < f.mBits + 1) = true := by simp [hlt]
      rw [hdec, Bool.true_and, BitVec.getLsbD_ushiftRight]
      have hidx : f.mBits + c0 + (d - 1) = Ridx := by
        rw [hRvalue]; omega
      rw [hidx]
    · have hgt : f.mBits + 1 < d := by omega
      rw [ite_eq_right hdpos, ite_eq_right hdle]
      have hidx : 2 * f.mBits + c0 + 1 ≤ Ridx := by
        rw [hRvalue]; omega
      have hbound := v6_mulAdjusted_lt_two_pow f a b
      have hbound' : (FMulV6.mulLeftShiftedOf f a b).toNat <
          2 ^ (2 * f.mBits + c0 + 1) := by
        have hb := hbound
        rw [← hc0eq] at hb
        exact hb
      have hfalse := getLsbD_false_of_lt_pow_v9
        (FMulV6.mulLeftShiftedOf f a b) Ridx
        (Nat.lt_of_lt_of_le hbound' (Nat.pow_le_pow_right (by decide) hidx))
      rw [hfalse]
  · have hsubf := Bool.eq_false_iff.mpr hsub
    simp only [hsubf, Bool.false_eq_true, ite_false]
    rw [v6_step3_roundBit_eq]

private theorem tiny_false_of_step3_false (f : Format) (a b : BitVec f.width)
    (hstep : FMulV9.outputSubnormalOf f a b = false) :
    FMulV9.tinyAfterShiftOf f a b = false := by
  have hdec : decide ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0) = false := by
    simpa [FMulV9.outputSubnormalOf] using hstep
  have hnot : ¬ ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0) := by
    simpa using hdec
  have hgt : 0 < (FMulV9.expMulAfterShiftOf f a b).toInt := by omega
  exact tinyAfterShift_false_of_pos f a b hgt

private theorem boundary_of_step3_true_tiny_false (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hstep : FMulV9.outputSubnormalOf f a b = true)
    (htiny : FMulV9.tinyAfterShiftOf f a b = false) :
    (FMulV6.expMulAfterLeftShiftOf f a b).toInt = -(f.bias : Int) ∧
      (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true := by
  have hE9le : (FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0 := by
    have hdec : decide ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0) = true := by
      simpa [FMulV9.outputSubnormalOf] using hstep
    simpa using hdec
  have hcarry_true : FMulV9.stepCarryOf f a b = true := by
    by_cases hct : FMulV9.stepCarryOf f a b = true
    · exact hct
    · have hcf : FMulV9.stepCarryOf f a b = false := Bool.eq_false_iff.mpr hct
      exfalso
      by_cases hlt : (FMulV9.expMulAfterShiftOf f a b).toInt < 0
      · rw [tinyAfterShift_true_of_neg f a b hlt] at htiny
        exact Bool.noConfusion htiny
      · have he0 : (FMulV9.expMulAfterShiftOf f a b).toInt = 0 := by omega
        have ht : FMulV9.tinyAfterShiftOf f a b = true := by
          unfold FMulV9.tinyAfterShiftOf
          simp [he0, hcf]
        rw [ht] at htiny
        exact Bool.noConfusion htiny
  have hE9eq : (FMulV9.expMulAfterShiftOf f a b).toInt = 0 := by
    by_cases hlt : (FMulV9.expMulAfterShiftOf f a b).toInt < 0
    · rw [tinyAfterShift_true_of_neg f a b hlt] at htiny
      exact Bool.noConfusion htiny
    · omega
  have hE6eq : (FMulV6.expMulAfterLeftShiftOf f a b).toInt = -(f.bias : Int) := by
    have hE := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
    omega
  have hc6 : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true := by
    have hc := stepCarry_eq_v6_mulAdjusted f hf hm a b ha hb
    rw [← hc]; exact hcarry_true
  exact ⟨hE6eq, hc6⟩

private theorem v9_roundAfterShift_get (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV9.roundBitAfterShiftOf f a b =
      if FMulV9.outputSubnormalOf f a b = false then
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
          then (FMulV6.mulLeftShiftedOf f a b).getLsbD f.mBits
          else (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits - 1))
      else
        (FMulV6.mulLeftShiftedOf f a b).getLsbD
          ((((f.mBits : Int) - (f.bias : Int)) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) := by
  have hcarry := stepCarry_eq_v6_mulAdjusted f hf hm a b ha hb
  have hml : BitVec.shiftLeft (FMulV9.mulOf f a b)
      (FMulV9.manLeftShiftOf f a b) = FMulV6.mulLeftShiftedOf f a b := by
    rw [mulAdjusted_eq_shift f a b ha hb, mul_eq_v6 f a b ha hb]
  unfold FMulV9.roundBitAfterShiftOf
  by_cases hstep : FMulV9.outputSubnormalOf f a b = false
  · rw [ite_eq_left hstep]
    have hshiftOne : FMulV9.shiftOneOf f a b =
        (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) := by
      unfold FMulV9.shiftOneOf
      simp [hstep, hcarry]
    rw [hshiftOne]
    by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
    · rw [ite_eq_left hc]
      simp only [hc, ite_true]
      have hk1 : 1 ≤ 2 := by omega
      have hk2 : 2 ≤ f.mBits + 2 := by omega
      rw [shifted_getLsbD_normal f hf hm a b hstep 2 hk1 hk2, hml]
      have hidx : 2 + f.mBits - 2 = f.mBits := by omega
      rw [hidx]
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [ite_eq_right hc]
      simp only [hcf, Bool.false_eq_true, ite_false]
      have hk1 : 1 ≤ 1 := by omega
      have hk2 : 1 ≤ f.mBits + 2 := by omega
      rw [shifted_getLsbD_normal f hf hm a b hstep 1 hk1 hk2, hml]
      have hidx : 1 + f.mBits - 2 = f.mBits - 1 := by omega
      rw [hidx]
  · have hstepTrue : FMulV9.outputSubnormalOf f a b = true := by
      cases h : FMulV9.outputSubnormalOf f a b <;> simp_all
    rw [ite_eq_right hstep]
    have hshiftOne : FMulV9.shiftOneOf f a b = false := by
      unfold FMulV9.shiftOneOf
      simp [hstepTrue]
    rw [hshiftOne]
    rw [ite_eq_right (by simp)]
    have hk1 : 1 ≤ 1 := by omega
    have hk2 : 1 ≤ f.mBits + 2 := by omega
    rw [shifted_getLsbD_subnormal f hf hm a b ha hb hstepTrue 1 hk1 hk2, hml]
    have hq : 1 + f.mBits - 1 = f.mBits := by omega
    rw [hq]
    have hadd : (f.mBits : Int) - (FMulV6.expMulAfterLeftShiftOf f a b).toInt -
        (f.bias : Int) =
        (f.mBits : Int) - (f.bias : Int) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt := by omega
    rw [hadd]

private theorem roundBitAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true)) :
    FMulV9.roundBitAfterShiftOf f a b = FMulV6.roundBitAfterShiftOf f a b := by
  rw [v9_roundAfterShift_get f hf hm a b ha hb,
    v6_roundAfterShift_get f hf hm a b ha hb hnotboth]
  have htiny := tinyAfterShift_eq_v6_outputSubnormal f hf hm a b ha hb
  by_cases hstep : FMulV9.outputSubnormalOf f a b = false
  · have htiny_false := tiny_false_of_step3_false f a b hstep
    have hv6out : FMulV6.outputSubnormalOf f a b = false := by
      rw [← htiny]; exact htiny_false
    rw [ite_eq_left hstep]
    simp only [hv6out, Bool.false_eq_true, ite_false]
  · have hstepTrue : FMulV9.outputSubnormalOf f a b = true := by
      cases h : FMulV9.outputSubnormalOf f a b <;> simp_all
    rw [ite_eq_right hstep]
    by_cases hv6out : FMulV6.outputSubnormalOf f a b = true
    · rw [ite_eq_left hv6out]
    · have hv6outf : FMulV6.outputSubnormalOf f a b = false :=
        Bool.eq_false_iff.mpr hv6out
      rw [ite_eq_right (by simp [hv6outf])]
      have htiny_false : FMulV9.tinyAfterShiftOf f a b = false := by
        rw [htiny]; exact hv6outf
      obtain ⟨hE6, hc6⟩ :=
        boundary_of_step3_true_tiny_false f hf hm a b ha hb hstepTrue htiny_false
      rw [hc6]
      have hJ : ((((f.mBits : Int) - (f.bias : Int)) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) = f.mBits := by
        rw [hE6]
        have hcast : ((((f.mBits : Int) - (f.bias : Int)) -
            -(f.bias : Int)) = (f.mBits : Int)) := by omega
        rw [hcast]
        exact Int.toNat_natCast _
      rw [hJ]
      simp

private theorem mod_pow_decomp_v9 (M u d : Nat) :
    M % 2 ^ (u + d) =
      (M / 2 ^ u % 2 ^ d) * 2 ^ u + M % 2 ^ u := by
  let A := M / 2 ^ u
  let R := M % 2 ^ u
  let q := A % 2 ^ d
  let k := A / 2 ^ d
  have hAdiv : k * 2 ^ d + q = A := by
    have h := Nat.div_add_mod A (2 ^ d)
    rw [Nat.mul_comm] at h
    exact h
  have hMdiv : A * 2 ^ u + R = M := by
    have h := Nat.div_add_mod M (2 ^ u)
    rw [Nat.mul_comm] at h
    exact h
  have hM' : q * 2 ^ u + R + k * 2 ^ (u + d) = M := by
    calc
      q * 2 ^ u + R + k * 2 ^ (u + d)
          = (q + k * 2 ^ d) * 2 ^ u + R := by
            rw [Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
            ac_rfl
      _ = A * 2 ^ u + R := by
        rw [Nat.add_comm q (k * 2 ^ d), hAdiv]
      _ = M := hMdiv
  have hqlt : q < 2 ^ d := Nat.mod_lt A (Nat.two_pow_pos d)
  have hRlt : R < 2 ^ u := Nat.mod_lt M (Nat.two_pow_pos u)
  have hlt : q * 2 ^ u + R < 2 ^ (u + d) := by
    have h1 : q * 2 ^ u + R < (q + 1) * 2 ^ u := by
      have h2 : (q + 1) * 2 ^ u = q * 2 ^ u + 2 ^ u := by
        rw [Nat.add_mul]; simp
      omega
    have h2 : (q + 1) * 2 ^ u ≤ 2 ^ d * 2 ^ u :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hqlt)
    have hpow : 2 ^ d * 2 ^ u = 2 ^ (u + d) := by
      rw [Nat.pow_add, Nat.mul_comm]
    omega
  calc
    M % 2 ^ (u + d) = (q * 2 ^ u + R + k * 2 ^ (u + d)) % 2 ^ (u + d) := by
      rw [hM']
    _ = (q * 2 ^ u + R) % 2 ^ (u + d) :=
      Nat.add_mul_mod_self_right (q * 2 ^ u + R) k (2 ^ (u + d))
    _ = q * 2 ^ u + R := Nat.mod_eq_of_lt hlt

private theorem mod_pow_ne_zero_iff_v9 (M u d : Nat) :
    M % 2 ^ (u + d) ≠ 0 ↔
      (M / 2 ^ u % 2 ^ d ≠ 0 ∨ M % 2 ^ u ≠ 0) := by
  rw [mod_pow_decomp_v9]
  constructor
  · intro h
    by_cases hq : M / 2 ^ u % 2 ^ d = 0
    · right
      intro hr
      apply h
      rw [hq, hr]
      simp
    · exact Or.inl hq
  · intro h hz
    have hz' : (M / 2 ^ u % 2 ^ d) * 2 ^ u + M % 2 ^ u = 0 := by
      simpa [mod_pow_decomp_v9] using hz
    have hboth := Nat.add_eq_zero_iff.mp hz'
    rcases h with hq | hr
    · have hq' : M / 2 ^ u % 2 ^ d = 0 := by
        rcases Nat.mul_eq_zero.mp hboth.1 with h0 | h0
        · exact h0
        · exact absurd h0 (Nat.ne_of_gt (Nat.two_pow_pos u))
      exact hq hq'
    · exact hr hboth.2

private theorem mul_pow_mod_ne_zero_iff_v9 (x s B : Nat) (hs : s ≤ B) :
    ((x * 2 ^ s) % 2 ^ B ≠ 0) ↔ x % 2 ^ (B - s) ≠ 0 := by
  let k := B - s
  have hB : B = s + k := by dsimp [k]; omega
  have hpow : 2 ^ B = 2 ^ k * 2 ^ s := by
    rw [hB, Nat.pow_add, Nat.mul_comm]
  have hdecomp : (x * 2 ^ s) % 2 ^ B = (x % 2 ^ k) * 2 ^ s := by
    have hx := Nat.div_add_mod x (2 ^ k)
    have hmul : x * 2 ^ s =
        (x / 2 ^ k) * 2 ^ B + (x % 2 ^ k) * 2 ^ s := by
      calc
        x * 2 ^ s = (x / 2 ^ k * 2 ^ k + x % 2 ^ k) * 2 ^ s := by
          have hx' : x / 2 ^ k * 2 ^ k + x % 2 ^ k = x := by
            rw [Nat.mul_comm]; exact hx
          rw [hx']
        _ = (x / 2 ^ k) * (2 ^ k * 2 ^ s) + (x % 2 ^ k) * 2 ^ s := by
          rw [Nat.add_mul, Nat.mul_assoc]
        _ = (x / 2 ^ k) * 2 ^ B + (x % 2 ^ k) * 2 ^ s := by rw [hpow]
    rw [hmul, Nat.mul_add_mod_self_right (x / 2 ^ k) (2 ^ B)
      ((x % 2 ^ k) * 2 ^ s)]
    apply Nat.mod_eq_of_lt
    have hlt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
    have hmul := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos s)
    rw [hpow]
    exact hmul
  rw [hdecomp]
  constructor
  · intro h h0
    apply h
    rw [h0, Nat.zero_mul]
  · intro h h0
    apply h
    rcases Nat.mul_eq_zero.mp h0 with h1 | h1
    · exact h1
    · exact absurd h1 (Nat.ne_of_gt (Nat.two_pow_pos s))

private theorem sticky_or_bit_mod (x k : Nat) (hk : 1 ≤ k) (bit : Bool)
    (hbit : bit = decide (2 ^ (k - 1) ≤ x % 2 ^ k)) :
    (decide (x % 2 ^ (k - 1) ≠ 0) || bit) =
      decide (x % 2 ^ k ≠ 0) := by
  have hdec := mod_pow_decomp_v9 x (k - 1) 1
  have hkpow : k - 1 + 1 = k := by omega
  rw [hkpow, Nat.pow_one] at hdec
  let q := x / 2 ^ (k - 1) % 2
  let r := x % 2 ^ (k - 1)
  have hqlt : q < 2 := Nat.mod_lt _ (by decide)
  have hrlt : r < 2 ^ (k - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsum : x % 2 ^ k = q * 2 ^ (k - 1) + r := hdec
  by_cases hq : q = 0
  · have hb : bit = false := by
      rw [hbit, hsum, hq, Nat.zero_mul, Nat.zero_add]
      simp [Nat.not_le.mpr hrlt]
    rw [hb, hsum, hq, Nat.zero_mul, Nat.zero_add]
    simp [r]
  · have hq1 : q = 1 := by omega
    have hb : bit = true := by
      rw [hbit, hsum, hq1, Nat.one_mul]
      have hle : 2 ^ (k - 1) ≤ 2 ^ (k - 1) + r := Nat.le_add_right _ _
      simp [hle]
    have hne : x % 2 ^ k ≠ 0 := by
      rw [hsum, hq1, Nat.one_mul]
      omega
    rw [hb]
    simp [hne]

private theorem v6_sticky_round_or_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    ((FMulV6.step3Of f a b).stickyBit ||
        (FMulV6.step3Of f a b).roundBit) =
      decide ((FMulV6.mulLeftShiftedOf f a b).toNat %
        2 ^ (f.mBits +
          (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
            (2 * f.mBits + 1) = true then 1 else 0)) ≠ 0) := by
  rw [v6_step3_stickyBit_eq, v6_step3_roundBit_eq]
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    have hbit : (FMulV6.mulLeftShiftedOf f a b).getLsbD f.mBits =
        decide (2 ^ (f.mBits + 1 - 1) ≤
          (FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ (f.mBits + 1)) := by
      rw [getLsbD_eq_decide_mod]
      have := hf.2
      congr 1
    have hk : 1 ≤ f.mBits + 1 := by have := hf.2; omega
    have := sticky_or_bit_mod (FMulV6.mulLeftShiftedOf f a b).toNat
      (f.mBits + 1) hk _ hbit
    simpa using this
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    have hbit : (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits - 1) =
        decide (2 ^ (f.mBits - 1) ≤
          (FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ f.mBits) := by
      rw [getLsbD_eq_decide_mod]
      have hm1 : 1 ≤ f.mBits := hf.2
      have hpow : f.mBits - 1 + 1 = f.mBits := by omega
      rw [hpow]
    have hk : 1 ≤ f.mBits := hf.2
    have := sticky_or_bit_mod (FMulV6.mulLeftShiftedOf f a b).toNat
      f.mBits hk _ hbit
    simpa using this

private theorem v6_stickyAfterShift_get (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true)) :
    FMulV6.stickyBitAfterShiftOf f a b =
      if FMulV6.outputSubnormalOf f a b = true then
        decide ((FMulV6.mulLeftShiftedOf f a b).toNat %
          2 ^ ((((f.mBits : Int) - (f.bias : Int)) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) ≠ 0)
      else
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
          then decide ((FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ f.mBits ≠ 0)
          else decide ((FMulV6.mulLeftShiftedOf f a b).toNat %
            2 ^ (f.mBits - 1) ≠ 0)) := by
  unfold FMulV6.stickyBitAfterShiftOf
  by_cases hsub : FMulV6.outputSubnormalOf f a b = true
  · simp only [hsub, ite_true]
    unfold FMulV3.stickyBitAfterShiftOf
    dsimp only
    have hd := v6_rightShift_toNat f hf hm a b ha hb hsub
    rw [hd]
    rw [v6_sticky_round_or_eq f hf a b]
    let c0 : Nat := (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
      (2 * f.mBits + 1) = true then 1 else 0)
    let d : Nat := (f.eMin -
      (FMulV6.step3Of f a b).expMulAdj.toInt).toNat
    let Ridx : Nat := ((((f.mBits : Int) - (f.bias : Int)) -
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat)
    have hdc0eq : d = (f.eMin -
        (FMulV6.step3Of f a b).expMulAdj.toInt).toNat := rfl
    have hRidxe : Ridx = ((((f.mBits : Int) - (f.bias : Int)) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) := rfl
    have hc0eq : c0 = (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
        (2 * f.mBits + 1) = true then 1 else 0) := rfl
    have hAdj := v6_step3_expMulAdj_toInt f hf hm a b ha hb
    have hc0Int : (c0 : Int) =
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
          then (1 : Int) else 0) := by
      rw [hc0eq]; split <;> simp_all
    have hAdj' : (FMulV6.step3Of f a b).expMulAdj.toInt =
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt + (c0 : Int) := by
      rw [hAdj, ← hc0Int]
    have hltExp : (FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin := by
      have hd' : decide ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin) = true := hsub
      simpa using hd'
    have hdNonneg : 0 ≤ f.eMin -
        (FMulV6.step3Of f a b).expMulAdj.toInt := by omega
    have hdInt : (d : Int) = f.eMin -
        (FMulV6.step3Of f a b).expMulAdj.toInt := by
      rw [hdc0eq]; exact Int.toNat_of_nonneg hdNonneg
    have hdInt' : (d : Int) = 1 - (f.bias : Int) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (c0 : Int) := by
      rw [hdInt, hAdj', eMin_eq_v9]; omega
    have hdPosInt : (0 : Int) < (d : Int) := by
      rw [hdInt]; omega
    have hmPosI : (1 : Int) ≤ (f.mBits : Int) := by exact_mod_cast hf.2
    have hRnonneg : 0 ≤ ((((f.mBits : Int) - (f.bias : Int)) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt)) := by omega
    have hRe : ((Ridx : Int)) = ((((f.mBits : Int) - (f.bias : Int)) -
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt)) := by
      rw [hRidxe]; exact Int.toNat_of_nonneg hRnonneg
    have hRvalue : Ridx = f.mBits + c0 + d - 1 := by
      have hcastR : ((f.mBits + c0 + d - 1 : Nat) : Int) =
          (f.mBits : Int) + (c0 : Int) + (d : Int) - 1 := by omega
      have hInt : (Ridx : Int) = ((f.mBits + c0 + d - 1 : Nat) : Int) := by
        rw [hRe, hcastR]; omega
      exact Int.ofNat.inj hInt
    have hwto : (FMulV3.manWithLeadingOneOf f (FMulV6.step3Of f a b).resMan).toNat =
        ((FMulV6.mulLeftShiftedOf f a b).toNat / 2 ^ (f.mBits + c0)) %
          2 ^ (f.mBits + 1) := by
      rw [v6_manWithLeadingOne_eq f hf hm a b ha hb hnotboth]
      have harg : f.mBits + (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
          (2 * f.mBits + 1) = true then 1 else 0) = f.mBits + c0 := by
        rw [hc0eq]
      rw [harg, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
    have hKle : Nat.min (f.mBits + 1) (d - 1) ≤ f.mBits + 1 :=
      Nat.min_le_left _ _
    have hwK : (FMulV3.manWithLeadingOneOf f (FMulV6.step3Of f a b).resMan).toNat %
        2 ^ Nat.min (f.mBits + 1) (d - 1) =
        ((FMulV6.mulLeftShiftedOf f a b).toNat / 2 ^ (f.mBits + c0)) %
          2 ^ Nat.min (f.mBits + 1) (d - 1) := by
      rw [hwto]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hKle)
    have hxbound : (FMulV6.mulLeftShiftedOf f a b).toNat <
        2 ^ (2 * f.mBits + c0 + 1) := by
      have hb' := v6_mulAdjusted_lt_two_pow f a b
      rw [← hc0eq] at hb'
      exact hb'
    have hmodiff : ((FMulV6.mulLeftShiftedOf f a b).toNat %
          2 ^ ((f.mBits + c0) + Nat.min (f.mBits + 1) (d - 1)) ≠ 0) ↔
        ((FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ Ridx ≠ 0) := by
      by_cases hdm : d - 1 ≤ f.mBits + 1
      · have hmin : Nat.min (f.mBits + 1) (d - 1) = d - 1 :=
          Nat.min_eq_right hdm
        rw [hmin]
        have hsum : f.mBits + c0 + (d - 1) = Ridx := by
          rw [hRvalue]; omega
        rw [hsum]
      · have hmin : Nat.min (f.mBits + 1) (d - 1) = f.mBits + 1 :=
          Nat.min_eq_left (by omega)
        rw [hmin]
        have hsum : f.mBits + c0 + (f.mBits + 1) =
            2 * f.mBits + c0 + 1 := by omega
        have hRgt : 2 * f.mBits + c0 + 1 ≤ Ridx := by
          rw [hRvalue]; omega
        rw [hsum]
        have hxlt1 : (FMulV6.mulLeftShiftedOf f a b).toNat < 2 ^ Ridx :=
          Nat.lt_of_lt_of_le hxbound (Nat.pow_le_pow_right (by decide) hRgt)
        rw [Nat.mod_eq_of_lt hxlt1, Nat.mod_eq_of_lt hxbound]
    have hiffAB : ((FMulV6.mulLeftShiftedOf f a b).toNat %
          2 ^ (f.mBits + c0) ≠ 0 ∨
        (FMulV6.mulLeftShiftedOf f a b).toNat / 2 ^ (f.mBits + c0) %
          2 ^ Nat.min (f.mBits + 1) (d - 1) ≠ 0) ↔
        (FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ Ridx ≠ 0 := by
      have h := mod_pow_ne_zero_iff_v9 (FMulV6.mulLeftShiftedOf f a b).toNat
        (f.mBits + c0) (Nat.min (f.mBits + 1) (d - 1))
      have hBC : ((FMulV6.mulLeftShiftedOf f a b).toNat / 2 ^ (f.mBits + c0) %
            2 ^ Nat.min (f.mBits + 1) (d - 1) ≠ 0 ∨
          (FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ (f.mBits + c0) ≠ 0) ↔
          (FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ Ridx ≠ 0 :=
        h.symm.trans hmodiff
      constructor
      · intro hA
        rcases hA with hA | hB
        · exact hBC.mp (Or.inr hA)
        · exact hBC.mp (Or.inl hB)
      · intro hC
        rcases hBC.mpr hC with hB | hA
        · exact Or.inr hB
        · exact Or.inl hA
    rw [hwK]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact hiffAB
  · have hsubf := Bool.eq_false_iff.mpr hsub
    simp only [hsubf, Bool.false_eq_true, ite_false]
    rw [v6_step3_stickyBit_eq]

private theorem v6_mulAdjusted_pos (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true)) :
    0 < (FMulV6.mulLeftShiftedOf f a b).toNat := by
  rw [mulAdjusted_eq_v3_v9 f hf hm a b ha hb hnotboth]
  rw [FMulV3.mulOf_toNat,
    FMulV3.manActualOf_toNat f hf (f.expField a) (f.manField a),
    FMulV3.manActualOf_toNat f hf (f.expField b) (f.manField b)]
  have hA := (FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)).1
  have hB := (FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)).1
  have hpos : 0 < 2 ^ f.mBits * 2 ^ f.mBits :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hle := Nat.mul_le_mul hA hB
  omega

private theorem pow_dvd_trans_v9 {k K x : Nat} (hk : k ≤ K) (h : 2 ^ K ∣ x) :
    2 ^ k ∣ x := by
  obtain ⟨c, hc⟩ := h
  refine ⟨2 ^ (K - k) * c, ?_⟩
  have hpow : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hc, hpow, Nat.mul_assoc]

private theorem mod_pow_ne_zero_of_le_v9 {x k K : Nat} (hk : k ≤ K)
    (h : x % 2 ^ k ≠ 0) : x % 2 ^ K ≠ 0 := by
  intro hK
  apply h
  have hdvd : 2 ^ K ∣ x := Nat.dvd_of_mod_eq_zero hK
  have hdvd2 : 2 ^ k ∣ x := pow_dvd_trans_v9 hk hdvd
  exact Nat.mod_eq_zero_of_dvd hdvd2

private theorem v9_mulLeftShifted_normal_ne (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hstep : FMulV9.outputSubnormalOf f a b = false) :
    decide ((FMulV9.mulLeftShiftedOf f a b).toNat ≠ 0) =
      decide ((FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ (f.mBits - 1) ≠ 0) := by
  have hml : BitVec.shiftLeft (FMulV9.mulOf f a b)
      (FMulV9.manLeftShiftOf f a b) = FMulV6.mulLeftShiftedOf f a b := by
    rw [mulAdjusted_eq_shift f a b ha hb, mul_eq_v6 f a b ha hb]
  have hR := rightShiftOf_normal_toNat f hf hm a b hstep
  have hsle := manLeftShiftOf_le_v9' f a b
  let s := FMulV9.manLeftShiftOf f a b
  have hsticky : FMulV9.stickyShiftOf f a b = f.mBits + 3 + s := by
    unfold FMulV9.stickyShiftOf
    dsimp only
    rw [hR]
    have hnot : ¬ (f.mBits - s > 2 * f.mBits + 3) := by omega
    rw [ite_eq_right hnot]
    omega
  have hleft : (FMulV9.mulLeftShiftedOf f a b).toNat =
      ((FMulV9.mulOf f a b).toNat * 2 ^ (f.mBits + 3 + s)) %
        2 ^ (2 * f.mBits + 2) := by
    unfold FMulV9.mulLeftShiftedOf
    rw [hsticky, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmlto : (FMulV6.mulLeftShiftedOf f a b).toNat =
      ((FMulV9.mulOf f a b).toNat * 2 ^ s) % 2 ^ (2 * f.mBits + 2) := by
    rw [← hml, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmodlow : (FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ (f.mBits - 1) =
      ((FMulV9.mulOf f a b).toNat * 2 ^ s) % 2 ^ (f.mBits - 1) := by
    rw [hmlto]
    have hB : f.mBits - 1 ≤ 2 * f.mBits + 2 := by omega
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hB)
  rw [hleft, hmodlow]
  by_cases hsm : s ≤ f.mBits - 1
  · have ht : 0 < f.mBits := hf.2
    have h1 := mul_pow_mod_ne_zero_iff_v9 (FMulV9.mulOf f a b).toNat
      (f.mBits + 3 + s) (2 * f.mBits + 2) (by omega)
    have h2 := mul_pow_mod_ne_zero_iff_v9 (FMulV9.mulOf f a b).toNat
      s (f.mBits - 1) hsm
    have hpow1 : 2 * f.mBits + 2 - (f.mBits + 3 + s) =
        f.mBits - 1 - s := by omega
    rw [hpow1] at h1
    -- convert equal decisions
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [h1, h2]
  · have hsm' : s = f.mBits := by omega
    have hleftzero : ((FMulV9.mulOf f a b).toNat * 2 ^ (f.mBits + 3 + s)) %
        2 ^ (2 * f.mBits + 2) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      have ht : 2 * f.mBits + 2 ≤ f.mBits + 3 + s := by omega
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 ht
      refine ⟨(FMulV9.mulOf f a b).toNat * c, ?_⟩
      rw [hc]; ac_rfl
    have hmodzero : ((FMulV9.mulOf f a b).toNat * 2 ^ s) % 2 ^ (f.mBits - 1) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      have ht : f.mBits - 1 ≤ s := by omega
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 ht
      refine ⟨(FMulV9.mulOf f a b).toNat * c, ?_⟩
      rw [hc]; ac_rfl
    rw [hleftzero, hmodzero]

private theorem v9_mulLeftShifted_subnormal_ne (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (hstep : FMulV9.outputSubnormalOf f a b = true) :
    decide ((FMulV9.mulLeftShiftedOf f a b).toNat ≠ 0) =
      decide ((FMulV6.mulLeftShiftedOf f a b).toNat %
        2 ^ ((((f.mBits : Int) - (f.bias : Int)) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) ≠ 0) := by
  have hml : BitVec.shiftLeft (FMulV9.mulOf f a b)
      (FMulV9.manLeftShiftOf f a b) = FMulV6.mulLeftShiftedOf f a b := by
    rw [mulAdjusted_eq_shift f a b ha hb, mul_eq_v6 f a b ha hb]
  let s := FMulV9.manLeftShiftOf f a b
  let x := (FMulV9.mulOf f a b).toNat
  let W := 2 * f.mBits + 2
  let E6 := (FMulV6.expMulAfterLeftShiftOf f a b).toInt
  let R := (FMulV9.rightShiftOf f a b).toNat
  let Ridx := ((((f.mBits : Int) - (f.bias : Int)) - E6).toNat)
  let t := FMulV9.stickyShiftOf f a b
  have hsleNat : s ≤ f.mBits := manLeftShiftOf_le_v9' f a b
  have hsle : (s : Int) ≤ (f.mBits : Int) := by exact_mod_cast hsleNat
  have hR := rightShiftOf_subnormal_toNat f hf hm a b ha hb hstep
  have hAfterForm := expMulAfterShiftOf_toInt_formula f hf hm a b ha hb
  have hEafter := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hAfterLe : (FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0 := by
    have hd : decide ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0) = true := hstep
    simpa using hd
  have hRval : R = (f.mBits + 1 -
      (FMulV9.expMulOf f a b).toInt).toNat := by
    dsimp [R]; exact hR
  have hEMeq : (FMulV9.expMulOf f a b).toInt =
      E6 + (f.bias : Int) + (s : Int) := by omega
  have hRvalInt : (R : Int) = (f.mBits : Int) + 1 -
      (FMulV9.expMulOf f a b).toInt := by
    rw [hRval]
    apply Int.toNat_of_nonneg
    have hle : (FMulV9.expMulOf f a b).toInt ≤ (s : Int) := by omega
    omega
  have hRpos : 1 ≤ R := by
    have h1 : (1 : Int) ≤ (R : Int) := by omega
    exact_mod_cast h1
  have hRidxNonneg : 0 ≤ ((f.mBits : Int) - (f.bias : Int)) - E6 := by omega
  have hRidxE : (Ridx : Int) = ((f.mBits : Int) - (f.bias : Int)) - E6 := by
    dsimp [Ridx]; exact Int.toNat_of_nonneg hRidxNonneg
  have hRidxRel : (Ridx : Int) = (R : Int) + (s : Int) - 1 := by omega
  have hW : W = 2 * f.mBits + 2 := rfl
  have htval : t = if R > 2 * f.mBits + 3 then 0 else 2 * f.mBits + 3 - R := by
    dsimp [t, FMulV9.stickyShiftOf, R]
  have hleft : (FMulV9.mulLeftShiftedOf f a b).toNat =
      (x * 2 ^ t) % 2 ^ W := by
    unfold FMulV9.mulLeftShiftedOf
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmlto : (FMulV6.mulLeftShiftedOf f a b).toNat =
      (x * 2 ^ s) % 2 ^ W := by
    rw [← hml, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hWpos : 0 < W := by dsimp [W]; omega
  have hmlpos : 0 < (FMulV6.mulLeftShiftedOf f a b).toNat :=
    v6_mulAdjusted_pos f hf hm a b ha hb hnotboth
  by_cases hle : Ridx ≤ W
  · have hRle : R ≤ 2 * f.mBits + 3 := by
      have hRidxW : (Ridx : Int) ≤ (W : Int) := by exact_mod_cast hle
      -- from Ridx = R + s -1
      have : (R : Int) ≤ 2 * (f.mBits : Int) + 3 := by omega
      exact_mod_cast this
    have htle : t = 2 * f.mBits + 3 - R := by
      rw [htval, ite_eq_right (by omega)]
    have htW : t ≤ W := by rw [htle]; omega
    have hleftiff := mul_pow_mod_ne_zero_iff_v9 x t W htW
    have hWt : W - t = R - 1 := by rw [htle]; dsimp [W]; omega
    rw [hWt] at hleftiff
    have hmodle : (FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ Ridx =
        (x * 2 ^ s) % 2 ^ Ridx := by
      rw [hmlto]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by
        have : (Ridx : Int) ≤ (W : Int) := by exact_mod_cast hle
        exact_mod_cast this))
    have hsRidx : s ≤ Ridx := by
      have h1 : (s : Int) ≤ (Ridx : Int) := by omega
      exact_mod_cast h1
    have hrightiff := mul_pow_mod_ne_zero_iff_v9 x s Ridx hsRidx
    have hRidxMinus : Ridx - s = R - 1 := by
      have h1 : ((Ridx - s : Nat) : Int) = (R : Int) - 1 := by omega
      exact_mod_cast h1
    rw [hRidxMinus] at hrightiff
    rw [hleft, hmodle]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [hleftiff, hrightiff]
  · have hRidxGt : W < Ridx := by omega
    have hright_true : decide ((FMulV6.mulLeftShiftedOf f a b).toNat %
        2 ^ Ridx ≠ 0) = true := by
      have hmlLt : (FMulV6.mulLeftShiftedOf f a b).toNat < 2 ^ Ridx := by
        have hlt := (FMulV6.mulLeftShiftedOf f a b).isLt
        have hlePow : 2 ^ W ≤ 2 ^ Ridx := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.lt_of_lt_of_le hlt hlePow
      rw [Nat.mod_eq_of_lt hmlLt]
      simp [Nat.ne_of_gt hmlpos]
    have hleft_true : decide ((FMulV9.mulLeftShiftedOf f a b).toNat ≠ 0) = true := by
      rw [hleft]
      have hdec : (x * 2 ^ t) % 2 ^ W ≠ 0 := by
        by_cases hRgt : R > 2 * f.mBits + 3
        · have ht0 : t = 0 := by rw [htval, ite_eq_left hRgt]
          have hxpos : x ≠ 0 := by
            intro hx0
            have := hmlpos
            rw [hmlto, hx0, Nat.zero_mul, Nat.zero_mod] at this
            exact Nat.lt_irrefl 0 this
          have hxlt : x < 2 ^ W := (FMulV9.mulOf f a b).isLt
          rw [ht0, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hxlt]
          exact hxpos
        · have htle : t = 2 * f.mBits + 3 - R := by
            rw [htval, ite_eq_right hRgt]
          have hRle : R ≤ 2 * f.mBits + 3 := by omega
          have htW : t ≤ W := by rw [htle]; omega
          have hiff := mul_pow_mod_ne_zero_iff_v9 x t W htW
          have hWt : W - t = R - 1 := by rw [htle]; dsimp [W]; omega
          rw [hWt] at hiff
          apply hiff.mpr
          have hsW : s ≤ W := by dsimp [W]; omega
          have hmliff := mul_pow_mod_ne_zero_iff_v9 x s W hsW
          have hmlne : (x * 2 ^ s) % 2 ^ W ≠ 0 := by
            rw [← hmlto]; exact Nat.ne_of_gt hmlpos
          have hxmod := hmliff.mp hmlne
          have hleidx : W - s ≤ R - 1 := by
            have h1 : (W : Int) - s ≤ (R : Int) - 1 := by omega
            exact_mod_cast h1
          exact mod_pow_ne_zero_of_le_v9 hleidx hxmod
      simp [hdec]
    rw [hleft_true, hright_true]

private theorem v9_stickyAfterShift_get (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true)) :
    FMulV9.stickyBitAfterShiftOf f a b =
      if FMulV9.outputSubnormalOf f a b = false then
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
          then decide ((FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ f.mBits ≠ 0)
          else decide ((FMulV6.mulLeftShiftedOf f a b).toNat %
            2 ^ (f.mBits - 1) ≠ 0))
      else
        decide ((FMulV6.mulLeftShiftedOf f a b).toNat %
          2 ^ ((((f.mBits : Int) - (f.bias : Int)) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) ≠ 0) := by
  have hml : BitVec.shiftLeft (FMulV9.mulOf f a b)
      (FMulV9.manLeftShiftOf f a b) = FMulV6.mulLeftShiftedOf f a b := by
    rw [mulAdjusted_eq_shift f a b ha hb, mul_eq_v6 f a b ha hb]
  have hcarry := stepCarry_eq_v6_mulAdjusted f hf hm a b ha hb
  unfold FMulV9.stickyBitAfterShiftOf
  by_cases hstep : FMulV9.outputSubnormalOf f a b = false
  · rw [ite_eq_left hstep]
    have hshiftOne : FMulV9.shiftOneOf f a b =
        (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) := by
      unfold FMulV9.shiftOneOf
      simp [hstep, hcarry]
    rw [hshiftOne]
    have hstickyNo : decide ((FMulV9.mulLeftShiftedOf f a b).toNat ≠ 0) =
        decide ((FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ (f.mBits - 1) ≠ 0) :=
      v9_mulLeftShifted_normal_ne f hf hm a b ha hb hstep
    have hroundNo : (FMulV9.shiftedOf f a b).getLsbD 1 =
        (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits - 1) := by
      have h1 := shifted_getLsbD_normal f hf hm a b hstep 1 (by omega) (by omega)
      rw [h1, hml]
      have hidx : 1 + f.mBits - 2 = f.mBits - 1 := by omega
      rw [hidx]
    by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
    · rw [ite_eq_left hc]
      simp only [hc, ite_true]
      rw [hstickyNo, hroundNo]
      have hbit : (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits - 1) =
          decide (2 ^ (f.mBits - 1) ≤
            (FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ f.mBits) := by
        rw [getLsbD_eq_decide_mod]
        have hm1 : 1 ≤ f.mBits := hf.2
        have hpow : f.mBits - 1 + 1 = f.mBits := by omega
        rw [hpow]
      have := sticky_or_bit_mod (FMulV6.mulLeftShiftedOf f a b).toNat
        f.mBits hf.2 _ hbit
      simpa using this
    · have hcf := Bool.eq_false_iff.mpr hc
      rw [ite_eq_right hc]
      simp only [hcf, Bool.false_eq_true, ite_false]
      rw [hstickyNo]
  · have hstepTrue : FMulV9.outputSubnormalOf f a b = true := by
      cases h : FMulV9.outputSubnormalOf f a b <;> simp_all
    rw [ite_eq_right hstep]
    have hshiftOne : FMulV9.shiftOneOf f a b = false := by
      unfold FMulV9.shiftOneOf
      simp [hstepTrue]
    rw [hshiftOne]
    rw [ite_eq_right (by simp)]
    exact v9_mulLeftShifted_subnormal_ne f hf hm a b ha hb hnotboth hstepTrue

private theorem stickyBitAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true)) :
    FMulV9.stickyBitAfterShiftOf f a b = FMulV6.stickyBitAfterShiftOf f a b := by
  rw [v9_stickyAfterShift_get f hf hm a b ha hb hnotboth,
    v6_stickyAfterShift_get f hf hm a b ha hb hnotboth]
  have htiny := tinyAfterShift_eq_v6_outputSubnormal f hf hm a b ha hb
  by_cases hstep : FMulV9.outputSubnormalOf f a b = false
  · have htiny_false := tiny_false_of_step3_false f a b hstep
    have hv6out : FMulV6.outputSubnormalOf f a b = false := by
      rw [← htiny]; exact htiny_false
    rw [ite_eq_left hstep]
    simp only [hv6out, Bool.false_eq_true, ite_false]
  · have hstepTrue : FMulV9.outputSubnormalOf f a b = true := by
      cases h : FMulV9.outputSubnormalOf f a b <;> simp_all
    rw [ite_eq_right hstep]
    by_cases hv6out : FMulV6.outputSubnormalOf f a b = true
    · rw [ite_eq_left hv6out]
    · have hv6outf : FMulV6.outputSubnormalOf f a b = false :=
        Bool.eq_false_iff.mpr hv6out
      rw [ite_eq_right (by simp [hv6outf])]
      have htiny_false : FMulV9.tinyAfterShiftOf f a b = false := by
        rw [htiny]; exact hv6outf
      obtain ⟨hE6, hc6⟩ :=
        boundary_of_step3_true_tiny_false f hf hm a b ha hb hstepTrue htiny_false
      rw [hc6]
      have hJ : ((((f.mBits : Int) - (f.bias : Int)) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) = f.mBits := by
        rw [hE6]
        have hcast : ((((f.mBits : Int) - (f.bias : Int)) -
            -(f.bias : Int)) = (f.mBits : Int)) := by omega
        rw [hcast]
        exact Int.toNat_natCast _
      rw [hJ]
      simp

private theorem v9_expMulAdj_toInt (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV9.expMulAdjOf f a b).toInt =
      (FMulV9.expMulAfterShiftOf f a b).toInt +
        (if FMulV9.stepCarryOf f a b = true then (1 : Int) else 0) := by
  have hw : 1 ≤ f.eBits + 2 := by have := hf.1; omega
  have hpow1 := pow_eBits_add_one_eq_v9 f hf
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpow1
  have hb1 := bias_ge_one_v9 f hf
  have hb1I : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  have hEb := expMulAfterShiftOf_toInt_bounds f hf hm a b ha hb
  have h1 : (BitVec.ofNat (f.eBits + 2) 1).toInt = 1 := by
    apply toInt_ofNat_small_v9 (w := f.eBits + 2) (by omega)
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1]
    omega
  unfold FMulV9.expMulAdjOf
  by_cases hc : FMulV9.stepCarryOf f a b = true
  · simp only [hc, ite_true]
    have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
        (FMulV9.expMulAfterShiftOf f a b).toInt +
          (BitVec.ofNat (f.eBits + 2) 1).toInt := by
      rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1I]
      have := hEb.1; omega
    have hhi : (FMulV9.expMulAfterShiftOf f a b).toInt +
          (BitVec.ofNat (f.eBits + 2) 1).toInt <
        ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
      rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1I]
      have := hEb.2; omega
    rw [toInt_add_of_range_v9 hw _ _ hlo hhi, h1]
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    simp

private theorem toInt_ofInt_neg_bias_w (f : Format) (hf : f.Valid) :
    (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt = -(f.bias : Int) := by
  have hw : 1 ≤ f.eBits + 1 := by have := hf.1; omega
  have hpow := pow_eBits_eq_two_bias_add_two_v9 f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpow
  have hb1 := bias_ge_one_v9 f hf
  have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  apply toInt_ofInt_of_range_v9 (w := f.eBits + 1) hw
  · rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]; omega
  · rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]; omega

private theorem expMulAdjAfterShift_toInt_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV9.expMulAdjAfterShiftOf f a b).toInt =
      (FMulV6.expMulAdjAfterShiftOf f a b).toInt + (f.bias : Int) := by
  have htiny := tinyAfterShift_eq_v6_outputSubnormal f hf hm a b ha hb
  have hcarry := stepCarry_eq_v6_mulAdjusted f hf hm a b ha hb
  have hExpRel := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hV6Adj := v6_step3_expMulAdj_toInt f hf hm a b ha hb
  have hV9Adj := v9_expMulAdj_toInt f hf hm a b ha hb
  have hpow := pow_eBits_eq_two_bias_add_two_v9 f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpow
  unfold FMulV9.expMulAdjAfterShiftOf FMulV6.expMulAdjAfterShiftOf FMulV3.expMulAdjAfterShiftOf
  dsimp only
  by_cases htinyT : FMulV9.tinyAfterShiftOf f a b = true
  · have hv6 : FMulV6.outputSubnormalOf f a b = true := by
      rw [← htiny]; exact htinyT
    simp only [htinyT, hv6, ite_true]
    rw [toInt_ofInt_neg_bias_w f hf]
    have hz : (0 : BitVec (f.eBits + 2)).toInt = 0 := by simp
    rw [hz]
    omega
  · have htinyF : FMulV9.tinyAfterShiftOf f a b = false :=
      Bool.eq_false_iff.mpr htinyT
    have hv6 : FMulV6.outputSubnormalOf f a b = false := by
      rw [← htiny]; exact htinyF
    simp only [htinyF, hv6, Bool.false_eq_true, ite_false]
    have hset : (BitVec.setWidth (f.eBits + 1)
        (FMulV6.step3Of f a b).expMulAdj).toInt =
        (FMulV6.step3Of f a b).expMulAdj.toInt := by
      apply toInt_setWidth_eq (w := f.eBits + 2) (v := f.eBits + 1)
      · omega
      · omega
      · rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
        have houtnot : ¬ ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin) := by
          have h := hv6
          unfold FMulV6.outputSubnormalOf at h
          simpa using h
        rw [eMin_eq_v9] at houtnot
        omega
      · rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
        have hEb := expMulAfterShiftOf_toInt_bounds f hf hm a b ha hb
        have hcb : (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
            (2 * f.mBits + 1) = true then (1 : Int) else 0) ≤ 1 := by
          by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD
              (2 * f.mBits + 1) = true
          · have hct : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = true := by
              rw [← BitVec.getLsbD_eq_getElem (x := FMulV6.mulLeftShiftedOf f a b)
                (i := 2 * f.mBits + 1) (by omega)]
              exact hc
            simp [hct]
          · have hcf := Bool.eq_false_iff.mpr hc
            have hcfe : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
              rw [← BitVec.getLsbD_eq_getElem (x := FMulV6.mulLeftShiftedOf f a b)
                (i := 2 * f.mBits + 1) (by omega)]
              exact hcf
            simp [hcfe]
        have hcb0 : 0 ≤ (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
            (2 * f.mBits + 1) = true then (1 : Int) else 0) := by
          by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD
              (2 * f.mBits + 1) = true
          · have hct : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = true := by
              rw [← BitVec.getLsbD_eq_getElem (x := FMulV6.mulLeftShiftedOf f a b)
                (i := 2 * f.mBits + 1) (by omega)]
              exact hc
            simp [hct]
          · have hcf := Bool.eq_false_iff.mpr hc
            have hcfe : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
              rw [← BitVec.getLsbD_eq_getElem (x := FMulV6.mulLeftShiftedOf f a b)
                (i := 2 * f.mBits + 1) (by omega)]
              exact hcf
            simp [hcfe]
        omega
    rw [hset]
    have hc9 : (if FMulV9.stepCarryOf f a b = true then (1 : Int) else 0) =
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD
          (2 * f.mBits + 1) = true then (1 : Int) else 0) := by
      rw [hcarry]
    have hrel : (FMulV9.expMulAdjOf f a b).toInt =
        (FMulV6.step3Of f a b).expMulAdj.toInt + (f.bias : Int) := by
      rw [hV9Adj, hV6Adj, hExpRel, hc9]
      omega
    rw [hrel]

private theorem extractLsb'_nested_v9 {w : Nat} (x : BitVec w) (a b L m : Nat)
    (hb : b + m ≤ L) :
    (x.extractLsb' a L).extractLsb' b m = x.extractLsb' (a + b) m := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_extractLsb']
  have hbk : b + k < L := by omega
  simp [hk, hbk, Nat.add_assoc]

private theorem v6_step3_resMan_toNat (f : Format) (a b : BitVec f.width) :
    (FMulV6.step3Of f a b).resMan.toNat =
      if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
      then ((FMulV6.mulLeftShiftedOf f a b).toNat / 2 ^ (f.mBits + 1)) % 2 ^ f.mBits
      else ((FMulV6.mulLeftShiftedOf f a b).toNat / 2 ^ f.mBits) % 2 ^ f.mBits := by
  have hw1 : f.mBits + 1 ≤ 2 * f.mBits + 1 := by omega
  have hw0 : f.mBits ≤ 2 * f.mBits + 1 := by omega
  unfold FMulV6.step3Of FMulV2.resManOf FMulV1.resMan FMulV1.mulAdj
  dsimp only
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    rw [extractLsb'_nested_v9 (FMulV6.mulLeftShiftedOf f a b) 1 f.mBits
      (2 * f.mBits + 1) f.mBits (by omega)]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rw [show 1 + f.mBits = f.mBits + 1 by omega]
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    rw [extractLsb'_nested_v9 (FMulV6.mulLeftShiftedOf f a b) 0 f.mBits
      (2 * f.mBits + 1) f.mBits (by omega)]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    simp

private theorem v6_carry_true_resMan_ne_allones (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (hcarry : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true) :
    (FMulV6.step3Of f a b).resMan.toNat ≠ 2 ^ f.mBits - 1 := by
  intro hEq
  have hmulv3 := mulAdjusted_eq_v3_v9 f hf hm a b ha hb hnotboth
  let A := FMulV3.manActualOf f (f.expField a) (f.manField a)
  let B := FMulV3.manActualOf f (f.expField b) (f.manField b)
  have hAhi : A.toNat ≤ 2 ^ (f.mBits + 1) - 1 := by
    have h := (FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)).2
    have hAt : A.toNat = FMulV3.normMan f (f.expField a) (f.manField a) :=
      FMulV3.manActualOf_toNat f hf _ _
    rw [hAt]; omega
  have hBhi : B.toNat ≤ 2 ^ (f.mBits + 1) - 1 := by
    have h := (FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)).2
    have hBt : B.toNat = FMulV3.normMan f (f.expField b) (f.manField b) :=
      FMulV3.manActualOf_toNat f hf _ _
    rw [hBt]; omega
  have hMle : (FMulV6.mulLeftShiftedOf f a b).toNat ≤
      (2 ^ (f.mBits + 1) - 1) * (2 ^ (f.mBits + 1) - 1) := by
    rw [hmulv3, FMulV3.mulOf_toNat]
    exact Nat.mul_le_mul hAhi hBhi
  have hmToNat : (FMulV6.step3Of f a b).resMan.toNat =
      ((FMulV6.mulLeftShiftedOf f a b).toNat / 2 ^ (f.mBits + 1)) % 2 ^ f.mBits := by
    rw [v6_step3_resMan_toNat]
    simp [hcarry]
  rw [hmToNat] at hEq
  have hMlo : 2 ^ (2 * f.mBits + 1) ≤ (FMulV6.mulLeftShiftedOf f a b).toNat := by
    have hlt := (FMulV6.mulLeftShiftedOf f a b).isLt
    have hbit := (getLsbD_eq_true_iff_two_pow_le
      (FMulV6.mulLeftShiftedOf f a b) (2 * f.mBits + 1) hlt)
    exact hbit.mp hcarry
  let q := (FMulV6.mulLeftShiftedOf f a b).toNat / 2 ^ (f.mBits + 1)
  have hqlo : 2 ^ f.mBits ≤ q := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos (f.mBits + 1))]
    have hpow : 2 ^ f.mBits * 2 ^ (f.mBits + 1) = 2 ^ (2 * f.mBits + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]; exact hMlo
  have hqhi : q < 2 ^ (f.mBits + 1) - 1 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (f.mBits + 1))]
    have h1 : (2 ^ (f.mBits + 1) - 1) * (2 ^ (f.mBits + 1) - 1) <
        (2 ^ (f.mBits + 1) - 1) * 2 ^ (f.mBits + 1) := by
      apply Nat.mul_lt_mul_of_pos_left
      · rw [Nat.pow_succ]; have := Nat.two_pow_pos f.mBits; omega
      · have := Nat.one_lt_two_pow (n := f.mBits + 1) (by omega)
        omega
    exact Nat.lt_of_le_of_lt hMle h1
  have hqdiv : q / 2 ^ f.mBits = 1 := by
    have hge : 1 ≤ q / 2 ^ f.mBits := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos f.mBits)]
      simpa using hqlo
    have hlt : q / 2 ^ f.mBits < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos f.mBits)]
      have hpow : 2 * 2 ^ f.mBits = 2 ^ (f.mBits + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]; omega
    omega
  have hdiv := Nat.div_add_mod q (2 ^ f.mBits)
  rw [hqdiv] at hdiv
  rw [hEq] at hdiv
  omega

private theorem boundary_carry_false (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hE : (FMulV9.expMulAfterShiftOf f a b).toInt = 0)
    (htiny : FMulV9.tinyAfterShiftOf f a b = true) :
    (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false := by
  have hcarry := stepCarry_eq_v6_mulAdjusted f hf hm a b ha hb
  have hc9 : FMulV9.stepCarryOf f a b = false := by
    by_cases hct : FMulV9.stepCarryOf f a b = true
    · exfalso
      have ht := htiny
      unfold FMulV9.tinyAfterShiftOf at ht
      have hc9t : FMulV9.stepCarryOf f a b = true := hct
      simp [hE, hc9t] at ht
    · exact Bool.eq_false_iff.mpr hct
  rw [← hcarry]; exact hc9

private theorem resManForTiny_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hstep : FMulV9.outputSubnormalOf f a b = true)
    (hE : (FMulV9.expMulAfterShiftOf f a b).toInt = 0)
    (htiny : FMulV9.tinyAfterShiftOf f a b = true) :
    FMulV9.resManForTinyOf f a b = (FMulV6.step3Of f a b).resMan := by
  have hml : BitVec.shiftLeft (FMulV9.mulOf f a b)
      (FMulV9.manLeftShiftOf f a b) = FMulV6.mulLeftShiftedOf f a b := by
    rw [mulAdjusted_eq_shift f a b ha hb, mul_eq_v6 f a b ha hb]
  have hc6 := boundary_carry_false f hf hm a b ha hb hE htiny
  have hEafter := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hE6 : (FMulV6.expMulAfterLeftShiftOf f a b).toInt = -(f.bias : Int) := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold FMulV9.resManForTinyOf
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and]
  have hk1 : 1 ≤ i + 1 := by omega
  have hk2 : i + 1 ≤ f.mBits + 2 := by omega
  rw [show 1 + i = i + 1 by omega]
  rw [shifted_getLsbD_subnormal f hf hm a b ha hb hstep (i + 1) hk1 hk2, hml]
  rw [v6_step3_resMan_getLsbD f a b i hi]
  have hR : FMulV9.manLeftShiftOf f a b ≤ f.mBits := manLeftShiftOf_le_v9' f a b
  have hq : ((((i + 1) + f.mBits - 1 : Nat) : Int) -
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat =
      i + f.mBits := by
    rw [hE6]
    have hcast : ((((i + 1) + f.mBits - 1 : Nat) : Int) -
        -(f.bias : Int) - (f.bias : Int)) = ((i + f.mBits : Nat) : Int) := by
      omega
    rw [hcast]
    exact Int.toNat_natCast _
  rw [hq, hc6]
  simp
  rw [show i + f.mBits = f.mBits + i by omega]

private theorem roundBitForTiny_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hE : (FMulV9.expMulAfterShiftOf f a b).toInt = 0)
    (htiny : FMulV9.tinyAfterShiftOf f a b = true) :
    FMulV9.roundBitForTinyOf f a b = (FMulV6.step3Of f a b).roundBit := by
  have hc6 := boundary_carry_false f hf hm a b ha hb hE htiny
  have hR := rightShiftOf_subnormal_toNat f hf hm a b ha hb
    (by
      have hd : decide ((FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0) = true := by
        simp [hE]
      unfold FMulV9.outputSubnormalOf
      exact hd)
  have hsle := manLeftShiftOf_le_v9' f a b
  have hml : BitVec.shiftLeft (FMulV9.mulOf f a b)
      (FMulV9.manLeftShiftOf f a b) = FMulV6.mulLeftShiftedOf f a b := by
    rw [mulAdjusted_eq_shift f a b ha hb, mul_eq_v6 f a b ha hb]
  have hExp : (FMulV9.expMulOf f a b).toInt = (FMulV9.manLeftShiftOf f a b : Int) := by
    have hform := expMulAfterShiftOf_toInt_formula f hf hm a b ha hb
    omega
  have hRval : (FMulV9.rightShiftOf f a b).toNat =
      f.mBits + 1 - FMulV9.manLeftShiftOf f a b := by
    rw [hR, hExp]
    have hpos : (f.mBits + 1 - (FMulV9.manLeftShiftOf f a b : Int)) =
        ((f.mBits + 1 - FMulV9.manLeftShiftOf f a b : Nat) : Int) := by
      have : FMulV9.manLeftShiftOf f a b ≤ f.mBits := hsle
      rw [Int.ofNat_sub (by omega)]; omega
    rw [hpos]
    exact Int.toNat_natCast _
  unfold FMulV9.roundBitForTinyOf
  rw [getLsbD_shiftedOf, hRval]
  simp only [Nat.add_zero]
  rw [v6_step3_roundBit_eq, hc6]
  simp only [Bool.false_eq_true, ite_false]
  have hR2 : f.mBits + 1 - FMulV9.manLeftShiftOf f a b < 2 * f.mBits + 4 := by omega
  by_cases hge : 2 ≤ f.mBits + 1 - FMulV9.manLeftShiftOf f a b
  · have hnotlt : ¬ (f.mBits + 1 - FMulV9.manLeftShiftOf f a b < 2) := by omega
    have hsub : f.mBits + 1 - FMulV9.manLeftShiftOf f a b - 2 =
        f.mBits - 1 - FMulV9.manLeftShiftOf f a b := by omega
    rw [hsub]
    have hbit : (FMulV9.mulOf f a b).getLsbD (f.mBits - 1 -
        FMulV9.manLeftShiftOf f a b) =
        (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits - 1) := by
      rw [← hml, BitVec.shiftLeft_eq, BitVec.getLsbD_shiftLeft]
      have hmlt : f.mBits - 1 < 2 * f.mBits + 2 := by omega
      have hnots : ¬ (f.mBits - 1 < FMulV9.manLeftShiftOf f a b) := by omega
      simp [hmlt, hnots]
    rw [hbit]
    simp [hR2, hnotlt]
  · have hlt : f.mBits + 1 - FMulV9.manLeftShiftOf f a b < 2 := by omega
    have hRsmall : f.mBits + 1 - FMulV9.manLeftShiftOf f a b < 2 := hlt
    have hmlfalse : (FMulV6.mulLeftShiftedOf f a b).getLsbD (f.mBits - 1) = false := by
      rw [← hml, BitVec.shiftLeft_eq, BitVec.getLsbD_shiftLeft]
      have hmlt : f.mBits - 1 < 2 * f.mBits + 2 := by omega
      have hsEq : FMulV9.manLeftShiftOf f a b = f.mBits := by omega
      have hltS : f.mBits - 1 < FMulV9.manLeftShiftOf f a b := by
        rw [hsEq]; have := hf.2; omega
      simp [hmlt, hltS]
    rw [hmlfalse]
    simp [hRsmall]

private theorem stickyBitForTiny_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hE : (FMulV9.expMulAfterShiftOf f a b).toInt = 0)
    (htiny : FMulV9.tinyAfterShiftOf f a b = true) :
    FMulV9.stickyBitForTinyOf f a b = (FMulV6.step3Of f a b).stickyBit := by
  have hc6 := boundary_carry_false f hf hm a b ha hb hE htiny
  have hml : BitVec.shiftLeft (FMulV9.mulOf f a b)
      (FMulV9.manLeftShiftOf f a b) = FMulV6.mulLeftShiftedOf f a b := by
    rw [mulAdjusted_eq_shift f a b ha hb, mul_eq_v6 f a b ha hb]
  let s := FMulV9.manLeftShiftOf f a b
  let x := (FMulV9.mulOf f a b).toNat
  let W := 2 * f.mBits + 2
  have hsleNat : s ≤ f.mBits := manLeftShiftOf_le_v9' f a b
  have hExp : (FMulV9.expMulOf f a b).toInt = (s : Int) := by
    have hform := expMulAfterShiftOf_toInt_formula f hf hm a b ha hb
    omega
  have hstep : FMulV9.outputSubnormalOf f a b = true := by
    unfold FMulV9.outputSubnormalOf
    simp [hE]
  have hR := rightShiftOf_subnormal_toNat f hf hm a b ha hb hstep
  have hRval : (FMulV9.rightShiftOf f a b).toNat = f.mBits + 1 - s := by
    rw [hR, hExp]
    have hpos : (f.mBits + 1 - (s : Int)) =
        ((f.mBits + 1 - s : Nat) : Int) := by
      have : s ≤ f.mBits := hsleNat
      rw [Int.ofNat_sub (by omega)]; omega
    rw [hpos]
    exact Int.toNat_natCast _
  have htval : FMulV9.stickyShiftOf f a b = f.mBits + 2 + s := by
    unfold FMulV9.stickyShiftOf
    dsimp only
    rw [hRval]
    have hnot : ¬ (f.mBits + 1 - s > 2 * f.mBits + 3) := by omega
    rw [ite_eq_right hnot]
    omega
  have hleft : (FMulV9.mulLeftShiftedOf f a b).toNat =
      (x * 2 ^ (f.mBits + 2 + s)) % 2 ^ W := by
    unfold FMulV9.mulLeftShiftedOf
    rw [htval, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmlto : (FMulV6.mulLeftShiftedOf f a b).toNat = (x * 2 ^ s) % 2 ^ W := by
    rw [← hml, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hW : W = 2 * f.mBits + 2 := rfl
  have hleftMask : (FMulV9.mulLeftShiftedOf f a b).toNat % 2 ^ (2 * f.mBits + 1) =
      (x * 2 ^ (f.mBits + 2 + s)) % 2 ^ (2 * f.mBits + 1) := by
    rw [hleft]
    have hB : 2 * f.mBits + 1 ≤ W := by dsimp [W]; omega
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hB)
  have hmodlow : (FMulV6.mulLeftShiftedOf f a b).toNat % 2 ^ (f.mBits - 1) =
      (x * 2 ^ s) % 2 ^ (f.mBits - 1) := by
    rw [hmlto]
    have hB : f.mBits - 1 ≤ W := by dsimp [W]; omega
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hB)
  rw [v6_step3_stickyBit_eq, hc6]
  simp only [Bool.false_eq_true, ite_false]
  unfold FMulV9.stickyBitForTinyOf
  rw [hleftMask, hmodlow]
  by_cases hsm : s ≤ f.mBits - 1
  · have hts : f.mBits + 2 + s ≤ 2 * f.mBits + 1 := by
      have h1 : f.mBits + 2 + s ≤ f.mBits + 2 + (f.mBits - 1) :=
        Nat.add_le_add_left hsm _
      have h2 : f.mBits + 2 + (f.mBits - 1) = 2 * f.mBits + 1 := by
        have := hf.2; omega
      omega
    have h1 := mul_pow_mod_ne_zero_iff_v9 x (f.mBits + 2 + s) (2 * f.mBits + 1)
      hts
    have h2 := mul_pow_mod_ne_zero_iff_v9 x s (f.mBits - 1) hsm
    have hpow1 : 2 * f.mBits + 1 - (f.mBits + 2 + s) = f.mBits - 1 - s := by omega
    rw [hpow1] at h1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [h1, h2]
  · have hsm' : s = f.mBits := by omega
    have hleftzero : (x * 2 ^ (f.mBits + 2 + s)) % 2 ^ (2 * f.mBits + 1) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      have ht : 2 * f.mBits + 1 ≤ f.mBits + 2 + s := by omega
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 ht
      refine ⟨x * c, ?_⟩
      rw [hc]; ac_rfl
    have hmodzero : (x * 2 ^ s) % 2 ^ (f.mBits - 1) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      have ht : f.mBits - 1 ≤ s := by omega
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 ht
      refine ⟨x * c, ?_⟩
      rw [hc]; ac_rfl
    rw [hleftzero, hmodzero]

private theorem tinyAfterRound_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (rm : RoundingMode) :
    FMulV9.tinyAfterRoundOf f a b rm = FMulV6.tinyAfterRoundOf f a b rm := by
  have htinyEq := tinyAfterShift_eq_v6_outputSubnormal f hf hm a b ha hb
  have hcarry := stepCarry_eq_v6_mulAdjusted f hf hm a b ha hb
  have hExpRel := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hV6Adj := v6_step3_expMulAdj_toInt f hf hm a b ha hb
  let E := (FMulV9.expMulAfterShiftOf f a b).toInt
  let C := (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1)
  have hK : (FMulV6.step3Of f a b).expMulAdj.toInt =
      E - (f.bias : Int) + (if C = true then (1 : Int) else 0) := by
    dsimp [E, C]
    rw [hV6Adj, hExpRel]
    omega
  have hC9 : FMulV9.stepCarryOf f a b = C := by dsimp [C]; rw [hcarry]
  have hC0 : (if C = true then (1 : Int) else 0) = 0 ∨
      (if C = true then (1 : Int) else 0) = 1 := by
    by_cases hc : C = true <;> simp [hc]
  unfold FMulV9.tinyAfterRoundOf FMulV6.tinyAfterRoundOf
  dsimp only
  by_cases hneg : E < 0
  · have hnegR : (FMulV9.expMulAfterShiftOf f a b).toInt < 0 := by
      simpa [E] using hneg
    have htinyT : FMulV9.tinyAfterShiftOf f a b = true :=
      tinyAfterShift_true_of_neg f a b hnegR
    simp only [htinyT, Bool.not_true, Bool.false_eq_true, ite_false,
      hnegR, ite_true]
    have hKlo : (FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin - 1 ∨
        (FMulV6.step3Of f a b).expMulAdj.toInt = f.eMin - 1 := by
      rw [hK, eMin_eq_v9]; rcases hC0 with h0 | h1 <;> omega
    rcases hKlo with hlt | heq
    · have hdec : decide ((FMulV6.step3Of f a b).expMulAdj.toInt <
          f.eMin - 1) = true := by simp [hlt]
      simp [hdec]
    · have hKge : ¬ ((FMulV6.step3Of f a b).expMulAdj.toInt <
          f.eMin - 1) := by omega
      have hKnotgt : ¬ (f.eMin - 1 <
          (FMulV6.step3Of f a b).expMulAdj.toInt) := by omega
      have hdec1 : decide ((FMulV6.step3Of f a b).expMulAdj.toInt <
          f.eMin - 1) = false := by simp [hKge]
      have hdec2 : decide (f.eMin - 1 <
          (FMulV6.step3Of f a b).expMulAdj.toInt) = false := by simp [hKnotgt]
      simp only [hdec1, hdec2, Bool.false_eq_true, ite_false]
      -- K = eMin-1 implies E=-1, C=true
      have hE1 : E = -1 := by
        rw [hK, eMin_eq_v9] at heq
        rcases hC0 with h0 | h1 <;> omega
      have hCt : C = true := by
        rw [hK, eMin_eq_v9] at heq
        rcases hC0 with h0 | h1
        · omega
        · by_cases hc : C = true
          · exact hc
          · simp [hc] at h1
      have hcarryT : (FMulV6.mulLeftShiftedOf f a b).getLsbD
          (2 * f.mBits + 1) = true := hCt
      have hne := v6_carry_true_resMan_ne_allones f hf hm a b ha hb
        hnotboth hcarryT
      have hcond : ¬ ((FMulV6.step3Of f a b).resMan.toNat =
          2 ^ f.mBits - 1) := hne
      simp [hcond]
  · by_cases hpos : 0 < E
    · have hposR : 0 < (FMulV9.expMulAfterShiftOf f a b).toInt := by
        simpa [E] using hpos
      have htinyF : FMulV9.tinyAfterShiftOf f a b = false :=
        tinyAfterShift_false_of_pos f a b hposR
      simp only [htinyF, Bool.not_false, ite_true]
      have hKgt : f.eMin - 1 < (FMulV6.step3Of f a b).expMulAdj.toInt := by
        rw [hK, eMin_eq_v9]
        rcases hC0 with h0 | h1 <;> omega
      have hdec1 : decide ((FMulV6.step3Of f a b).expMulAdj.toInt <
          f.eMin - 1) = false := by
        have : ¬ ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin - 1) := by omega
        simp [this]
      have hdec2 : decide (f.eMin - 1 <
          (FMulV6.step3Of f a b).expMulAdj.toInt) = true := by simp [hKgt]
      simp [hdec1, hdec2]
    · have hE0 : E = 0 := by omega
      have hE0R : (FMulV9.expMulAfterShiftOf f a b).toInt = 0 := by
        simpa [E] using hE0
      by_cases hCt : C = true
      · have htinyF : FMulV9.tinyAfterShiftOf f a b = false := by
          unfold FMulV9.tinyAfterShiftOf
          rw [hC9]
          simp [hE0R, hCt]
        simp only [htinyF, Bool.not_false, ite_true]
        have hKgt : f.eMin - 1 < (FMulV6.step3Of f a b).expMulAdj.toInt := by
          rw [hK, eMin_eq_v9]; simp [hE0, hCt]; omega
        have hdec1 : decide ((FMulV6.step3Of f a b).expMulAdj.toInt <
            f.eMin - 1) = false := by
          have : ¬ ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin - 1) := by omega
          simp [this]
        have hdec2 : decide (f.eMin - 1 <
            (FMulV6.step3Of f a b).expMulAdj.toInt) = true := by simp [hKgt]
        simp [hdec1, hdec2]
      · have hCf : C = false := Bool.eq_false_iff.mpr hCt
        have htinyT : FMulV9.tinyAfterShiftOf f a b = true := by
          unfold FMulV9.tinyAfterShiftOf
          rw [hC9]
          simp [hE0R, hCf]
        simp only [htinyT, Bool.not_true, Bool.false_eq_true, ite_false]
        have hnegR : ¬ ((FMulV9.expMulAfterShiftOf f a b).toInt < 0) := by omega
        simp only [hnegR, ite_false]
        have hstep : FMulV9.outputSubnormalOf f a b = true := by
          unfold FMulV9.outputSubnormalOf
          simp [hE0R]
        have hRes := resManForTiny_eq_v6 f hf hm a b ha hb hstep hE0R htinyT
        have hRound := roundBitForTiny_eq_v6 f hf hm a b ha hb hE0R htinyT
        have hStick := stickyBitForTiny_eq_v6 f hf hm a b ha hb hE0R htinyT
        have hKval : (FMulV6.step3Of f a b).expMulAdj.toInt = f.eMin - 1 := by
          rw [hK, eMin_eq_v9]; simp [hE0, hCf]; omega
        have hNotLt : ¬ ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin - 1) := by omega
        have hNotGt : ¬ (f.eMin - 1 < (FMulV6.step3Of f a b).expMulAdj.toInt) := by omega
        have hdec1 : decide ((FMulV6.step3Of f a b).expMulAdj.toInt <
            f.eMin - 1) = false := by simp [hNotLt]
        have hdec2 : decide (f.eMin - 1 <
            (FMulV6.step3Of f a b).expMulAdj.toInt) = false := by simp [hNotGt]
        simp only [hdec1, hdec2, Bool.false_eq_true, ite_false]
        rw [hRes, hRound, hStick]

private theorem mantAfterPlus_toNat_v9 (f : Format) (r : BitVec f.mBits)
    (inc : Bool) :
    (FMulV2.mantAfterPlus f r inc).toNat =
      r.toNat + (if inc then 1 else 0) := by
  unfold FMulV2.mantAfterPlus
  let x := BitVec.zeroExtend (f.mBits + 1) r
  let y := BitVec.ofNat (f.mBits + 1) (if inc then 1 else 0)
  have hx : x.toNat = r.toNat := zeroExtend_toNat_eq_v9 (by omega) r
  have hy : y.toNat = (if inc then 1 else 0) := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    cases inc <;> simp [Nat.two_pow_pos]
  have hlt : r.toNat + (if inc then 1 else 0) < 2 ^ (f.mBits + 1) := by
    have hr := r.isLt
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    cases inc <;> simp <;> omega
  have hsum : x.toNat + y.toNat < 2 ^ (f.mBits + 1) := by
    rw [hx, hy]; exact hlt
  change (x + y).toNat = _
  rw [BitVec.toNat_add_of_lt hsum, hx, hy]

private theorem mantAfterPlus_carry_diff (f : Format) (r : BitVec f.mBits)
    (inc : Bool) :
    (FMulV2.mantAfterPlus f r inc).getLsbD f.mBits = true →
      r.toNat = 2 ^ f.mBits - 1 := by
  intro hc
  have hto := mantAfterPlus_toNat_v9 f r inc
  have hsumlt : (FMulV2.mantAfterPlus f r inc).toNat < 2 ^ (f.mBits + 1) :=
    (FMulV2.mantAfterPlus f r inc).isLt
  have hbit := (getLsbD_eq_true_iff_two_pow_le
    (FMulV2.mantAfterPlus f r inc) f.mBits hsumlt).mp hc
  rw [hto] at hbit
  have hrlt := r.isLt
  cases inc <;> simp at hbit ⊢ <;> omega

private theorem v9_carryAfterPlus_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (rm : RoundingMode) :
    FMulV9.carryAfterPlusOf f a b rm =
      (FMulV2.mantAfterPlus f (FMulV6.resManAfterShiftOf f a b)
        (FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          (FMulV6.roundBitAfterShiftOf f a b)
          (FMulV6.stickyBitAfterShiftOf f a b)
          ((FMulV6.resManAfterShiftOf f a b).getLsbD 0))).getLsbD f.mBits := by
  unfold FMulV9.carryAfterPlusOf FMulV9.resManAfterPlusOf FMulV9.incrementOf
  rw [resManAfterShift_eq_v6 f hf hm a b ha hb hnotboth,
    roundBitAfterShift_eq_v6 f hf hm a b ha hb hnotboth,
    stickyBitAfterShift_eq_v6 f hf hm a b ha hb hnotboth]

private theorem v9_expAdjAfterShift_toInt_bounds (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    0 ≤ (FMulV9.expMulAdjAfterShiftOf f a b).toInt ∧
      (FMulV9.expMulAdjAfterShiftOf f a b).toInt ≤
        3 * (f.bias : Int) + 1 := by
  have hEb := expMulAfterShiftOf_toInt_bounds f hf hm a b ha hb
  have hAdj := v9_expMulAdj_toInt f hf hm a b ha hb
  have hcarry0 : 0 ≤ (if FMulV9.stepCarryOf f a b = true then (1 : Int) else 0) := by
    by_cases h : FMulV9.stepCarryOf f a b = true <;> simp [h]
  have hcarry1 : (if FMulV9.stepCarryOf f a b = true then (1 : Int) else 0) ≤ 1 := by
    by_cases h : FMulV9.stepCarryOf f a b = true <;> simp [h]
  by_cases ht : FMulV9.tinyAfterShiftOf f a b = true
  · unfold FMulV9.expMulAdjAfterShiftOf
    simp [ht]
    constructor <;> omega
  · have htf : FMulV9.tinyAfterShiftOf f a b = false :=
      Bool.eq_false_iff.mpr ht
    have hE9nonneg : 0 ≤ (FMulV9.expMulAfterShiftOf f a b).toInt := by
      by_cases hneg : (FMulV9.expMulAfterShiftOf f a b).toInt < 0
      · have htt := tinyAfterShift_true_of_neg f a b hneg
        rw [htt] at htf
        exact Bool.noConfusion htf
      · omega
    unfold FMulV9.expMulAdjAfterShiftOf
    simp [htf, hAdj]
    constructor <;> omega

private theorem v6_expAfterShift_toInt_ge (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    -(f.bias : Int) ≤ (FMulV6.expMulAdjAfterShiftOf f a b).toInt := by
  have hrel := expMulAdjAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hb9 := v9_expAdjAfterShift_toInt_bounds f hf hm a b ha hb
  rcases hb9 with ⟨hlo, _⟩
  omega

private theorem v6_expAfterShift_upper_of_carry (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (rm : RoundingMode)
    (hc : FMulV9.carryAfterPlusOf f a b rm = true) :
    (FMulV6.expMulAdjAfterShiftOf f a b).toInt ≤ 2 * (f.bias : Int) := by
  have hrel := expMulAdjAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hb9 := v9_expAdjAfterShift_toInt_bounds f hf hm a b ha hb
  have hleq : (FMulV6.expMulAdjAfterShiftOf f a b).toInt ≤ 2 * (f.bias : Int) + 1 := by
    rcases hb9 with ⟨_, hup⟩
    omega
  by_cases hEq : (FMulV6.expMulAdjAfterShiftOf f a b).toInt = 2 * (f.bias : Int) + 1
  · exfalso
    have hV9val : (FMulV9.expMulAdjAfterShiftOf f a b).toInt =
        3 * (f.bias : Int) + 1 := by omega
    have htinyF : FMulV9.tinyAfterShiftOf f a b = false := by
      by_cases hT : FMulV9.tinyAfterShiftOf f a b = true
      · exfalso
        unfold FMulV9.expMulAdjAfterShiftOf at hV9val
        rw [hT] at hV9val
        simp at hV9val
        have hb1 := bias_ge_one_v9 f hf
        have hb1I : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
        omega
      · exact Bool.eq_false_iff.mpr hT
    have hEb := expMulAfterShiftOf_toInt_bounds f hf hm a b ha hb
    have hAdj := v9_expMulAdj_toInt f hf hm a b ha hb
    have hV9formula : (FMulV9.expMulAfterShiftOf f a b).toInt +
        (if FMulV9.stepCarryOf f a b = true then (1 : Int) else 0) =
        3 * (f.bias : Int) + 1 := by
      rw [← hAdj]
      unfold FMulV9.expMulAdjAfterShiftOf at hV9val
      simpa [htinyF] using hV9val
    have hc01 : (if FMulV9.stepCarryOf f a b = true then (1 : Int) else 0) = 0 ∨
        (if FMulV9.stepCarryOf f a b = true then (1 : Int) else 0) = 1 := by
      by_cases h : FMulV9.stepCarryOf f a b = true <;> simp [h]
    have hEq9 : (FMulV9.expMulAfterShiftOf f a b).toInt = 3 * (f.bias : Int) := by
      rcases hc01 with h0 | h1 <;> omega
    have hcarry9 : FMulV9.stepCarryOf f a b = true := by
      by_cases h : FMulV9.stepCarryOf f a b = true
      · exact h
      · have h0 : (if FMulV9.stepCarryOf f a b = true then (1 : Int) else 0) = 0 := by simp [h]
        omega
    have hcarry6 : (FMulV6.mulLeftShiftedOf f a b).getLsbD
        (2 * f.mBits + 1) = true := by
      have hc := stepCarry_eq_v6_mulAdjusted f hf hm a b ha hb
      rw [← hc]; exact hcarry9
    have hE6 : (FMulV6.expMulAfterLeftShiftOf f a b).toInt = 2 * (f.bias : Int) := by
      have hEX := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
      omega
    have hK : (FMulV6.step3Of f a b).expMulAdj.toInt =
        2 * (f.bias : Int) + 1 := by
      have hKadj := v6_step3_expMulAdj_toInt f hf hm a b ha hb
      rw [hKadj, hE6, hcarry6]
      simp
    have houtF : FMulV6.outputSubnormalOf f a b = false := by
      have ht := tinyAfterShift_eq_v6_outputSubnormal f hf hm a b ha hb
      rw [← ht]; exact htinyF
    have houtnot : ¬ ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin) := by
      have h := houtF
      unfold FMulV6.outputSubnormalOf at h
      simpa using h
    -- hc plus fields gives resManAfterShift allones
    have hcarryEq := v9_carryAfterPlus_eq_v6 f hf hm a b ha hb hnotboth rm
    have hmant : (FMulV2.mantAfterPlus f (FMulV6.resManAfterShiftOf f a b)
        (FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          (FMulV6.roundBitAfterShiftOf f a b)
          (FMulV6.stickyBitAfterShiftOf f a b)
          ((FMulV6.resManAfterShiftOf f a b).getLsbD 0))).getLsbD
            f.mBits = true := by
      rw [← hcarryEq]; exact hc
    have hresall : (FMulV6.resManAfterShiftOf f a b).toNat = 2 ^ f.mBits - 1 :=
      mantAfterPlus_carry_diff f _ _ hmant
    unfold FMulV6.resManAfterShiftOf at hresall
    have hres3all : (FMulV6.step3Of f a b).resMan.toNat = 2 ^ f.mBits - 1 := by
      simpa [houtF] using hresall
    exact v6_carry_true_resMan_ne_allones f hf hm a b ha hb hnotboth
      hcarry6 hres3all
  · omega

private theorem v9_resManAfterPlus_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (rm : RoundingMode) :
    FMulV9.resManAfterPlusOf f a b rm =
      FMulV2.mantAfterPlus f (FMulV6.resManAfterShiftOf f a b)
        (FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          (FMulV6.roundBitAfterShiftOf f a b)
          (FMulV6.stickyBitAfterShiftOf f a b)
          ((FMulV6.resManAfterShiftOf f a b).getLsbD 0)) := by
  unfold FMulV9.resManAfterPlusOf FMulV9.incrementOf
  rw [resManAfterShift_eq_v6 f hf hm a b ha hb hnotboth,
    roundBitAfterShift_eq_v6 f hf hm a b ha hb hnotboth,
    stickyBitAfterShift_eq_v6 f hf hm a b ha hb hnotboth]

private theorem v6_finiteOf_expAfterPlus_toInt (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (rm : RoundingMode) :
    (FMulV6.finiteOf f a b rm).expAfterPlus.toInt =
      (FMulV6.expMulAdjAfterShiftOf f a b).toInt +
        (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) := by
  have hcarryEq := v9_carryAfterPlus_eq_v6 f hf hm a b ha hb hnotboth rm
  have hpow := pow_eBits_eq_two_bias_add_two_v9 f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpow
  unfold FMulV6.finiteOf
  dsimp only
  rw [← hcarryEq]
  unfold FMulV3.expMulAdjAfterPlusOf
  by_cases hc : FMulV9.carryAfterPlusOf f a b rm = true
  · simp only [hc, ite_true]
    have hw : 2 ≤ f.eBits + 1 := by have := hf.1; omega
    have h1 : (BitVec.ofNat (f.eBits + 1) 1).toInt = 1 := by
      apply toInt_ofNat_small_v9 (w := f.eBits + 1) hw
      rw [show f.eBits + 1 - 1 = f.eBits by omega, hpow]
      omega
    have hlo := v6_expAfterShift_toInt_ge f hf hm a b ha hb
    have hhi := v6_expAfterShift_upper_of_carry f hf hm a b ha hb
      hnotboth rm hc
    have hsubLo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
        (FMulV6.expMulAdjAfterShiftOf f a b).toInt + 1 := by
      rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
      have hb1 := bias_ge_one_v9 f hf
      have hb1I : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
      omega
    have hsubHi : (FMulV6.expMulAdjAfterShiftOf f a b).toInt + 1 <
        ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
      rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
      omega
    rw [toInt_add_of_range_v9 (by omega : 1 ≤ f.eBits + 1) _ _
      (by simpa [h1] using hsubLo) (by simpa [h1] using hsubHi), h1]
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    simp

private theorem overflowOf_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (rm : RoundingMode) :
    FMulV9.overflowOf f a b rm = FMulV6.overflowOf f a b rm := by
  have hexpPlus := v6_finiteOf_expAfterPlus_toInt f hf hm a b ha hb hnotboth rm
  have hrel := expMulAdjAfterShift_toInt_eq_v6 f hf hm a b ha hb
  unfold FMulV9.overflowOf FMulV6.overflowOf
  rw [hexpPlus]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have heMax : f.eMax = (f.bias : Int) := rfl
  by_cases hc : FMulV9.carryAfterPlusOf f a b rm = true <;>
    simp [hc] <;> omega

private theorem resManFinal_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (rm : RoundingMode) :
    FMulV9.resManFinalOf f a b rm = (FMulV6.finiteOf f a b rm).resManFinal := by
  have hplus := v9_resManAfterPlus_eq_v6 f hf hm a b ha hb hnotboth rm
  have hcarry := v9_carryAfterPlus_eq_v6 f hf hm a b ha hb hnotboth rm
  unfold FMulV9.resManFinalOf FMulV6.finiteOf
  dsimp only
  rw [← hcarry, hplus]
  rfl

private theorem resExpOf_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (rm : RoundingMode)
    (hov : FMulV6.overflowOf f a b rm = false) :
    FMulV9.resExpOf f a b rm =
      ((FMulV6.finiteOf f a b rm).expAfterPlus +
        BitVec.ofNat (f.eBits + 1) f.bias).extractLsb' 0 f.eBits := by
  have hExpPlus := v6_finiteOf_expAfterPlus_toInt f hf hm a b ha hb hnotboth rm
  have hrel := expMulAdjAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hExpShiftLo := v6_expAfterShift_toInt_ge f hf hm a b ha hb
  have hcarry01 : (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) = 0 ∨
      (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) = 1 := by
    by_cases hc : FMulV9.carryAfterPlusOf f a b rm = true <;> simp [hc]
  have hovnot : ¬ f.eMax < (FMulV6.finiteOf f a b rm).expAfterPlus.toInt := by
    have h := hov
    unfold FMulV6.overflowOf at h
    simpa using h
  have heMax : f.eMax = (f.bias : Int) := rfl
  have hNlo : 0 ≤ (FMulV6.finiteOf f a b rm).expAfterPlus.toInt + (f.bias : Int) := by
    have hcc : 0 ≤ (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) := by
      rcases hcarry01 with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega
    omega
  have hNhi : (FMulV6.finiteOf f a b rm).expAfterPlus.toInt + (f.bias : Int) ≤
      2 * (f.bias : Int) := by
    rw [heMax] at hovnot
    omega
  have hpow := pow_eBits_eq_two_bias_add_two_v9 f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpow
  have hw2 : 1 ≤ f.eBits + 2 := by have := hf.1; omega
  have hw1 : 1 ≤ f.eBits + 1 := by have := hf.1; omega
  have hpow1 := pow_eBits_add_one_eq_v9 f hf
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpow1
  have hb1 := bias_ge_one_v9 f hf
  have hb1I : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
  let X := FMulV9.expMulAdjAfterShiftOf f a b
  let xc := BitVec.ofNat (f.eBits + 2)
    (if FMulV9.carryAfterPlusOf f a b rm then 1 else 0)
  have hXto : X.toInt =
      (FMulV6.finiteOf f a b rm).expAfterPlus.toInt + (f.bias : Int) -
        (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) := by
    dsimp [X]
    have hcc : (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) = 0 ∨
        (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) = 1 := hcarry01
    omega
  have hXlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤ X.toInt + xc.toInt := by
    dsimp [xc]
    have hxct : (BitVec.ofNat (f.eBits + 2)
        (if FMulV9.carryAfterPlusOf f a b rm then 1 else 0)).toInt =
        (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) := by
      by_cases hc : FMulV9.carryAfterPlusOf f a b rm = true <;> simp [hc]
    rw [hxct]
    change -(((2 ^ (f.eBits + 1) : Nat) : Int)) ≤ X.toInt +
      (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0)
    rw [hpow1I]
    have hEb := v9_expAdjAfterShift_toInt_bounds f hf hm a b ha hb
    have hcc : 0 ≤ (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) := by
      rcases hcarry01 with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega
    omega
  have hXhi : X.toInt + xc.toInt < ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
    dsimp [xc]
    have hxct : (BitVec.ofNat (f.eBits + 2)
        (if FMulV9.carryAfterPlusOf f a b rm then 1 else 0)).toInt =
        (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) := by
      by_cases hc : FMulV9.carryAfterPlusOf f a b rm = true <;> simp [hc]
    rw [hxct]
    change X.toInt + (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) <
      ((2 ^ (f.eBits + 1) : Nat) : Int)
    rw [hpow1I]
    have hEb := v9_expAdjAfterShift_toInt_bounds f hf hm a b ha hb
    rcases hEb with ⟨hlo, hhi⟩
    rcases hcarry01 with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  have hXsum : (X + xc).toInt =
      (FMulV6.finiteOf f a b rm).expAfterPlus.toInt + (f.bias : Int) := by
    rw [toInt_add_of_range_v9 hw2 X xc hXlo hXhi]
    dsimp [xc]
    have hxct : (BitVec.ofNat (f.eBits + 2)
        (if FMulV9.carryAfterPlusOf f a b rm then 1 else 0)).toInt =
        (if FMulV9.carryAfterPlusOf f a b rm then (1 : Int) else 0) := by
      by_cases hc : FMulV9.carryAfterPlusOf f a b rm = true <;> simp [hc]
    rw [hxct]
    rw [hXto]
    omega
  -- toNat of both exponent sums equals the same natural number
  let N : Nat := ((FMulV6.finiteOf f a b rm).expAfterPlus.toInt +
    (f.bias : Int)).toNat
  have hNcast : (N : Int) = (FMulV6.finiteOf f a b rm).expAfterPlus.toInt +
      (f.bias : Int) := Int.toNat_of_nonneg hNlo
  have hNltE : N < 2 ^ f.eBits := by
    have hInt : (N : Int) < ((2 ^ f.eBits : Nat) : Int) := by
      rw [hNcast, hpowI]; omega
    exact_mod_cast hInt
  have hNltPow : N < 2 ^ (f.eBits + 2) :=
    Nat.lt_of_lt_of_le hNltE (Nat.pow_le_pow_right (by decide) (by omega))
  have hXsumNat : (X + xc).toNat = N := by
    apply toNat_eq_of_toInt_nonneg_v9
    · rw [hXsum, hNcast]
    · exact hNltPow
  let Y := (FMulV6.finiteOf f a b rm).expAfterPlus +
    BitVec.ofNat (f.eBits + 1) f.bias
  have hYto : Y.toInt =
      (FMulV6.finiteOf f a b rm).expAfterPlus.toInt + (f.bias : Int) := by
    dsimp [Y]
    have hbb : (BitVec.ofNat (f.eBits + 1) f.bias).toInt = (f.bias : Int) := by
      apply toInt_ofNat_small_v9 (w := f.eBits + 1) (by have := hf.1; omega)
      rw [show f.eBits + 1 - 1 = f.eBits by omega, hpow]
      omega
    have hsumLo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
        (FMulV6.finiteOf f a b rm).expAfterPlus.toInt +
          (BitVec.ofNat (f.eBits + 1) f.bias).toInt := by
      rw [hbb, show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
      omega
    have hsumHi : (FMulV6.finiteOf f a b rm).expAfterPlus.toInt +
          (BitVec.ofNat (f.eBits + 1) f.bias).toInt <
        ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
      rw [hbb, show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
      omega
    rw [toInt_add_of_range_v9 hw1 _ _ hsumLo hsumHi, hbb]
  have hYnat : Y.toNat = N := by
    apply toNat_eq_of_toInt_nonneg_v9
    · rw [hYto, hNcast]
    · have hNltPow1 : N < 2 ^ (f.eBits + 1) :=
        Nat.lt_of_lt_of_le hNltE (Nat.pow_le_pow_right (by decide) (by omega))
      exact hNltPow1
  -- finish
  apply BitVec.eq_of_toNat_eq
  unfold FMulV9.resExpOf
  dsimp only
  rw [BitVec.toNat_setWidth, hXsumNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, hYnat]

private theorem special_false_of_finite_v9 (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    f.isZero x = false ∧ f.isInf x = false ∧ f.isNaN x = false ∧
      f.isSNaN x = false := by
  have hB : f.isFiniteNonzeroB x = true :=
    (Format.isFiniteNonzeroB_eq_true_iff f x).mpr hx
  unfold Format.isFiniteNonzeroB at hB
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB
  rcases hB with ⟨⟨hz, hi⟩, hn⟩
  refine ⟨hz, hi, hn, ?_⟩
  unfold Format.isSNaN
  rw [hn]
  simp

private theorem finiteResult_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (rm : RoundingMode) :
    FMulV9.finiteResult f a b rm = FMulV6.finiteResult f a b rm := by
  have hov := overflowOf_eq_v6 f hf hm a b ha hb hnotboth rm
  unfold FMulV9.finiteResult FMulV6.finiteResult
  dsimp only
  rw [hov]
  by_cases hof : FMulV6.overflowOf f a b rm = true
  · simp only [hof, ite_true]
  · have hoff : FMulV6.overflowOf f a b rm = false := Bool.eq_false_iff.mpr hof
    simp only [hoff, Bool.false_eq_true, ite_false]
    rw [resExpOf_eq_v6 f hf hm a b ha hb hnotboth rm hoff,
      resManFinal_eq_v6 f hf hm a b ha hb hnotboth rm]

private theorem finiteFlags_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬ (FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true))
    (rm : RoundingMode) (tm : TininessMode) :
    FMulV9.finiteFlags f a b rm tm = FMulV6.flags f a b rm tm := by
  have hfinA : f.isFiniteNonzeroB a = true :=
    (Format.isFiniteNonzeroB_eq_true_iff f a).mpr ha
  have hfinB : f.isFiniteNonzeroB b = true :=
    (Format.isFiniteNonzeroB_eq_true_iff f b).mpr hb
  have hspA := special_false_of_finite_v9 f a ha
  have hspB := special_false_of_finite_v9 f b hb
  have hov := overflowOf_eq_v6 f hf hm a b ha hb hnotboth rm
  have hround := roundBitAfterShift_eq_v6 f hf hm a b ha hb hnotboth
  have hsticky := stickyBitAfterShift_eq_v6 f hf hm a b ha hb hnotboth
  have htinyBefore := tinyAfterShift_eq_v6_outputSubnormal f hf hm a b ha hb
  have htinyAfter := tinyAfterRound_eq_v6 f hf hm a b ha hb hnotboth rm
  unfold FMulV9.finiteFlags FMulV6.flags
  dsimp only
  rw [hfinA, hfinB, hov, hround, hsticky]
  have htinyBefore' : FMulV9.tinyAfterShiftOf f a b =
      FMulV6.tinyAfterShiftOf f a b := by
    rw [htinyBefore]
    rfl
  rw [htinyBefore']
  have hspA' : f.isSNaN a = false := hspA.2.2.2
  have hspB' : f.isSNaN b = false := hspB.2.2.2
  have hzA : f.isZero a = false := hspA.1
  have hzB : f.isZero b = false := hspB.1
  have hiA : f.isInf a = false := hspA.2.1
  have hiB : f.isInf b = false := hspB.2.1
  cases tm with
  | before =>
    simp [hspA', hspB', hzA, hzB, hiA, hiB]
    rw [Bool.and_comm]
  | after =>
    simp [hspA', hspB', hzA, hzB, hiA, hiB, htinyAfter]
    rw [Bool.and_comm]

private theorem both_subnormal_E6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV9.isSubnormalA f a = true)
    (hB : FMulV9.isSubnormalB f b = true) :
    (FMulV6.expMulAfterLeftShiftOf f a b).toInt =
      2 * (f.eMin : Int) - (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
  have hmls := manLeftShift_when_A_subnormal f a b hA
  have hAexp : (f.expField a).toNat = 0 := by
    have h := hA
    unfold FMulV9.isSubnormalA FMulV3.isSubnormalField at h
    have hd : decide ((f.expField a).toNat = 0) = true ∧
        decide ((f.manField a).toNat ≠ 0) = true := by simpa using h
    simpa using hd.1
  have hBexp : (f.expField b).toNat = 0 := by
    have h := hB
    unfold FMulV9.isSubnormalB FMulV3.isSubnormalField at h
    have hd : decide ((f.expField b).toNat = 0) = true ∧
        decide ((f.manField b).toNat ≠ 0) = true := by simpa using h
    simpa using hd.1
  have hbA : (FMulV9.expABiasedOf f a).toNat = 1 := by
    unfold FMulV9.expABiasedOf
    simp only [hAexp, ite_true]
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have := hf.1
    exact Nat.one_lt_two_pow (by omega)
  have hbB : (FMulV9.expBBiasedOf f b).toNat = 1 := by
    unfold FMulV9.expBBiasedOf
    simp only [hBexp, ite_true]
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have := hf.1
    exact Nat.one_lt_two_pow (by omega)
  have hform := expMulOf_toInt_formula f hf a b ha hb
  have hAfterForm := expMulAfterShiftOf_toInt_formula f hf hm a b ha hb
  have hrel := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hbB' : (FMulV9.expABiasedOf f b).toNat = 1 := hbB
  rw [hbA, hbB'] at hform
  rw [hmls] at hAfterForm
  rw [eMin_eq_v9]
  omega

private theorem both_subnormal_carry_false (f : Format) (_hf : f.Valid)
    (_hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV9.isSubnormalA f a = true)
    (hB : FMulV9.isSubnormalB f b = true) :
    (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false := by
  have hmls := manLeftShift_when_A_subnormal f a b hA
  have hml : FMulV6.mulLeftShiftedOf f a b =
      BitVec.shiftLeft (FMulV9.mulOf f a b) (FMulV9.manLeftShiftOf f a b) := by
    rw [mulAdjusted_eq_shift f a b ha hb, mul_eq_v6 f a b ha hb]
  let s := FMulV9.manLeftShiftOf f a b
  have hs : s = FMulV3.manLeftShiftOf f (f.manField a) := by
    dsimp [s]; exact hmls
  have hsle : s ≤ f.mBits := by dsimp [s]; exact manLeftShiftOf_le_v9' f a b
  have hAact : (FMulV9.manAActualOf f a).toNat < 2 ^ (f.mBits - s + 1) := by
    rw [hs]
    have := manAActual_subnormal_lt f a hA
    simpa using this
  have hBact : (FMulV9.manBActualOf f b).toNat < 2 ^ f.mBits := by
    rw [manBActual_toNat_formula]
    have hBe : (f.expField b).toNat = 0 := by
      have h := hB
      unfold FMulV9.isSubnormalB FMulV3.isSubnormalField at h
      have hd : decide ((f.expField b).toNat = 0) = true ∧
          decide ((f.manField b).toNat ≠ 0) = true := by simpa using h
      simpa using hd.1
    simp [hBe, manField_toNat_lt f b]
  have hmul : FMulV9.mulOf f a b =
      FMulV3.mulOf f (FMulV9.manAActualOf f a) (FMulV9.manBActualOf f b) := rfl
  have hmulToNat : (FMulV9.mulOf f a b).toNat =
      (FMulV9.manAActualOf f a).toNat * (FMulV9.manBActualOf f b).toNat := by
    rw [hmul, FMulV3.mulOf_toNat]
  have hmulLt : (FMulV9.mulOf f a b).toNat < 2 ^ (2 * f.mBits - s + 1) := by
    rw [hmulToNat]
    have hprod := Nat.mul_lt_mul'' hAact hBact
    have hpow : 2 ^ (f.mBits - s + 1) * 2 ^ f.mBits =
        2 ^ (2 * f.mBits - s + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rwa [hpow] at hprod
  have hmlLt : (FMulV6.mulLeftShiftedOf f a b).toNat < 2 ^ (2 * f.mBits + 1) := by
    rw [hml]
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hbound : (FMulV9.mulOf f a b).toNat * 2 ^ s < 2 ^ (2 * f.mBits + 2) := by
      have hpow : 2 ^ (2 * f.mBits - s + 1) * 2 ^ s =
          2 ^ (2 * f.mBits + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have := Nat.mul_lt_mul_of_pos_right hmulLt (Nat.two_pow_pos s)
      rw [hpow] at this
      have hle : 2 ^ (2 * f.mBits + 1) ≤ 2 ^ (2 * f.mBits + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_lt_of_le this hle
    rw [Nat.mod_eq_of_lt hbound]
    have hle : 2 ^ (2 * f.mBits - s + 1) * 2 ^ s =
        2 ^ (2 * f.mBits + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have := Nat.mul_lt_mul_of_pos_right hmulLt (Nat.two_pow_pos s)
    rw [hle] at this
    exact this
  apply getLsbD_false_of_lt_pow_v9
  exact hmlLt

private theorem subnormal_facts_v9 (f : Format) (x : BitVec f.width)
    (hx : FMulV9.isSubnormalA f x = true) :
    (f.expField x).toNat = 0 ∧ (f.manField x).toNat ≠ 0 := by
  have h := hx
  unfold FMulV9.isSubnormalA FMulV3.isSubnormalField at h
  have hd : decide ((f.expField x).toNat = 0) = true ∧
      decide ((f.manField x).toNat ≠ 0) = true := by simpa using h
  exact ⟨by simpa using hd.1, by simpa using hd.2⟩

private theorem both_subnormal_ml_lt (f : Format) (_hf : f.Valid)
    (_hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV9.isSubnormalA f a = true)
    (hB : FMulV9.isSubnormalB f b = true) :
    (FMulV6.mulLeftShiftedOf f a b).toNat < 2 ^ (2 * f.mBits + 1) := by
  have hmls := manLeftShift_when_A_subnormal f a b hA
  let s := FMulV9.manLeftShiftOf f a b
  have hs : s = FMulV3.manLeftShiftOf f (f.manField a) := by
    dsimp [s]; exact hmls
  have hsle : s ≤ f.mBits := by dsimp [s]; exact manLeftShiftOf_le_v9' f a b
  have hAact : (FMulV9.manAActualOf f a).toNat < 2 ^ (f.mBits - s + 1) := by
    rw [hs]
    simpa using manAActual_subnormal_lt f a hA
  have hBact : (FMulV9.manBActualOf f b).toNat < 2 ^ f.mBits := by
    rw [manBActual_toNat_formula]
    have hBe : (f.expField b).toNat = 0 := by
      have h := hB
      unfold FMulV9.isSubnormalB FMulV3.isSubnormalField at h
      have hd : decide ((f.expField b).toNat = 0) = true ∧
          decide ((f.manField b).toNat ≠ 0) = true := by simpa using h
      simpa using hd.1
    simp [hBe, manField_toNat_lt f b]
  have hmul : FMulV9.mulOf f a b =
      FMulV3.mulOf f (FMulV9.manAActualOf f a) (FMulV9.manBActualOf f b) := rfl
  have hmulToNat : (FMulV9.mulOf f a b).toNat =
      (FMulV9.manAActualOf f a).toNat * (FMulV9.manBActualOf f b).toNat := by
    rw [hmul, FMulV3.mulOf_toNat]
  have hmulLt : (FMulV9.mulOf f a b).toNat < 2 ^ (2 * f.mBits - s + 1) := by
    rw [hmulToNat]
    have hprod := Nat.mul_lt_mul'' hAact hBact
    have hpow : 2 ^ (f.mBits - s + 1) * 2 ^ f.mBits =
        2 ^ (2 * f.mBits - s + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rwa [hpow] at hprod
  have hml : FMulV6.mulLeftShiftedOf f a b =
      BitVec.shiftLeft (FMulV9.mulOf f a b) s := by
    dsimp [s]
    rw [mulAdjusted_eq_shift f a b ha hb, mul_eq_v6 f a b ha hb]
  rw [hml]
  rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hbound : (FMulV9.mulOf f a b).toNat * 2 ^ s < 2 ^ (2 * f.mBits + 2) := by
    have hpow : 2 ^ (2 * f.mBits - s + 1) * 2 ^ s = 2 ^ (2 * f.mBits + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have := Nat.mul_lt_mul_of_pos_right hmulLt (Nat.two_pow_pos s)
    rw [hpow] at this
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mod_eq_of_lt hbound]
  have hle : 2 ^ (2 * f.mBits - s + 1) * 2 ^ s = 2 ^ (2 * f.mBits + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have := Nat.mul_lt_mul_of_pos_right hmulLt (Nat.two_pow_pos s)
  rw [hle] at this
  exact this

private theorem both_subnormal_v9_fields (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV9.isSubnormalA f a = true)
    (hB : FMulV9.isSubnormalB f b = true) :
    FMulV9.resManAfterShiftOf f a b = 0 ∧
      FMulV9.roundBitAfterShiftOf f a b = false ∧
      FMulV9.stickyBitAfterShiftOf f a b = true := by
  have hE6 := both_subnormal_E6 f hf hm a b ha hb hA hB
  have hrel := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hsA1 : 1 ≤ FMulV3.manLeftShiftOf f (f.manField a) := by
    have h := hA
    unfold FMulV9.isSubnormalA FMulV3.isSubnormalField at h
    have hd : decide ((f.expField a).toNat = 0) = true ∧
        decide ((f.manField a).toNat ≠ 0) = true := by simpa using h
    have hmne : (f.manField a).toNat ≠ 0 := by simpa using hd.2
    have hmlt := manField_toNat_lt f a
    have hloglt : Nat.log2 (f.manField a).toNat < f.mBits :=
      (Nat.log2_lt hmne).mpr hmlt
    unfold FMulV3.manLeftShiftOf
    simp only [hmne, ite_false]
    omega
  have hbias : f.mBits + 2 ≤ f.bias := hm
  have hE9 : (FMulV9.expMulAfterShiftOf f a b).toInt =
      2 - (f.bias : Int) - (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
    rw [eMin_eq_v9] at hE6
    omega
  have hE9neg : (FMulV9.expMulAfterShiftOf f a b).toInt < 0 := by
    have hbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
    have hsI : (1 : Int) ≤ (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
      exact_mod_cast hsA1
    omega
  have htiny : FMulV9.tinyAfterShiftOf f a b = true :=
    tinyAfterShift_true_of_neg f a b hE9neg
  have hstep : FMulV9.outputSubnormalOf f a b = true := by
    unfold FMulV9.outputSubnormalOf
    have hle : (FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0 := by omega
    simp [hle]
  have hstepTrue : FMulV9.outputSubnormalOf f a b = true := hstep
  have hcarryFalse := both_subnormal_carry_false f hf hm a b ha hb hA hB
  -- resMan = 0
  have hres : FMulV9.resManAfterShiftOf f a b = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [v9_resManAfterShift_getLsbD f hf hm a b ha hb i hi]
    rw [ite_eq_right (by simp [hstep])]
    have hJ : 2 * f.mBits + 2 ≤
        ((((i + f.mBits + 1 : Nat) : Int) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat) := by
      have hI : ((2 * f.mBits + 2 : Nat) : Int) ≤
          (((i + f.mBits + 1 : Nat) : Int) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)) := by
        rw [hE6, eMin_eq_v9]
        have hbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
        have hsI : (1 : Int) ≤
            (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
          exact_mod_cast hsA1
        omega
      have hnonneg : 0 ≤ (((i + f.mBits + 1 : Nat) : Int) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)) := by omega
      have hI' : ((2 * f.mBits + 2 : Nat) : Int) ≤
          ((((i + f.mBits + 1 : Nat) : Int) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt - (f.bias : Int)).toNat : Int) := by
        rw [Int.toNat_of_nonneg hnonneg]; exact hI
      exact_mod_cast hI'
    rw [BitVec.getLsbD_of_ge (FMulV6.mulLeftShiftedOf f a b) _ (by omega)]
    simp
  -- round = false
  have hround : FMulV9.roundBitAfterShiftOf f a b = false := by
    rw [v9_roundAfterShift_get f hf hm a b ha hb]
    rw [ite_eq_right (by simp [hstep])]
    have hRge : 2 * f.mBits + 1 ≤
        ((((f.mBits : Int) - (f.bias : Int)) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) := by
      have hI : ((2 * f.mBits + 1 : Nat) : Int) ≤
          (((f.mBits : Int) - (f.bias : Int)) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt) := by
        rw [hE6, eMin_eq_v9]
        have hbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
        have hsI : (1 : Int) ≤
            (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
          exact_mod_cast hsA1
        omega
      have hnonneg : 0 ≤ (((f.mBits : Int) - (f.bias : Int)) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt) := by omega
      have hI' : ((2 * f.mBits + 1 : Nat) : Int) ≤
          (((((f.mBits : Int) - (f.bias : Int)) -
            (FMulV6.expMulAfterLeftShiftOf f a b).toInt)).toNat : Int) := by
        rw [Int.toNat_of_nonneg hnonneg]; exact hI
      exact_mod_cast hI'
    by_cases hlt : ((((f.mBits : Int) - (f.bias : Int)) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) < 2 * f.mBits + 2
    · have hEq : ((((f.mBits : Int) - (f.bias : Int)) -
          (FMulV6.expMulAfterLeftShiftOf f a b).toInt).toNat) = 2 * f.mBits + 1 := by omega
      rw [hEq]
      exact hcarryFalse
    · rw [BitVec.getLsbD_of_ge (FMulV6.mulLeftShiftedOf f a b) _ (by omega)]
  -- sticky = true
  have hsticky : FMulV9.stickyBitAfterShiftOf f a b = true := by
    have hshiftOne : FMulV9.shiftOneOf f a b = false := by
      unfold FMulV9.shiftOneOf
      simp [hstep]
    unfold FMulV9.stickyBitAfterShiftOf
    rw [hshiftOne]
    simp only [Bool.false_eq_true, ite_false]
    have hAfterForm := expMulAfterShiftOf_toInt_formula f hf hm a b ha hb
    have hE9ex : (FMulV9.expMulAfterShiftOf f a b).toInt =
        2 - (f.bias : Int) - (FMulV3.manLeftShiftOf f (f.manField a) : Int) := hE9
    have hsEq : FMulV9.manLeftShiftOf f a b =
        FMulV3.manLeftShiftOf f (f.manField a) :=
      manLeftShift_when_A_subnormal f a b hA
    have hExpMul : (FMulV9.expMulOf f a b).toInt = 2 - (f.bias : Int) := by
      rw [hsEq] at hAfterForm
      omega
    have hR := rightShiftOf_subnormal_toNat f hf hm a b ha hb hstep
    have hRval : (FMulV9.rightShiftOf f a b).toNat =
        f.mBits + (f.bias - 1) := by
      rw [hR, hExpMul]
      have hb1 := bias_ge_one_v9 f hf
      have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
      have hpos : (f.mBits + 1 - (2 - (f.bias : Int))) =
          ((f.mBits + (f.bias - 1) : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_sub (by
          have := bias_ge_one_v9 f hf; exact this)]
        omega
      rw [hpos]
      exact Int.toNat_natCast _
    have htle2 : FMulV9.stickyShiftOf f a b ≤ 2 := by
      unfold FMulV9.stickyShiftOf
      dsimp only
      rw [hRval]
      by_cases hgt : f.mBits + (f.bias - 1) > 2 * f.mBits + 3
      · rw [ite_eq_left hgt]; omega
      · rw [ite_eq_right hgt]; omega
    have hAman := subnormal_facts_v9 f a hA
    have hBe : (f.expField b).toNat = 0 := by
      have h := hB
      unfold FMulV9.isSubnormalB FMulV3.isSubnormalField at h
      have hd : decide ((f.expField b).toNat = 0) = true ∧
          decide ((f.manField b).toNat ≠ 0) = true := by simpa using h
      simpa using hd.1
    have hBman : (f.manField b).toNat ≠ 0 := by
      have h := hB
      unfold FMulV9.isSubnormalB FMulV3.isSubnormalField at h
      have hd : decide ((f.expField b).toNat = 0) = true ∧
          decide ((f.manField b).toNat ≠ 0) = true := by simpa using h
      simpa using hd.2
    have hApos : 0 < (FMulV9.manAActualOf f a).toNat := by
      rw [manAActual_toNat_formula]
      simp [hAman.1, Nat.pos_of_ne_zero hAman.2]
    have hBpos : 0 < (FMulV9.manBActualOf f b).toNat := by
      rw [manBActual_toNat_formula]
      simp [hBe, Nat.pos_of_ne_zero hBman]
    have hmul : FMulV9.mulOf f a b =
        FMulV3.mulOf f (FMulV9.manAActualOf f a) (FMulV9.manBActualOf f b) := rfl
    have hmulToNat : (FMulV9.mulOf f a b).toNat =
        (FMulV9.manAActualOf f a).toNat * (FMulV9.manBActualOf f b).toNat := by
      rw [hmul, FMulV3.mulOf_toNat]
    have hmulpos : 0 < (FMulV9.mulOf f a b).toNat := by
      rw [hmulToNat]; exact Nat.mul_pos hApos hBpos
    have hAactLt : (FMulV9.manAActualOf f a).toNat < 2 ^ f.mBits := by
      rw [manAActual_toNat_formula]; simp [hAman.1, manField_toNat_lt f a]
    have hBactLt : (FMulV9.manBActualOf f b).toNat < 2 ^ f.mBits := by
      rw [manBActual_toNat_formula]; simp [hBe, manField_toNat_lt f b]
    have hmulLt : (FMulV9.mulOf f a b).toNat < 2 ^ (2 * f.mBits) := by
      rw [hmulToNat]
      have hprod := Nat.mul_lt_mul'' hAactLt hBactLt
      have hpow : 2 ^ f.mBits * 2 ^ f.mBits = 2 ^ (2 * f.mBits) := by
        rw [← Nat.pow_add]; congr 1; omega
      rwa [hpow] at hprod
    have hleftne : (FMulV9.mulLeftShiftedOf f a b).toNat ≠ 0 := by
      unfold FMulV9.mulLeftShiftedOf
      rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      let t := FMulV9.stickyShiftOf f a b
      have ht : t ≤ 2 := htle2
      have hbound : (FMulV9.mulOf f a b).toNat * 2 ^ t < 2 ^ (2 * f.mBits + 2) := by
        have hpow : 2 ^ (2 * f.mBits) * 2 ^ 2 = 2 ^ (2 * f.mBits + 2) := by
          rw [← Nat.pow_add]
        have hlepow : 2 ^ t ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) ht
        calc
          (FMulV9.mulOf f a b).toNat * 2 ^ t
              ≤ (FMulV9.mulOf f a b).toNat * 2 ^ 2 :=
                Nat.mul_le_mul_left _ hlepow
          _ < 2 ^ (2 * f.mBits) * 2 ^ 2 :=
                Nat.mul_lt_mul_of_pos_right hmulLt (Nat.two_pow_pos 2)
          _ = 2 ^ (2 * f.mBits + 2) := hpow
      rw [Nat.mod_eq_of_lt hbound]
      exact Nat.ne_of_gt (Nat.mul_pos hmulpos (Nat.two_pow_pos t))
    simp [hleftne]
  exact ⟨hres, hround, hsticky⟩

private theorem both_subnormal_v6_fields (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV9.isSubnormalA f a = true)
    (hB : FMulV9.isSubnormalB f b = true) :
    FMulV6.resManAfterShiftOf f a b = 0 ∧
      FMulV6.roundBitAfterShiftOf f a b = false ∧
      FMulV6.stickyBitAfterShiftOf f a b = true := by
  have hE6 := both_subnormal_E6 f hf hm a b ha hb hA hB
  have hrel := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hsA1 : 1 ≤ FMulV3.manLeftShiftOf f (f.manField a) := by
    have h := hA
    unfold FMulV9.isSubnormalA FMulV3.isSubnormalField at h
    have hd : decide ((f.expField a).toNat = 0) = true ∧
        decide ((f.manField a).toNat ≠ 0) = true := by simpa using h
    have hmne : (f.manField a).toNat ≠ 0 := by simpa using hd.2
    have hmlt := manField_toNat_lt f a
    have hloglt : Nat.log2 (f.manField a).toNat < f.mBits :=
      (Nat.log2_lt hmne).mpr hmlt
    unfold FMulV3.manLeftShiftOf
    simp only [hmne, ite_false]
    omega
  have hE9 : (FMulV9.expMulAfterShiftOf f a b).toInt =
      2 - (f.bias : Int) - (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
    rw [eMin_eq_v9] at hE6
    omega
  have hE9neg : (FMulV9.expMulAfterShiftOf f a b).toInt < 0 := by
    have hbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
    have hsI : (1 : Int) ≤ (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
      exact_mod_cast hsA1
    omega
  have htiny : FMulV9.tinyAfterShiftOf f a b = true :=
    tinyAfterShift_true_of_neg f a b hE9neg
  have hout : FMulV6.outputSubnormalOf f a b = true := by
    have h := tinyAfterShift_eq_v6_outputSubnormal f hf hm a b ha hb
    rw [← h]; exact htiny
  have hcarryFalse := both_subnormal_carry_false f hf hm a b ha hb hA hB
  let s := FMulV6.step3Of f a b
  have hK : s.expMulAdj.toInt = (FMulV6.expMulAfterLeftShiftOf f a b).toInt := by
    dsimp [s]
    rw [v6_step3_expMulAdj_toInt f hf hm a b ha hb]
    have hbit : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
      rw [← BitVec.getLsbD_eq_getElem (x := FMulV6.mulLeftShiftedOf f a b)
        (i := 2 * f.mBits + 1) (by omega)]
      exact hcarryFalse
    simp [hbit]
  have hdval : (FMulV3.rightShiftOf f s.expMulAdj).toNat =
      f.bias - 1 + FMulV3.manLeftShiftOf f (f.manField a) := by
    have hR := v6_rightShift_toNat f hf hm a b ha hb hout
    dsimp [s]
    rw [hR, hK, hE6, eMin_eq_v9]
    have hpos : (1 - (f.bias : Int) -
        (2 * (1 - (f.bias : Int)) -
          (FMulV3.manLeftShiftOf f (f.manField a) : Int))) =
        ((f.bias - 1 + FMulV3.manLeftShiftOf f (f.manField a) : Nat) : Int) := by
      have hb1 := bias_ge_one_v9 f hf
      rw [show (1 : Int) - (f.bias : Int) - (2 * (1 - (f.bias : Int)) -
          (FMulV3.manLeftShiftOf f (f.manField a) : Int)) =
          (f.bias : Int) - 1 + (FMulV3.manLeftShiftOf f (f.manField a) : Int) by
            omega]
      rw [Int.natCast_add, Int.natCast_sub (by
        have := bias_ge_one_v9 f hf; exact this)]
      omega
    rw [hpos]
    exact Int.toNat_natCast _
  have hdgt : f.mBits + 1 < (FMulV3.rightShiftOf f s.expMulAdj).toNat := by
    rw [hdval]
    have hbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
    have hsI : (1 : Int) ≤ (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
      exact_mod_cast hsA1
    omega
  have hres : FMulV6.resManAfterShiftOf f a b = 0 := by
    unfold FMulV6.resManAfterShiftOf
    dsimp only
    simp only [hout, ite_true]
    dsimp [s]
    unfold FMulV3.resManAfterShiftOf
    rw [BitVec.ushiftRight_eq', hdval]
    rw [BitVec.ushiftRight_eq_zero (by omega : f.mBits + 1 ≤ _)]
    simp
  have hround : FMulV6.roundBitAfterShiftOf f a b = false := by
    unfold FMulV6.roundBitAfterShiftOf
    dsimp only
    simp only [hout, ite_true]
    unfold FMulV3.roundBitAfterShiftOf
    dsimp only
    rw [hdval]
    have hne0 : f.bias - 1 + FMulV3.manLeftShiftOf f (f.manField a) ≠ 0 := by
      have hbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
      have hsI : (1 : Int) ≤ (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
        exact_mod_cast hsA1
      omega
    have hnotle : ¬ f.bias - 1 + FMulV3.manLeftShiftOf f (f.manField a) ≤
        f.mBits + 1 := by
      have hbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
      have hsI : (1 : Int) ≤ (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
        exact_mod_cast hsA1
      omega
    simp [hnotle]
  have hsticky : FMulV6.stickyBitAfterShiftOf f a b = true := by
    unfold FMulV6.stickyBitAfterShiftOf
    dsimp only
    simp only [hout, ite_true]
    unfold FMulV3.stickyBitAfterShiftOf
    dsimp only
    rw [hdval]
    have hmin : Nat.min (f.mBits + 1)
        (f.bias - 1 + FMulV3.manLeftShiftOf f (f.manField a) - 1) =
        f.mBits + 1 := by
      apply Nat.min_eq_left
      have hbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
      have hsI : (1 : Int) ≤ (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
        exact_mod_cast hsA1
      omega
    rw [hmin]
    have hwto : (FMulV3.manWithLeadingOneOf f (FMulV6.step3Of f a b).resMan).toNat =
        ((FMulV6.step3Of f a b).resMan.toNat + 2 ^ f.mBits) %
          2 ^ (f.mBits + 1) := by
      unfold FMulV3.manWithLeadingOneOf
      rw [BitVec.toNat_add, zeroExtend_toNat_eq_v9 (by omega),
        BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : f.mBits < f.mBits + 1))]
    have hwsumlt : (FMulV6.step3Of f a b).resMan.toNat + 2 ^ f.mBits <
        2 ^ (f.mBits + 1) := by
      have hman := (FMulV6.step3Of f a b).resMan.isLt
      have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hwpos : 0 < (FMulV3.manWithLeadingOneOf f
        (FMulV6.step3Of f a b).resMan).toNat := by
      rw [hwto, Nat.mod_eq_of_lt hwsumlt]
      omega
    have hwlt : (FMulV3.manWithLeadingOneOf f
        (FMulV6.step3Of f a b).resMan).toNat < 2 ^ (f.mBits + 1) :=
      (FMulV3.manWithLeadingOneOf f (FMulV6.step3Of f a b).resMan).isLt
    have hmod : (FMulV3.manWithLeadingOneOf f
        (FMulV6.step3Of f a b).resMan).toNat % 2 ^ (f.mBits + 1) =
        (FMulV3.manWithLeadingOneOf f
          (FMulV6.step3Of f a b).resMan).toNat := Nat.mod_eq_of_lt hwlt
    have hdec : decide ((FMulV3.manWithLeadingOneOf f
        (FMulV6.step3Of f a b).resMan).toNat % 2 ^ (f.mBits + 1) ≠ 0) = true := by
      simp [hmod, Nat.ne_of_gt hwpos]
    simp [Nat.ne_of_gt hwpos]
  exact ⟨hres, hround, hsticky⟩

private theorem both_subnormal_pre (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV9.isSubnormalA f a = true)
    (hB : FMulV9.isSubnormalB f b = true) :
    (FMulV9.expMulAfterShiftOf f a b).toInt < 0 ∧
      FMulV9.tinyAfterShiftOf f a b = true ∧
      FMulV9.outputSubnormalOf f a b = true ∧
      FMulV6.outputSubnormalOf f a b = true ∧
      (FMulV6.step3Of f a b).expMulAdj.toInt =
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt := by
  have hE6 := both_subnormal_E6 f hf hm a b ha hb hA hB
  have hrel := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hsA1 : 1 ≤ FMulV3.manLeftShiftOf f (f.manField a) := by
    have h := hA
    unfold FMulV9.isSubnormalA FMulV3.isSubnormalField at h
    have hd : decide ((f.expField a).toNat = 0) = true ∧
        decide ((f.manField a).toNat ≠ 0) = true := by simpa using h
    have hmne : (f.manField a).toNat ≠ 0 := by simpa using hd.2
    have hmlt := manField_toNat_lt f a
    have hloglt : Nat.log2 (f.manField a).toNat < f.mBits :=
      (Nat.log2_lt hmne).mpr hmlt
    unfold FMulV3.manLeftShiftOf
    simp only [hmne, ite_false]
    omega
  have hE9 : (FMulV9.expMulAfterShiftOf f a b).toInt =
      2 - (f.bias : Int) - (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
    rw [eMin_eq_v9] at hE6
    omega
  have hneg : (FMulV9.expMulAfterShiftOf f a b).toInt < 0 := by
    have hbI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
    have hsI : (1 : Int) ≤ (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
      exact_mod_cast hsA1
    omega
  have htiny : FMulV9.tinyAfterShiftOf f a b = true :=
    tinyAfterShift_true_of_neg f a b hneg
  have hstep : FMulV9.outputSubnormalOf f a b = true := by
    unfold FMulV9.outputSubnormalOf
    have hle : (FMulV9.expMulAfterShiftOf f a b).toInt ≤ 0 := by omega
    simp [hle]
  have hout : FMulV6.outputSubnormalOf f a b = true := by
    have h := tinyAfterShift_eq_v6_outputSubnormal f hf hm a b ha hb
    rw [← h]; exact htiny
  have hcarryFalse := both_subnormal_carry_false f hf hm a b ha hb hA hB
  have hK : (FMulV6.step3Of f a b).expMulAdj.toInt =
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt := by
    rw [v6_step3_expMulAdj_toInt f hf hm a b ha hb]
    have hbit : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
      rw [← BitVec.getLsbD_eq_getElem (x := FMulV6.mulLeftShiftedOf f a b)
        (i := 2 * f.mBits + 1) (by omega)]
      exact hcarryFalse
    simp [hbit]
  exact ⟨hneg, htiny, hstep, hout, hK⟩

private theorem both_subnormal_finiteResult_eq (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV9.isSubnormalA f a = true)
    (hB : FMulV9.isSubnormalB f b = true)
    (rm : RoundingMode) :
    FMulV9.finiteResult f a b rm = FMulV6.finiteResult f a b rm := by
  have hpre := both_subnormal_pre f hf hm a b ha hb hA hB
  have hE9neg := hpre.1
  have htiny := hpre.2.1
  have hstep := hpre.2.2.1
  have hout6 := hpre.2.2.2.1
  have hK6 := hpre.2.2.2.2
  have hV9f := both_subnormal_v9_fields f hf hm a b ha hb hA hB
  have hV6f := both_subnormal_v6_fields f hf hm a b ha hb hA hB
  have hE6 := both_subnormal_E6 f hf hm a b ha hb hA hB
  let inc := FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true
    ((0 : BitVec f.mBits).getLsbD 0)
  have hinc0 : (0 : BitVec f.mBits).getLsbD 0 = false := by simp
  have hcarryMant : (FMulV2.mantAfterPlus f (0 : BitVec f.mBits) inc).getLsbD
      f.mBits = false := by
    apply getLsbD_false_of_lt_pow_v9
    have hto := mantAfterPlus_toNat_v9 f (0 : BitVec f.mBits) inc
    rw [hto]
    have hm1 : 1 ≤ f.mBits := hf.2
    cases inc <;> simp <;> omega
  have hV9carry : FMulV9.carryAfterPlusOf f a b rm = false := by
    unfold FMulV9.carryAfterPlusOf FMulV9.resManAfterPlusOf FMulV9.incrementOf
    rw [hV9f.1, hV9f.2.1, hV9f.2.2]
    simpa [inc] using hcarryMant
  have hV6carry : (FMulV2.mantAfterPlus f (FMulV6.resManAfterShiftOf f a b)
      (FAddV2.roundingLogic rm (FMulV3.specSign f a b)
        (FMulV6.roundBitAfterShiftOf f a b)
        (FMulV6.stickyBitAfterShiftOf f a b)
        ((FMulV6.resManAfterShiftOf f a b).getLsbD 0))).getLsbD
          f.mBits = false := by
    rw [hV6f.1, hV6f.2.1, hV6f.2.2]
    simpa [inc] using hcarryMant
  have hV9man : FMulV9.resManFinalOf f a b rm =
      (FMulV2.mantAfterPlus f (0 : BitVec f.mBits) inc).extractLsb' 0 f.mBits := by
    unfold FMulV9.resManFinalOf
    rw [hV9carry]
    simp only [Bool.false_eq_true, ite_false]
    unfold FMulV9.resManAfterPlusOf FMulV9.incrementOf
    rw [hV9f.1, hV9f.2.1, hV9f.2.2]
  have hV9expAdj0 : FMulV9.expMulAdjAfterShiftOf f a b = 0 := by
    unfold FMulV9.expMulAdjAfterShiftOf
    simp [htiny]
  have hV9resExp : FMulV9.resExpOf f a b rm = 0 := by
    unfold FMulV9.resExpOf
    rw [hV9expAdj0, hV9carry]
    simp
  have hV9ov : FMulV9.overflowOf f a b rm = false := by
    unfold FMulV9.overflowOf
    have hbpos : 0 < f.eMax + (f.bias : Int) := by
      have hb0 : 0 < (f.bias : Int) := by
        have := bias_ge_one_v9 f hf
        have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast this
        omega
      have heMax : f.eMax = (f.bias : Int) := rfl
      omega
    have hlt : ¬ (f.eMax + (f.bias : Int) < 0) := by omega
    have hne : (0 : Int) ≠ f.eMax + (f.bias : Int) := by omega
    simp [hV9expAdj0, hV9carry, hlt, hne]
  -- V6 finiteOf fields
  have hV6expShift : FMulV6.expMulAdjAfterShiftOf f a b =
      BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
    unfold FMulV6.expMulAdjAfterShiftOf FMulV3.expMulAdjAfterShiftOf
    simp [hout6]
  have hV6expPlus : (FMulV6.finiteOf f a b rm).expAfterPlus =
      BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
    unfold FMulV6.finiteOf
    dsimp only
    rw [hV6f.1, hV6f.2.1, hV6f.2.2]
    have hcarry' : (FMulV2.mantAfterPlus f (FMulV6.resManAfterShiftOf f a b)
        (FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          (FMulV6.roundBitAfterShiftOf f a b)
          (FMulV6.stickyBitAfterShiftOf f a b)
          ((FMulV6.resManAfterShiftOf f a b).getLsbD 0))).getLsbD
            f.mBits = false := hV6carry
    have hcarryElem : (FMulV2.mantAfterPlus f (0 : BitVec f.mBits)
        (FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true false))[f.mBits] = false := by
      rw [← BitVec.getLsbD_eq_getElem (x := FMulV2.mantAfterPlus f (0 : BitVec f.mBits)
        (FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true false))
        (i := f.mBits) (by omega)]
      simpa [inc, hinc0] using hcarryMant
    have hcarryElem' : (FMulV2.mantAfterPlus f (0#f.mBits)
        (FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true false))[f.mBits] =
        false := by simpa using hcarryElem
    unfold FMulV3.expMulAdjAfterPlusOf
    simp [hcarryElem', hV6expShift]
  have hV6man : (FMulV6.finiteOf f a b rm).resManFinal =
      (FMulV2.mantAfterPlus f (0 : BitVec f.mBits) inc).extractLsb' 0 f.mBits := by
    unfold FMulV6.finiteOf
    dsimp only
    rw [hV6f.1, hV6f.2.1, hV6f.2.2]
    have hcarry' : (FMulV2.mantAfterPlus f (0 : BitVec f.mBits)
        (FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true
          ((0 : BitVec f.mBits).getLsbD 0))).getLsbD f.mBits = false := by
      simpa [inc] using hcarryMant
    simp only [hcarry', Bool.false_eq_true, ite_false]
    simp [inc]
  have hV6ov : FMulV6.overflowOf f a b rm = false := by
    unfold FMulV6.overflowOf
    rw [hV6expPlus]
    rw [toInt_ofInt_neg_bias_w f hf]
    have hnot : ¬ f.eMax < -(f.bias : Int) := by
      have heMax : f.eMax = (f.bias : Int) := rfl
      have hb0 : 0 < (f.bias : Int) := by
        have := bias_ge_one_v9 f hf
        have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast this
        omega
      omega
    simp [hnot]
  have hV6resExp : ((FMulV6.finiteOf f a b rm).expAfterPlus +
      BitVec.ofNat (f.eBits + 1) f.bias).extractLsb' 0 f.eBits = 0 := by
    rw [hV6expPlus]
    have hw : 1 ≤ f.eBits + 1 := by have := hf.1; omega
    have hpow := pow_eBits_eq_two_bias_add_two_v9 f hf
    have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
      exact_mod_cast hpow
    have hb1 := bias_ge_one_v9 f hf
    have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
    have hx : (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt =
        -(f.bias : Int) := toInt_ofInt_neg_bias_w f hf
    have hy : (BitVec.ofNat (f.eBits + 1) f.bias).toInt = (f.bias : Int) := by
      apply toInt_ofNat_small_v9 (w := f.eBits + 1) (by have := hf.1; omega)
      rw [show f.eBits + 1 - 1 = f.eBits by omega, hpow]
      omega
    have hzero : (0 : BitVec (f.eBits + 1)).toInt = 0 := by simp
    have hsum : (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) +
        BitVec.ofNat (f.eBits + 1) f.bias) = 0 := by
      apply BitVec.eq_of_toInt_eq
      rw [toInt_add_of_range_v9 hw _ _ (by
        rw [hx, hy, show f.eBits + 1 - 1 = f.eBits by omega, hpowI]; omega)
        (by rw [hx, hy, show f.eBits + 1 - 1 = f.eBits by omega, hpowI]; omega),
        hx, hy]
      rw [hzero]
      omega
    rw [hsum]
    simp
  -- finish both finiteResult
  unfold FMulV9.finiteResult FMulV6.finiteResult
  dsimp only
  rw [hV9ov, hV6ov, hV9resExp, hV9man, hV6man, hV6resExp]

private theorem both_subnormal_finiteFlags_eq (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV9.isSubnormalA f a = true)
    (hB : FMulV9.isSubnormalB f b = true)
    (rm : RoundingMode) (tm : TininessMode) :
    FMulV9.finiteFlags f a b rm tm = FMulV6.flags f a b rm tm := by
  have hpre := both_subnormal_pre f hf hm a b ha hb hA hB
  have hE9neg := hpre.1
  have htiny := hpre.2.1
  have hout6 := hpre.2.2.2.1
  have hK6 := hpre.2.2.2.2
  have hV9f := both_subnormal_v9_fields f hf hm a b ha hb hA hB
  have hV6f := both_subnormal_v6_fields f hf hm a b ha hb hA hB
  have hrel := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
  have hKlt : (FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin - 1 := by
    have hEm1 : f.eMin - 1 = -(f.bias : Int) := by
      rw [eMin_eq_v9]; omega
    rw [hK6, hEm1]
    have hE6 := expMulAfterShift_toInt_eq_v6 f hf hm a b ha hb
    -- hrel : E9 = E6+bias
    omega
  have hV9tinyAfter : FMulV9.tinyAfterRoundOf f a b rm = true := by
    unfold FMulV9.tinyAfterRoundOf
    dsimp only
    simp [htiny, hE9neg]
  have hV6tinyAfter : FMulV6.tinyAfterRoundOf f a b rm = true := by
    unfold FMulV6.tinyAfterRoundOf
    dsimp only
    have hdec : decide ((FMulV6.step3Of f a b).expMulAdj.toInt <
        f.eMin - 1) = true := by simp [hKlt]
    simp [hdec]
  have hV9ov : FMulV9.overflowOf f a b rm = false := by
    unfold FMulV9.overflowOf
    have hV9adj0 : FMulV9.expMulAdjAfterShiftOf f a b = 0 := by
      unfold FMulV9.expMulAdjAfterShiftOf
      simp [htiny]
    have hV9carry : FMulV9.carryAfterPlusOf f a b rm = false := by
      unfold FMulV9.carryAfterPlusOf FMulV9.resManAfterPlusOf FMulV9.incrementOf
      rw [hV9f.1, hV9f.2.1, hV9f.2.2]
      let inc := FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true
        ((0 : BitVec f.mBits).getLsbD 0)
      have hmant : (FMulV2.mantAfterPlus f (0 : BitVec f.mBits) inc).getLsbD
          f.mBits = false := by
        apply getLsbD_false_of_lt_pow_v9
        have hto := mantAfterPlus_toNat_v9 f (0 : BitVec f.mBits) inc
        rw [hto]
        have hm1 : 1 ≤ f.mBits := hf.2
        cases inc <;> simp <;> omega
      simpa [inc] using hmant
    have hbpos : 0 < f.eMax + (f.bias : Int) := by
      have hb0 : 0 < (f.bias : Int) := by
        have := bias_ge_one_v9 f hf
        have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast this
        omega
      have heMax : f.eMax = (f.bias : Int) := rfl
      omega
    have hlt : ¬ (f.eMax + (f.bias : Int) < 0) := by omega
    have hne : (0 : Int) ≠ f.eMax + (f.bias : Int) := by omega
    simp [hV9adj0, hV9carry, hlt, hne]
  have hV6ov : FMulV6.overflowOf f a b rm = false := by
    have hcarryMant : (FMulV2.mantAfterPlus f (0 : BitVec f.mBits)
        (FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true
          ((0 : BitVec f.mBits).getLsbD 0))).getLsbD f.mBits = false := by
      apply getLsbD_false_of_lt_pow_v9
      have hto := mantAfterPlus_toNat_v9 f (0 : BitVec f.mBits)
        (FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true
          ((0 : BitVec f.mBits).getLsbD 0))
      rw [hto]
      have hm1 : 1 ≤ f.mBits := hf.2
      cases FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true
          ((0 : BitVec f.mBits).getLsbD 0) <;> simp <;> omega
    have hV6expPlus : (FMulV6.finiteOf f a b rm).expAfterPlus =
        BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
      have hV6expShift : FMulV6.expMulAdjAfterShiftOf f a b =
          BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
        unfold FMulV6.expMulAdjAfterShiftOf FMulV3.expMulAdjAfterShiftOf
        simp [hout6]
      unfold FMulV6.finiteOf
      dsimp only
      rw [hV6f.1, hV6f.2.1, hV6f.2.2]
      have hcarryElem : (FMulV2.mantAfterPlus f (0 : BitVec f.mBits)
          (FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true false))[f.mBits] = false := by
        rw [← BitVec.getLsbD_eq_getElem (x := FMulV2.mantAfterPlus f (0 : BitVec f.mBits)
          (FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true false))
          (i := f.mBits) (by omega)]
        simpa using hcarryMant
      have hcarryElem' : (FMulV2.mantAfterPlus f (0#f.mBits)
          (FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true false))[f.mBits] =
          false := by simpa using hcarryElem
      unfold FMulV3.expMulAdjAfterPlusOf
      simp [hcarryElem', hV6expShift]
    unfold FMulV6.overflowOf
    rw [hV6expPlus]
    rw [toInt_ofInt_neg_bias_w f hf]
    have hnot : ¬ f.eMax < -(f.bias : Int) := by
      have heMax : f.eMax = (f.bias : Int) := rfl
      have hb0 : 0 < (f.bias : Int) := by
        have := bias_ge_one_v9 f hf
        have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast this
        omega
      omega
    simp [hnot]
  have hfinA : f.isFiniteNonzeroB a = true :=
    (Format.isFiniteNonzeroB_eq_true_iff f a).mpr ha
  have hfinB : f.isFiniteNonzeroB b = true :=
    (Format.isFiniteNonzeroB_eq_true_iff f b).mpr hb
  have hspA := special_false_of_finite_v9 f a ha
  have hspB := special_false_of_finite_v9 f b hb
  have hroundEq : FMulV9.roundBitAfterShiftOf f a b =
      FMulV6.roundBitAfterShiftOf f a b := by rw [hV9f.2.1, hV6f.2.1]
  have hstickyEq : FMulV9.stickyBitAfterShiftOf f a b =
      FMulV6.stickyBitAfterShiftOf f a b := by rw [hV9f.2.2, hV6f.2.2]
  have htinyEq : FMulV9.tinyAfterShiftOf f a b =
      FMulV6.tinyAfterShiftOf f a b := by
    rw [htiny]
    exact hout6.symm
  unfold FMulV9.finiteFlags FMulV6.flags
  dsimp only
  rw [hV9ov, hV6ov, hfinA, hfinB, hroundEq, hstickyEq, htinyEq,
    hV9tinyAfter, hV6tinyAfter]
  have hspA' := hspA
  have hspB' := hspB
  rcases hspA with ⟨hzA, hiA, hnanA, hsnA⟩
  rcases hspB with ⟨hzB, hiB, hnanB, hsnB⟩
  cases tm with
  | before => simp [hzA, hzB, hiA, hiB, hsnA, hsnB]; rw [Bool.and_comm]
  | after => simp [hzA, hzB, hiA, hiB, hsnA, hsnB]

private theorem isSNaN_imp_isNaN (f : Format) (x : BitVec f.width)
    (h : f.isSNaN x = true) : f.isNaN x = true := by
  have h' := h
  simp only [Format.isSNaN, Bool.and_eq_true] at h'
  exact h'.1

private theorem isZero_not_isNaN (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isZero x = true) : f.isNaN x = false := by
  by_cases hn : f.isNaN x = true
  · have hz := h
    unfold Format.isZero at hz
    unfold Format.isNaN at hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz hn
    rcases hz with ⟨hz1, _⟩
    rcases hn with ⟨hn1, _⟩
    have hpow4 : 4 ≤ 2 ^ f.eBits := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hf.1; omega : 2 ≤ f.eBits)
      have h4 : 2 ^ 2 = 4 := by decide
      omega
    have hpos := Nat.two_pow_pos f.eBits
    omega
  · exact Bool.eq_false_iff.mpr hn

private theorem isZero_not_isInf (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isZero x = true) : f.isInf x = false := by
  by_cases hi : f.isInf x = true
  · have hz := h
    unfold Format.isZero at hz
    unfold Format.isInf at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz hi
    rcases hz with ⟨hz1, _⟩
    rcases hi with ⟨hi1, _⟩
    have hpow4 : 4 ≤ 2 ^ f.eBits := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hf.1; omega : 2 ≤ f.eBits)
      have h4 : 2 ^ 2 = 4 := by decide
      omega
    have hpos := Nat.two_pow_pos f.eBits
    omega
  · exact Bool.eq_false_iff.mpr hi

private theorem isInf_not_isNaN (f : Format) (_hf : f.Valid) (x : BitVec f.width)
    (h : f.isInf x = true) : f.isNaN x = false := by
  by_cases hn : f.isNaN x = true
  · have hi := h
    unfold Format.isInf at hi
    unfold Format.isNaN at hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi hn
    rcases hi with ⟨_, hm0⟩
    rcases hn with ⟨_, hmn⟩
    omega
  · exact Bool.eq_false_iff.mpr hn

private theorem isNaN_not_isZero (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isNaN x = true) : f.isZero x = false := by
  have := isZero_not_isNaN f hf x
  by_cases hz : f.isZero x = true
  · have := this hz
    rw [h] at this
    exact Bool.noConfusion this
  · exact Bool.eq_false_iff.mpr hz

private theorem isInf_not_isZero (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isInf x = true) : f.isZero x = false := by
  have := isZero_not_isInf f hf x
  by_cases hz : f.isZero x = true
  · have := this hz
    rw [h] at this
    exact Bool.noConfusion this
  · exact Bool.eq_false_iff.mpr hz

private theorem isNaN_not_isInf (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isNaN x = true) : f.isInf x = false := by
  have := isInf_not_isNaN f hf x
  by_cases hi : f.isInf x = true
  · have := this hi
    rw [h] at this
    exact Bool.noConfusion this
  · exact Bool.eq_false_iff.mpr hi

private theorem sNaN_false_of_nan_false (f : Format) (x : BitVec f.width)
    (h : f.isNaN x = false) : f.isSNaN x = false := by
  unfold Format.isSNaN
  simp [h]

private theorem finiteResult_eq_v6_all (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FMulV9.finiteResult f a b rm = FMulV6.finiteResult f a b rm := by
  by_cases hboth : FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true
  · exact both_subnormal_finiteResult_eq f hf hm a b ha hb hboth.1 hboth.2 rm
  · exact finiteResult_eq_v6 f hf hm a b ha hb hboth rm

private theorem finiteFlags_eq_v6_all (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (tm : TininessMode) :
    FMulV9.finiteFlags f a b rm tm = FMulV6.flags f a b rm tm := by
  by_cases hboth : FMulV9.isSubnormalA f a = true ∧
      FMulV9.isSubnormalB f b = true
  · exact both_subnormal_finiteFlags_eq f hf hm a b ha hb hboth.1 hboth.2 rm tm
  · exact finiteFlags_eq_v6 f hf hm a b ha hb hboth rm tm

private theorem finalOf_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) :
    FMulV9.finalOf f a b rm tm =
      (FMulV4.select f a b (FMulV3.specSign f a b) rm
          (FMulV6.finiteResult f a b rm),
        FMulV6.flags f a b rm tm) := by
  unfold FMulV9.finalOf FMulV4.select FMulV6.flags
  dsimp only
  by_cases hzA : f.isZero a = true
  · have hnA : f.isNaN a = false := isZero_not_isNaN f hf a hzA
    have hiA : f.isInf a = false := isZero_not_isInf f hf a hzA
    have hsA : f.isSNaN a = false := sNaN_false_of_nan_false f a hnA
    have hfinAf : f.isFiniteNonzeroB a = false := by
      simp [Format.isFiniteNonzeroB, hzA]
    by_cases hb : (f.isInf b || f.isNaN b) = true
    · rcases (Bool.or_eq_true ..).mp hb with hiB | hnB
      · have hnBf : f.isNaN b = false := isInf_not_isNaN f hf b hiB
        have hzBf : f.isZero b = false := isInf_not_isZero f hf b hiB
        have hsB : f.isSNaN b = false := sNaN_false_of_nan_false f b hnBf
        simp [Flags.zero, hzA, hnA, hiA, hsA, hiB, hnBf, hzBf, hsB, hfinAf]
      · have hiBf : f.isInf b = false := isNaN_not_isInf f hf b hnB
        have hzBf : f.isZero b = false := isNaN_not_isZero f hf b hnB
        simp [Flags.zero, hzA, hnA, hiA, hsA, hiBf, hnB, hzBf, hfinAf]
    · have hbF := Bool.eq_false_iff.mpr hb
      have hiBf : f.isInf b = false := (Bool.or_eq_false_iff.mp hbF).1
      have hnBf : f.isNaN b = false := (Bool.or_eq_false_iff.mp hbF).2
      have hsB : f.isSNaN b = false := sNaN_false_of_nan_false f b hnBf
      simp [Flags.zero, hzA, hnA, hiA, hsA, hiBf, hnBf, hsB, hfinAf]
  · have hzAf : f.isZero a = false := Bool.eq_false_iff.mpr hzA
    by_cases hiA : f.isInf a = true
    · have hnA : f.isNaN a = false := isInf_not_isNaN f hf a hiA
      have hsA : f.isSNaN a = false := sNaN_false_of_nan_false f a hnA
      have hfinAf : f.isFiniteNonzeroB a = false := by
        simp [Format.isFiniteNonzeroB, hzAf, hiA]
      by_cases hb : (f.isZero b || f.isNaN b) = true
      · rcases (Bool.or_eq_true ..).mp hb with hzB | hnB
        · have hiBf : f.isInf b = false := isZero_not_isInf f hf b hzB
          have hnBf : f.isNaN b = false := isZero_not_isNaN f hf b hzB
          have hsB : f.isSNaN b = false := sNaN_false_of_nan_false f b hnBf
          simp [Flags.zero, hzAf, hiA, hnA, hsA, hzB, hiBf, hnBf, hsB, hfinAf]
        · have hiBf : f.isInf b = false := isNaN_not_isInf f hf b hnB
          have hzBf : f.isZero b = false := isNaN_not_isZero f hf b hnB
          simp [Flags.zero, hzAf, hiA, hnA, hsA, hiBf, hnB, hzBf, hfinAf]
      · have hbF := Bool.eq_false_iff.mpr hb
        have hzBf : f.isZero b = false := (Bool.or_eq_false_iff.mp hbF).1
        have hnBf : f.isNaN b = false := (Bool.or_eq_false_iff.mp hbF).2
        have hsB : f.isSNaN b = false := sNaN_false_of_nan_false f b hnBf
        simp [Flags.zero, hzAf, hiA, hnA, hsA, hzBf, hnBf, hsB, hfinAf]
    · have hiAf : f.isInf a = false := Bool.eq_false_iff.mpr hiA
      by_cases hnA : f.isNaN a = true
      · have hfinAf : f.isFiniteNonzeroB a = false := by
          simp [Format.isFiniteNonzeroB, hzAf, hiAf, hnA]
        simp [Flags.zero, hzAf, hiAf, hnA, hfinAf]
      · have hnAf : f.isNaN a = false := Bool.eq_false_iff.mpr hnA
        have hsA : f.isSNaN a = false := sNaN_false_of_nan_false f a hnAf
        by_cases hzB : f.isZero b = true
        · have hiBf : f.isInf b = false := isZero_not_isInf f hf b hzB
          have hnBf : f.isNaN b = false := isZero_not_isNaN f hf b hzB
          have hsB : f.isSNaN b = false := sNaN_false_of_nan_false f b hnBf
          have hfinBf : f.isFiniteNonzeroB b = false := by
            simp [Format.isFiniteNonzeroB, hzB]
          simp [Flags.zero, hzAf, hiAf, hnAf, hsA, hzB, hiBf, hnBf, hsB, hfinBf]
        · have hzBf : f.isZero b = false := Bool.eq_false_iff.mpr hzB
          by_cases hiB : f.isInf b = true
          · have hnBf : f.isNaN b = false := isInf_not_isNaN f hf b hiB
            have hsB : f.isSNaN b = false := sNaN_false_of_nan_false f b hnBf
            have hfinBf : f.isFiniteNonzeroB b = false := by
              simp [Format.isFiniteNonzeroB, hiB]
            simp [Flags.zero, hzAf, hiAf, hnAf, hsA, hzBf, hiB, hnBf, hsB, hfinBf]
          · have hiBf : f.isInf b = false := Bool.eq_false_iff.mpr hiB
            by_cases hnB : f.isNaN b = true
            · have hfinBf : f.isFiniteNonzeroB b = false := by
                simp [Format.isFiniteNonzeroB, hnB]
              simp [Flags.zero, hzAf, hiAf, hnAf, hsA, hzBf, hiBf, hnB, hfinBf]
            · have hnBf : f.isNaN b = false := Bool.eq_false_iff.mpr hnB
              have hfinA : f.isFiniteNonzeroB a = true := by
                simp [Format.isFiniteNonzeroB, hzAf, hiAf, hnAf]
              have hfinB : f.isFiniteNonzeroB b = true := by
                simp [Format.isFiniteNonzeroB, hzBf, hiBf, hnBf]
              have hfa : f.isFiniteNonzero a :=
                (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
              have hfb : f.isFiniteNonzero b :=
                (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
              have hfr := finiteResult_eq_v6_all f hf hm a b hfa hfb rm
              have hff := finiteFlags_eq_v6_all f hf hm a b hfa hfb rm tm
              have hsB : f.isSNaN b = false := sNaN_false_of_nan_false f b hnBf
              simp [hzAf, hiAf, hnAf, hsA, hzBf, hiBf, hnBf, hsB,
                hfinA, hfinB, hfr, hff, FMulV6.flags]

private theorem FMulV9_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FMulV9 f a b rm tm = FMulV6 f a b rm tm := by
  unfold FMulV9 FMulV6
  rw [finalOf_eq_v6 f hf hm a b rm tm]

theorem FMulV9_correct : FMulV9_correct_statement := by
  intro f hf hm a b rm tm
  rw [FMulV9_eq_v6 f hf hm a b rm tm]
  exact FMulV6_correct f hf hm a b rm tm

end Fpu
