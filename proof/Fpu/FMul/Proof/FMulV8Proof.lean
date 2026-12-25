import Fpu.FMul.Impl.FMulV8
import Fpu.FMul.Spec.FMulV8Spec
import Fpu.FMul.Impl.FMulV6
import Fpu.FMul.Spec.FMulV6Spec
import Fpu.FMul.Proof.FMulV6Proof
import Fpu.FMul.Proof.FMulV3Proof
import Fpu.FMul.Proof.FMulV4Proof
import Fpu.FMul.Proof.FMulV5Proof
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 20000000

namespace Fpu

private theorem pow_eBits_eq_two_bias_add_two_local (f : Format) (hf : f.Valid) :
    2 ^ f.eBits = 2 * f.bias + 2 := by
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have h := pow_two_eq_two_mul_pred f.eBits he1
  have hb := Nat.one_le_two_pow (n := f.eBits - 1)
  unfold Format.bias
  omega

private theorem bias_add_one_eq_pow (f : Format) (_hf : f.Valid) :
    f.bias + 1 = 2 ^ (f.eBits - 1) := by
  unfold Format.bias
  have hb := Nat.one_le_two_pow (n := f.eBits - 1)
  omega

private theorem pow_two_intCast_mul_nat_local (w : Nat) (hw : 1 ≤ w) :
    ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
  have h := pow_two_eq_two_mul_pred w hw
  rw [h]
  simp [Int.natCast_mul]

private theorem toInt_ofNat_small_local {w d : Nat} (hw : 2 ≤ w)
    (hd : d < 2 ^ (w - 1)) :
    (BitVec.ofNat w d).toInt = (d : Int) := by
  rw [BitVec.toInt_ofNat']
  have hpow := pow_two_intCast_mul_nat_local w (by omega : 1 ≤ w)
  have hd' : (d : Int) < ((2 ^ (w - 1) : Nat) : Int) := by
    exact_mod_cast hd
  have hd0 : (0 : Int) ≤ d := by exact_mod_cast Nat.zero_le d
  apply Int.bmod_eq_of_le_mul_two
  · rw [hpow]
    omega
  · rw [hpow]
    omega

private theorem toInt_add_of_range_local {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat_local w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat_local w hw
    rw [hpow]
    omega

private theorem eMin_eq_local (f : Format) : f.eMin = 1 - (f.bias : Int) := rfl

private theorem toInt_ofInt_of_range_local {w : Nat} (hw : 1 ≤ w) (x : Int)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x)
    (hhi : x < ((2 ^ (w - 1) : Nat) : Int)) :
    (BitVec.ofInt w x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat_local w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat_local w hw
    rw [hpow]
    omega

private theorem toInt_sub_of_range_local {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt - y.toInt)
    (hhi : x.toInt - y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat_local w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat_local w hw
    rw [hpow]
    omega

private theorem toNat_of_toInt_nonneg_lt_local {w : Nat} (x : BitVec w)
    (h0 : 0 ≤ x.toInt) (hlt : x.toInt < ((2 ^ w : Nat) : Int)) :
    x.toNat = x.toInt.toNat := by
  rw [bitvec_toNat_eq_mod_toInt x]
  have hmod : x.toInt % ((2 ^ w : Nat) : Int) = x.toInt :=
    Int.emod_eq_of_lt h0 hlt
  rw [hmod]

private theorem expUnbiasedOf_toInt_subnormal (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hsub : FMulV3.isSubnormalField f e m = true) :
    (FMulV3.expUnbiasedOf f e m).toInt = f.eMin := by
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have hb := bias_add_one_eq_pow f hf
  have hbI : ((2 ^ (f.eBits - 1) : Nat) : Int) = (f.bias : Int) + 1 := by
    exact_mod_cast hb.symm
  have hbpos : (0 : Int) < (f.bias : Int) := by
    have hge : 2 ≤ (2 ^ (f.eBits - 1) : Nat) := by
      by_cases h : f.eBits - 1 = 1
      · simp [h]
      · exact pow_two_ge_two (f.eBits - 1) (by omega)
    have hgeI : (2 : Int) ≤ ((2 ^ (f.eBits - 1) : Nat) : Int) := by
      exact_mod_cast hge
    rw [hbI] at hgeI
    omega
  have hlo : -((2 ^ (f.eBits - 1) : Nat) : Int) ≤ f.eMin := by
    rw [eMin_eq_local, hbI]
    omega
  have hhi : f.eMin < ((2 ^ (f.eBits - 1) : Nat) : Int) := by
    rw [eMin_eq_local, hbI]
    omega
  unfold FMulV3.expUnbiasedOf
  simp only [hsub, ite_true]
  exact toInt_ofInt_of_range_local (w := f.eBits) he1 f.eMin hlo hhi

private theorem normal_exp_bounds (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x)
    (hnot : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false) :
    1 ≤ (f.expField x).toNat ∧ (f.expField x).toNat ≤ 2 ^ f.eBits - 2 := by
  have hx1 := hx.1
  have hx2 := hx.2
  unfold FMulV3.isSubnormalField at hnot
  unfold Format.isFiniteNonzero at hx1 hx2
  have hexp_ne_all : (f.expField x).toNat ≠ 2 ^ f.eBits - 1 := hx1
  have hexp_ne_zero : (f.expField x).toNat ≠ 0 := by
    by_cases h0 : (f.expField x).toNat = 0
    · have hman : (f.manField x).toNat ≠ 0 := by
        cases hx2 with
        | inl hne => exact absurd h0 hne
        | inr hm => exact hm
      have hsubtrue : (decide ((f.expField x).toNat = 0) &&
          decide ((f.manField x).toNat ≠ 0)) = true := by
        simp [h0, hman]
      rw [hsubtrue] at hnot
      exact Bool.noConfusion hnot
    · exact h0
  have hlemax : (f.expField x).toNat < 2 ^ f.eBits - 1 := by
    have hlt : (f.expField x).toNat < 2 ^ f.eBits := expField_toNat_lt f x
    omega
  omega

private theorem expUnbiasedOf_toInt_normal (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hnot : FMulV3.isSubnormalField f e m = false)
    (he1 : 1 ≤ e.toNat) (he2 : e.toNat ≤ 2 ^ f.eBits - 2) :
    (FMulV3.expUnbiasedOf f e m).toInt = (e.toNat : Int) - (f.bias : Int) := by
  unfold FMulV3.expUnbiasedOf
  simp only [hnot, Bool.false_eq_true, ite_false]
  exact expActual_toInt f hf e he1 he2

private theorem expUnbiasedOf_toInt (f : Format) (hf : f.Valid)
    (_hmb : f.mBits < f.bias) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)).toInt =
      if FMulV3.isSubnormalField f (f.expField x) (f.manField x) then
        f.eMin
      else
        (f.expField x).toNat - (f.bias : Int) := by
  by_cases hsub : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = true
  · rw [ite_eq_left hsub]
    exact expUnbiasedOf_toInt_subnormal f hf _ _ hsub
  · have hnot : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false :=
      Bool.eq_false_iff.mpr hsub
    rw [ite_eq_right (by simp [hnot])]
    have hb := normal_exp_bounds f x hx hnot
    exact expUnbiasedOf_toInt_normal f hf _ _ hnot hb.1 hb.2

private theorem expUnbiasedOf_toInt_bounds (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    f.eMin ≤ (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)).toInt ∧
      (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)).toInt ≤
        (f.bias : Int) := by
  by_cases hsub : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = true
  · rw [expUnbiasedOf_toInt_subnormal f hf _ _ hsub]
    constructor
    · omega
    · have hb1 : 1 ≤ f.bias := by
        have hm1 := hf.2
        omega
      have hbI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
      rw [eMin_eq_local]
      omega
  · have hnot : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false :=
      Bool.eq_false_iff.mpr hsub
    have hb := normal_exp_bounds f x hx hnot
    have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
    rw [expUnbiasedOf_toInt_normal f hf _ _ hnot hb.1 hb.2]
    constructor
    · rw [eMin_eq_local]
      omega
    · omega

/-! ### Basic facts for finite nonzero operands -/

private theorem isZero_false_of_finiteNonzero (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) : f.isZero x = false := by
  have hb := (Format.isFiniteNonzeroB_eq_true_iff f x).mpr hx
  unfold Format.isFiniteNonzeroB at hb
  by_cases hz : f.isZero x = true
  · simp [hz] at hb
  · exact Bool.eq_false_iff.mpr hz

private theorem subnormal_iff_exp_zero (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    FMulV3.isSubnormalField f (f.expField x) (f.manField x) = true ↔
      (f.expField x).toNat = 0 := by
  constructor
  · intro h
    have h' := h
    unfold FMulV3.isSubnormalField at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1
  · intro he
    have hm : (f.manField x).toNat ≠ 0 := by
      rcases hx.2 with h | h
      · exact absurd he h
      · exact h
    unfold FMulV3.isSubnormalField
    simp [he, hm]

private theorem manAActual_eq_v6 (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    FMulV8.manAActualOf f x = FMulV6.manAActualOf f x := by
  unfold FMulV8.manAActualOf FMulV6.manAActualOf
  by_cases he : (f.expField x).toNat = 0
  · have hsub : FMulV6.isSubnormalA f x = true :=
      (subnormal_iff_exp_zero f x hx).mpr he
    simp [he, hsub]
  · have hsub : FMulV6.isSubnormalA f x = false :=
      Bool.eq_false_iff.mpr (fun h => he ((subnormal_iff_exp_zero f x hx).mp h))
    simp [he, hsub]

private theorem manBActual_eq_v6 (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    FMulV8.manBActualOf f x = FMulV6.manBActualOf f x := by
  unfold FMulV8.manBActualOf FMulV6.manBActualOf
  by_cases he : (f.expField x).toNat = 0
  · have hsub : FMulV6.isSubnormalB f x = true :=
      (subnormal_iff_exp_zero f x hx).mpr he
    simp [he, hsub]
  · have hsub : FMulV6.isSubnormalB f x = false :=
      Bool.eq_false_iff.mpr (fun h => he ((subnormal_iff_exp_zero f x hx).mp h))
    simp [he, hsub]

private theorem mul_eq_v6 (f : Format) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV8.mulOf f a b = FMulV6.mulOf f a b := by
  unfold FMulV8.mulOf FMulV6.mulOf FMulV3.mulOf
  rw [manAActual_eq_v6 f a ha, manBActual_eq_v6 f b hb]

private theorem pow_eBits_int (f : Format) (hf : f.Valid) :
    ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
  exact_mod_cast pow_eBits_eq_two_bias_add_two_local f hf

private theorem pow_eBits_add_one_int (f : Format) (hf : f.Valid) :
    ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
  have hN : 2 ^ (f.eBits + 1) = 4 * f.bias + 4 := by
    rw [Nat.pow_succ]
    have h := pow_eBits_eq_two_bias_add_two_local f hf
    rw [h]
    omega
  exact_mod_cast hN

private theorem expABiased_toNat_cast (f : Format) (hf : f.Valid)
    (_hmb : f.mBits < f.bias) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    ((FMulV8.expABiasedOf f x).toNat : Int) =
      (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)).toInt +
        (f.bias : Int) := by
  unfold FMulV8.expABiasedOf
  by_cases he : (f.expField x).toNat = 0
  · have hsub : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = true :=
      (subnormal_iff_exp_zero f x hx).mpr he
    have hu := expUnbiasedOf_toInt_subnormal f hf _ _ hsub
    have h1 : (BitVec.ofNat f.eBits 1).toNat = 1 := by
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      have h2 := pow_two_ge_two f.eBits hf.1
      omega
    simp only [he, ite_true]
    rw [h1, hu, eMin_eq_local]
    omega
  · have hnot : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false := by
      unfold FMulV3.isSubnormalField
      simp [he]
    have hb := normal_exp_bounds f x hx hnot
    have hu := expUnbiasedOf_toInt_normal f hf _ _ hnot hb.1 hb.2
    simp only [he, ite_false]
    rw [hu]
    omega

private theorem expABiased_toNat_bounds (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    1 ≤ (FMulV8.expABiasedOf f x).toNat ∧
      (FMulV8.expABiasedOf f x).toNat ≤ 2 * f.bias := by
  have hcast := expABiased_toNat_cast f hf hmb x hx
  have hu := expUnbiasedOf_toInt_bounds f hf hmb x hx
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  constructor
  · have : (1 : Int) ≤ ((FMulV8.expABiasedOf f x).toNat : Int) := by
      have hlo := hu.1
      rw [eMin_eq_local] at hlo
      have hup : (1 : Int) ≤
          (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)).toInt +
            (f.bias : Int) := by
        omega
      rw [hcast]
      exact hup
    exact_mod_cast this
  · have : ((FMulV8.expABiasedOf f x).toNat : Int) ≤ (2 * f.bias : Nat) := by
      have h : ((2 * f.bias : Nat) : Int) = 2 * (f.bias : Int) := by push_cast; rfl
      have hhi := hu.2
      rw [hcast, h]
      omega
    exact_mod_cast this

private theorem ofNat_eBits_add_two_bias_toInt (f : Format) (hf : f.Valid) :
    (BitVec.ofNat (f.eBits + 2) f.bias).toInt = (f.bias : Int) := by
  apply toInt_ofNat_small_local (w := f.eBits + 2)
  · omega
  · have hpow := pow_eBits_eq_two_bias_add_two_local f hf
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, Nat.pow_succ, hpow]
    omega

private theorem expABiased_ext_eq (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    BitVec.zeroExtend (f.eBits + 2) (FMulV8.expABiasedOf f x) =
      BitVec.signExtend (f.eBits + 2)
          (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x))
        + BitVec.ofNat (f.eBits + 2) f.bias := by
  let u := FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)
  have hw : 1 ≤ f.eBits + 2 := by omega
  have hpow := pow_eBits_add_one_int f hf
  have hb_nonneg : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hL : (BitVec.zeroExtend (f.eBits + 2) (FMulV8.expABiasedOf f x)).toInt =
      (FMulV8.expABiasedOf f x).toNat :=
    zeroExtend_toInt_of_lt (w := f.eBits) (v := f.eBits + 2)
      (by omega : f.eBits < f.eBits + 2) (FMulV8.expABiasedOf f x)
  have hS := toInt_signExtend_of_le (w := f.eBits) (v := f.eBits + 2)
    (Nat.le_trans (by decide : 1 ≤ 2) hf.1) (Nat.le_add_right f.eBits 2) u
  have hB := ofNat_eBits_add_two_bias_toInt f hf
  have hcast : ((FMulV8.expABiasedOf f x).toNat : Int) =
      u.toInt + (f.bias : Int) := expABiased_toNat_cast f hf hmb x hx
  have hu : f.eMin ≤ u.toInt ∧ u.toInt ≤ (f.bias : Int) :=
    expUnbiasedOf_toInt_bounds f hf hmb x hx
  have hsumlo :
      -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
        (BitVec.signExtend (f.eBits + 2) u).toInt +
          (BitVec.ofNat (f.eBits + 2) f.bias).toInt := by
    rw [hS]
    rw [hB]
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow]
    have h := hu.1
    rw [eMin_eq_local] at h
    calc
      -(4 * (f.bias : Int) + 4) ≤ 1 := by omega
      _ ≤ u.toInt + (f.bias : Int) := by omega
  have hsumhi :
      (BitVec.signExtend (f.eBits + 2) u).toInt +
          (BitVec.ofNat (f.eBits + 2) f.bias).toInt <
        ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
    rw [hS]
    rw [hB]
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow]
    omega
  apply BitVec.eq_of_toInt_eq
  rw [toInt_add_of_range_local hw _ _ hsumlo hsumhi, hS, hB, hL]
  exact hcast

private theorem v6_expMulOf_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV6.expMulOf f a b).toInt =
      (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt +
        (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt := by
  let uA := FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)
  let uB := FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)
  let x := BitVec.signExtend (f.eBits + 1) uA
  let y := BitVec.signExtend (f.eBits + 1) uB
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have hw : 1 ≤ f.eBits + 1 := by omega
  have hx : x.toInt = uA.toInt := by
    dsimp [x]
    exact toInt_signExtend_of_le he1 (by omega) uA
  have hy : y.toInt = uB.toInt := by
    dsimp [y]
    exact toInt_signExtend_of_le he1 (by omega) uB
  have hAb : f.eMin ≤ uA.toInt ∧ uA.toInt ≤ (f.bias : Int) :=
    expUnbiasedOf_toInt_bounds f hf hmb a ha
  have hBb : f.eMin ≤ uB.toInt ∧ uB.toInt ≤ (f.bias : Int) :=
    expUnbiasedOf_toInt_bounds f hf hmb b hb
  have hpow := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpow
  have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤ x.toInt + y.toInt := by
    rw [hx, hy]
    have h := hAb.1
    have h' := hBb.1
    rw [eMin_eq_local] at h h'
    rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
    omega
  have hhi : x.toInt + y.toInt < ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
    rw [hx, hy]
    have h := hAb.2
    have h' := hBb.2
    rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
    omega
  unfold FMulV6.expMulOf
  change (x + y).toInt = uA.toInt + uB.toInt
  rw [toInt_add_of_range_local hw x y hlo hhi, hx, hy]

private theorem expMul_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV8.expMulOf f a b =
      BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)
        + BitVec.ofNat (f.eBits + 2) f.bias := by
  let E := f.eBits + 2
  let uA := FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)
  let uB := FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)
  let xA := BitVec.zeroExtend E (FMulV8.expABiasedOf f a)
  let xB := BitVec.zeroExtend E (FMulV8.expABiasedOf f b)
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have huA : f.eMin ≤ uA.toInt ∧ uA.toInt ≤ (f.bias : Int) :=
    expUnbiasedOf_toInt_bounds f hf hmb a ha
  have huB : f.eMin ≤ uB.toInt ∧ uB.toInt ≤ (f.bias : Int) :=
    expUnbiasedOf_toInt_bounds f hf hmb b hb
  have hAcast : ((FMulV8.expABiasedOf f a).toNat : Int) =
      uA.toInt + (f.bias : Int) := expABiased_toNat_cast f hf hmb a ha
  have hBcast : ((FMulV8.expABiasedOf f b).toNat : Int) =
      uB.toInt + (f.bias : Int) := expABiased_toNat_cast f hf hmb b hb
  have hxA : xA.toInt = uA.toInt + (f.bias : Int) := by
    have hz := zeroExtend_toInt_of_lt (w := f.eBits) (v := E)
      (by dsimp [E]; omega) (FMulV8.expABiasedOf f a)
    dsimp [xA]
    rw [hz]
    exact hAcast
  have hxB : xB.toInt = uB.toInt + (f.bias : Int) := by
    have hz := zeroExtend_toInt_of_lt (w := f.eBits) (v := E)
      (by dsimp [E]; omega) (FMulV8.expABiasedOf f b)
    dsimp [xB]
    rw [hz]
    exact hBcast
  have hBto : (BitVec.ofNat E f.bias).toInt = (f.bias : Int) :=
    ofNat_eBits_add_two_bias_toInt f hf
  have hsumlo : -((2 ^ (E - 1) : Nat) : Int) ≤ xA.toInt + xB.toInt := by
    rw [hxA, hxB, hhalf]
    have h := huA.1
    have h' := huB.1
    rw [eMin_eq_local] at h h'
    omega
  have hsumhi : xA.toInt + xB.toInt < ((2 ^ (E - 1) : Nat) : Int) := by
    rw [hxA, hxB, hhalf]
    have h := huA.2
    have h' := huB.2
    omega
  have hsumTo : (xA + xB).toInt = xA.toInt + xB.toInt :=
    toInt_add_of_range_local hwE xA xB hsumlo hsumhi
  have hsublo : -((2 ^ (E - 1) : Nat) : Int) ≤
      (xA + xB).toInt - (BitVec.ofNat E f.bias).toInt := by
    rw [hsumTo, hBto, hhalf, hxA, hxB]
    have h := huA.1
    have h' := huB.1
    rw [eMin_eq_local] at h h'
    omega
  have hsubhi : (xA + xB).toInt - (BitVec.ofNat E f.bias).toInt <
      ((2 ^ (E - 1) : Nat) : Int) := by
    rw [hsumTo, hBto, hhalf, hxA, hxB]
    have h := huA.2
    have h' := huB.2
    omega
  have hsubTo : ((xA + xB) - BitVec.ofNat E f.bias).toInt =
      (xA + xB).toInt - (BitVec.ofNat E f.bias).toInt :=
    toInt_sub_of_range_local hwE (xA + xB) (BitVec.ofNat E f.bias) hsublo hsubhi
  have hL : (FMulV8.expMulOf f a b).toInt =
      (xA + xB).toInt - (BitVec.ofNat E f.bias).toInt := by
    unfold FMulV8.expMulOf
    change ((xA + xB) - BitVec.ofNat E f.bias).toInt = _
    exact hsubTo
  have hV6int : (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt =
      uA.toInt + uB.toInt := by
    have h1 := toInt_signExtend_of_le (w := f.eBits + 1) (v := E)
      (by omega) (by dsimp [E]; omega) (FMulV6.expMulOf f a b)
    rw [h1]
    exact v6_expMulOf_toInt f hf hmb a b ha hb
  have haddlo : -((2 ^ (E - 1) : Nat) : Int) ≤
      (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt +
        (BitVec.ofNat E f.bias).toInt := by
    rw [hV6int, hBto, hhalf]
    have h := huA.1
    have h' := huB.1
    rw [eMin_eq_local] at h h'
    omega
  have haddhi : (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt +
        (BitVec.ofNat E f.bias).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
    rw [hV6int, hBto, hhalf]
    have h := huA.2
    have h' := huB.2
    omega
  have hR : (BitVec.signExtend E (FMulV6.expMulOf f a b)
        + BitVec.ofNat E f.bias).toInt =
      (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt +
        (BitVec.ofNat E f.bias).toInt :=
    toInt_add_of_range_local hwE _ _ haddlo haddhi
  apply BitVec.eq_of_toInt_eq
  rw [hL, hR, hsumTo, hV6int, hBto, hxA, hxB]
  omega

private theorem mulLeftShifted_eq_v6 (f : Format) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV8.mulLeftShiftedOf f a b = FMulV6.mulLeftShiftedOf f a b := by
  unfold FMulV8.mulLeftShiftedOf FMulV6.mulLeftShiftedOf
  rw [mul_eq_v6 f a b ha hb]
  rfl

private theorem extractLsb_shift1 (f : Format) (m : BitVec (2 * f.mBits + 2)) :
    (m.extractLsb' 1 (2 * f.mBits + 1)).extractLsb' f.mBits f.mBits =
      m.extractLsb' (f.mBits + 1) f.mBits := by
  ext i hi
  have hlt : f.mBits + i < 2 * f.mBits + 1 := by omega
  have hone : 1 + (f.mBits + i) = f.mBits + 1 + i := by omega
  simp [hlt, hone]

private theorem extractLsb_shift0 (f : Format) (m : BitVec (2 * f.mBits + 2)) :
    (m.extractLsb' 0 (2 * f.mBits + 1)).extractLsb' f.mBits f.mBits =
      m.extractLsb' f.mBits f.mBits := by
  ext i hi
  have hlt : f.mBits + i < 2 * f.mBits + 1 := by omega
  simp [hlt]

private theorem v8_resMan_eq_v2 (f : Format) (m : BitVec (2 * f.mBits + 2)) :
    (if m.getLsbD (2 * f.mBits + 1) then
        m.extractLsb' (f.mBits + 1) f.mBits
      else m.extractLsb' f.mBits f.mBits) = FMulV2.resManOf f m := by
  unfold FMulV2.resManOf FMulV1.resMan FMulV1.mulAdj
  by_cases hc : m.getLsbD (2 * f.mBits + 1) = true
  · simp [hc, extractLsb_shift1]
  · have hcf : m.getLsbD (2 * f.mBits + 1) = false := Bool.eq_false_iff.mpr hc
    have hidx : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
    have hcf' : m[2 * f.mBits + 1] = false := by
      rw [← BitVec.getLsbD_eq_getElem hidx]
      exact hcf
    simp [hcf', extractLsb_shift0]

private theorem step3_mul_fields_eq (f : Format) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV8.step3Of f a b).resMan = (FMulV6.step3Of f a b).resMan ∧
    (FMulV8.step3Of f a b).roundBit = (FMulV6.step3Of f a b).roundBit ∧
    (FMulV8.step3Of f a b).stickyBit = (FMulV6.step3Of f a b).stickyBit := by
  have hL := mulLeftShifted_eq_v6 f a b ha hb
  simp only [FMulV8.step3Of, FMulV6.step3Of]
  rw [hL]
  rw [v8_resMan_eq_v2]
  constructor
  · rfl
  · constructor <;> rfl

private theorem manLeftShift_le_v6 (f : Format) (a b : BitVec f.width) :
    FMulV6.manLeftShiftOf f a b ≤ f.mBits := by
  unfold FMulV6.manLeftShiftOf FMulV3.manLeftShiftOf
  split <;> split <;> omega

private theorem ofNat_shift_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (s : Nat) (hs : s ≤ f.mBits) :
    (BitVec.ofNat (f.eBits + 2) s).toInt = (s : Int) := by
  apply toInt_ofNat_small_local (w := f.eBits + 2)
  · omega
  · have hpow := pow_eBits_eq_two_bias_add_two_local f hf
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, Nat.pow_succ, hpow]
    omega

private theorem expAdjusted_rel (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV8.expMulAfterLeftShiftOf f a b =
      FMulV6.expMulAfterLeftShiftOf f a b + BitVec.ofNat (f.eBits + 2) f.bias := by
  let E := f.eBits + 2
  let uA := FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)
  let uB := FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have huA : f.eMin ≤ uA.toInt ∧ uA.toInt ≤ (f.bias : Int) :=
    expUnbiasedOf_toInt_bounds f hf hmb a ha
  have huB : f.eMin ≤ uB.toInt ∧ uB.toInt ≤ (f.bias : Int) :=
    expUnbiasedOf_toInt_bounds f hf hmb b hb
  have huAlo : 1 - (f.bias : Int) ≤ uA.toInt := by
    have h := huA.1
    rw [eMin_eq_local] at h
    exact h
  have huBlo : 1 - (f.bias : Int) ≤ uB.toInt := by
    have h := huB.1
    rw [eMin_eq_local] at h
    exact h
  have huAhi : uA.toInt ≤ (f.bias : Int) := huA.2
  have huBhi : uB.toInt ≤ (f.bias : Int) := huB.2
  have hsle : FMulV6.manLeftShiftOf f a b ≤ f.mBits := manLeftShift_le_v6 f a b
  have hsleI : ((FMulV6.manLeftShiftOf f a b : Nat) : Int) ≤ (f.mBits : Int) := by
    exact_mod_cast hsle
  have hV6ext : (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt =
      uA.toInt + uB.toInt := by
    have h1 := toInt_signExtend_of_le (w := f.eBits + 1) (v := E)
      (by omega) (by dsimp [E]; omega) (FMulV6.expMulOf f a b)
    rw [h1]
    exact v6_expMulOf_toInt f hf hmb a b ha hb
  have hV8exp : (FMulV8.expMulOf f a b).toInt =
      uA.toInt + uB.toInt + (f.bias : Int) := by
    have hEq := expMul_eq_v6 f hf hmb a b ha hb
    have hBto := ofNat_eBits_add_two_bias_toInt f hf
    have hsumlo : -((2 ^ (E - 1) : Nat) : Int) ≤
        (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt +
          (BitVec.ofNat E f.bias).toInt := by
      rw [hV6ext, hBto, hhalf]
      omega
    have hsumhi : (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt +
          (BitVec.ofNat E f.bias).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
      rw [hV6ext, hBto, hhalf]
      omega
    have hto := congrArg BitVec.toInt hEq
    rw [toInt_add_of_range_local hwE _ _ hsumlo hsumhi] at hto
    rw [hto, hV6ext, hBto]
  have hshift8 : FMulV8.manLeftShiftOf f a b = FMulV6.manLeftShiftOf f a b := rfl
  have hcond8 : (FMulV8.isSubnormalA f a || FMulV8.isSubnormalB f b) =
      (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) := rfl
  by_cases hsub : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true
  · have hsub8 : (FMulV8.isSubnormalA f a || FMulV8.isSubnormalB f b) = true :=
      hcond8.trans hsub
    unfold FMulV8.expMulAfterLeftShiftOf FMulV6.expMulAfterLeftShiftOf
    simp only [hsub, hsub8, hshift8, ite_true]
    have hsTo : (BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt =
        ((FMulV6.manLeftShiftOf f a b : Nat) : Int) :=
      ofNat_shift_toInt f hf hmb (FMulV6.manLeftShiftOf f a b) hsle
    have hBto := ofNat_eBits_add_two_bias_toInt f hf
    have hLlo : -((2 ^ (E - 1) : Nat) : Int) ≤
        (FMulV8.expMulOf f a b).toInt -
          (BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt := by
      rw [hV8exp, hsTo, hhalf]
      omega
    have hLhi : (FMulV8.expMulOf f a b).toInt -
          (BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt <
        ((2 ^ (E - 1) : Nat) : Int) := by
      rw [hV8exp, hsTo, hhalf]
      omega
    have hLto : (FMulV8.expMulOf f a b
          - BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt =
        (uA.toInt + uB.toInt + (f.bias : Int)) -
          ((FMulV6.manLeftShiftOf f a b : Nat) : Int) := by
      rw [toInt_sub_of_range_local hwE _ _ hLlo hLhi, hV8exp, hsTo]
    have hIlo : -((2 ^ (E - 1) : Nat) : Int) ≤
        (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt -
          (BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt := by
      rw [hV6ext, hsTo, hhalf]
      omega
    have hIhi : (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt -
          (BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt <
          ((2 ^ (E - 1) : Nat) : Int) := by
      rw [hV6ext, hsTo, hhalf]
      omega
    have hIto : (BitVec.signExtend E (FMulV6.expMulOf f a b)
          - BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt =
        (uA.toInt + uB.toInt) -
          ((FMulV6.manLeftShiftOf f a b : Nat) : Int) := by
      rw [toInt_sub_of_range_local hwE _ _ hIlo hIhi, hV6ext, hsTo]
    have hOlo : -((2 ^ (E - 1) : Nat) : Int) ≤
        (BitVec.signExtend E (FMulV6.expMulOf f a b)
            - BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt +
          (BitVec.ofNat E f.bias).toInt := by
      rw [hIto, hBto, hhalf]
      omega
    have hOhi : (BitVec.signExtend E (FMulV6.expMulOf f a b)
            - BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt +
          (BitVec.ofNat E f.bias).toInt <
        ((2 ^ (E - 1) : Nat) : Int) := by
      rw [hIto, hBto, hhalf]
      omega
    have hOto : ((BitVec.signExtend E (FMulV6.expMulOf f a b)
            - BitVec.ofNat E (FMulV6.manLeftShiftOf f a b))
            + BitVec.ofNat E f.bias).toInt =
        ((uA.toInt + uB.toInt) -
          ((FMulV6.manLeftShiftOf f a b : Nat) : Int)) + (f.bias : Int) := by
      rw [toInt_add_of_range_local hwE _ _ hOlo hOhi, hIto, hBto]
    apply BitVec.eq_of_toInt_eq
    rw [hLto, hOto]
    omega
  · have hsubf : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false :=
      Bool.eq_false_iff.mpr hsub
    have hsubf8 : (FMulV8.isSubnormalA f a || FMulV8.isSubnormalB f b) = false :=
      hcond8.trans hsubf
    unfold FMulV8.expMulAfterLeftShiftOf FMulV6.expMulAfterLeftShiftOf
    simp only [hsubf, hsubf8, hshift8, Bool.false_eq_true, ite_false]
    exact expMul_eq_v6 f hf hmb a b ha hb

private theorem carry_eq_v6 (f : Format) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV8.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) =
      (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) := by
  rw [mulLeftShifted_eq_v6 f a b ha hb]

private theorem expMulAdj_rel (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV8.step3Of f a b).expMulAdj =
      (FMulV6.step3Of f a b).expMulAdj + BitVec.ofNat (f.eBits + 2) f.bias := by
  let E := f.eBits + 2
  have hL := mulLeftShifted_eq_v6 f a b ha hb
  have hExp := expAdjusted_rel f hf hmb a b ha hb
  have hC := carry_eq_v6 f a b ha hb
  unfold FMulV8.step3Of FMulV6.step3Of
  simp only [hL, hExp]
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    ac_rfl
  · have hcf : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]

private theorem v6_expMul_signExtend_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)).toInt =
      (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt +
        (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt := by
  have h1 := toInt_signExtend_of_le (w := f.eBits + 1) (v := f.eBits + 2)
    (by omega) (by omega) (FMulV6.expMulOf f a b)
  rw [h1]
  exact v6_expMulOf_toInt f hf hmb a b ha hb

private theorem v6_expAdjusted_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV6.expMulAfterLeftShiftOf f a b).toInt =
      (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt +
        (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt -
        (if (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) then
          ((FMulV6.manLeftShiftOf f a b : Nat) : Int) else 0) := by
  let E := f.eBits + 2
  let uA := FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)
  let uB := FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have huA : f.eMin ≤ uA.toInt ∧ uA.toInt ≤ (f.bias : Int) :=
    expUnbiasedOf_toInt_bounds f hf hmb a ha
  have huB : f.eMin ≤ uB.toInt ∧ uB.toInt ≤ (f.bias : Int) :=
    expUnbiasedOf_toInt_bounds f hf hmb b hb
  have huAlo : 1 - (f.bias : Int) ≤ uA.toInt := by
    have h := huA.1
    rw [eMin_eq_local] at h
    exact h
  have huBlo : 1 - (f.bias : Int) ≤ uB.toInt := by
    have h := huB.1
    rw [eMin_eq_local] at h
    exact h
  have huAhi : uA.toInt ≤ (f.bias : Int) := huA.2
  have huBhi : uB.toInt ≤ (f.bias : Int) := huB.2
  have hsle : FMulV6.manLeftShiftOf f a b ≤ f.mBits := manLeftShift_le_v6 f a b
  have hsleI : ((FMulV6.manLeftShiftOf f a b : Nat) : Int) ≤ (f.mBits : Int) := by
    exact_mod_cast hsle
  have hExt : (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt =
      uA.toInt + uB.toInt := by
    have h := v6_expMul_signExtend_toInt f hf hmb a b ha hb
    simpa [E, uA, uB] using h
  by_cases hsub : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true
  · unfold FMulV6.expMulAfterLeftShiftOf
    simp only [hsub, ite_true]
    have hsTo : (BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt =
        ((FMulV6.manLeftShiftOf f a b : Nat) : Int) :=
      ofNat_shift_toInt f hf hmb (FMulV6.manLeftShiftOf f a b) hsle
    have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
        (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt -
          (BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt := by
      rw [hExt, hsTo, hhalf]
      omega
    have hhi : (BitVec.signExtend E (FMulV6.expMulOf f a b)).toInt -
          (BitVec.ofNat E (FMulV6.manLeftShiftOf f a b)).toInt <
        ((2 ^ (E - 1) : Nat) : Int) := by
      rw [hExt, hsTo, hhalf]
      omega
    rw [toInt_sub_of_range_local hwE _ _ hlo hhi, hExt, hsTo]
  · have hsubf : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false :=
      Bool.eq_false_iff.mpr hsub
    unfold FMulV6.expMulAfterLeftShiftOf
    simp only [hsubf, Bool.false_eq_true, ite_false]
    rw [hExt]
    dsimp [uA, uB]
    omega

private theorem v6_expAdjusted_bounds (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    2 - 2 * (f.bias : Int) - (f.mBits : Int) ≤
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt ∧
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt ≤ 2 * (f.bias : Int) := by
  have hform := v6_expAdjusted_toInt f hf hmb a b ha hb
  have huA := expUnbiasedOf_toInt_bounds f hf hmb a ha
  have huB := expUnbiasedOf_toInt_bounds f hf hmb b hb
  have huAlo : 1 - (f.bias : Int) ≤
      (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt := by
    have h := huA.1
    rw [eMin_eq_local] at h
    exact h
  have huBlo : 1 - (f.bias : Int) ≤
      (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt := by
    have h := huB.1
    rw [eMin_eq_local] at h
    exact h
  have huAhi := huA.2
  have huBhi := huB.2
  have hsle := manLeftShift_le_v6 f a b
  have hsleI : ((FMulV6.manLeftShiftOf f a b : Nat) : Int) ≤ (f.mBits : Int) := by
    exact_mod_cast hsle
  constructor
  · rw [hform]
    by_cases hsub : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true
    · simp only [hsub, ite_true]
      omega
    · have hsubf : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false :=
        Bool.eq_false_iff.mpr hsub
      simp only [hsubf, Bool.false_eq_true, ite_false]
      omega
  · rw [hform]
    by_cases hsub : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true
    · simp only [hsub, ite_true]
      omega
    · have hsubf : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false :=
        Bool.eq_false_iff.mpr hsub
      simp only [hsubf, Bool.false_eq_true, ite_false]
      omega

private theorem ofNat_eBits_add_two_one_toInt (f : Format) (_hf : f.Valid) :
    (BitVec.ofNat (f.eBits + 2) 1).toInt = 1 := by
  apply toInt_ofNat_small_local (w := f.eBits + 2)
  · omega
  · rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega]
    exact Nat.one_lt_two_pow (by omega)

private theorem v6_expMulAdj_bounds (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    2 - 2 * (f.bias : Int) - (f.mBits : Int) ≤
        (FMulV6.step3Of f a b).expMulAdj.toInt ∧
      (FMulV6.step3Of f a b).expMulAdj.toInt ≤ 2 * (f.bias : Int) + 1 := by
  let E := f.eBits + 2
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have hbounds := v6_expAdjusted_bounds f hf hmb a b ha hb
  have h1to : (BitVec.ofNat E 1).toInt = 1 := by
    dsimp [E]
    exact ofNat_eBits_add_two_one_toInt f hf
  have hplus : (FMulV6.expMulAfterLeftShiftOf f a b + BitVec.ofNat E 1).toInt =
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt + 1 := by
    have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt + (BitVec.ofNat E 1).toInt := by
      rw [h1to, hhalf]
      omega
    have hhi : (FMulV6.expMulAfterLeftShiftOf f a b).toInt +
          (BitVec.ofNat E 1).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
      rw [h1to, hhalf]
      omega
    rw [toInt_add_of_range_local hwE _ _ hlo hhi, h1to]
  simp only [FMulV6.step3Of]
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    change 2 - 2 * (f.bias : Int) - (f.mBits : Int) ≤
        (FMulV6.expMulAfterLeftShiftOf f a b + BitVec.ofNat E 1).toInt ∧
      (FMulV6.expMulAfterLeftShiftOf f a b + BitVec.ofNat E 1).toInt ≤
        2 * (f.bias : Int) + 1
    rw [hplus]
    constructor <;> omega
  · have hcf : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    constructor
    · exact hbounds.1
    · have h := hbounds.2
      omega
private theorem v6_expAdjusted_add_one_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV6.expMulAfterLeftShiftOf f a b + BitVec.ofNat (f.eBits + 2) 1).toInt =
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt + 1 := by
  let E := f.eBits + 2
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have hbounds := v6_expAdjusted_bounds f hf hmb a b ha hb
  have h1to : (BitVec.ofNat E 1).toInt = 1 := by
    dsimp [E]
    exact ofNat_eBits_add_two_one_toInt f hf
  have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt + (BitVec.ofNat E 1).toInt := by
    rw [h1to, hhalf]
    omega
  have hhi : (FMulV6.expMulAfterLeftShiftOf f a b).toInt +
        (BitVec.ofNat E 1).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
    rw [h1to, hhalf]
    omega
  rw [toInt_add_of_range_local hwE _ _ hlo hhi, h1to]

private theorem v8_expAdjusted_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV8.expMulAfterLeftShiftOf f a b).toInt =
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt + (f.bias : Int) := by
  let E := f.eBits + 2
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have hbounds := v6_expAdjusted_bounds f hf hmb a b ha hb
  have hBto := ofNat_eBits_add_two_bias_toInt f hf
  have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt + (BitVec.ofNat E f.bias).toInt := by
    rw [hBto, hhalf]
    omega
  have hhi : (FMulV6.expMulAfterLeftShiftOf f a b).toInt +
        (BitVec.ofNat E f.bias).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
    rw [hBto, hhalf]
    omega
  have hRel := expAdjusted_rel f hf hmb a b ha hb
  have hto := congrArg BitVec.toInt hRel
  rw [toInt_add_of_range_local hwE _ _ hlo hhi, hBto] at hto
  exact hto

private theorem outputSubnormal_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV8.step3Of f a b).outputSubnormal = FMulV6.outputSubnormalOf f a b := by
  have hC := carry_eq_v6 f a b ha hb
  have hE8 := v8_expAdjusted_toInt f hf hmb a b ha hb
  have hAddOne := v6_expAdjusted_add_one_toInt f hf hmb a b ha hb
  simp only [FMulV8.step3Of, FMulV6.outputSubnormalOf, FMulV6.step3Of]
  simp only [hC]
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    rw [hAddOne, hE8]
    apply decide_eq_decide.mpr
    rw [eMin_eq_local]
    omega
  · have hcf : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    rw [hE8]
    apply decide_eq_decide.mpr
    rw [eMin_eq_local]
    omega

private theorem ofNat_eBits_add_two_zero_toInt (f : Format) (_hf : f.Valid) :
    (BitVec.ofNat (f.eBits + 2) 0).toInt = 0 := by
  apply toInt_ofNat_small_local (w := f.eBits + 2)
  · omega
  · exact Nat.two_pow_pos _

private theorem rightShift_toNat_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : (FMulV8.step3Of f a b).outputSubnormal = true) :
    (FMulV8.step3Of f a b).rightShift.toNat =
      (FMulV3.rightShiftOf f (FMulV6.step3Of f a b).expMulAdj).toNat := by
  let E := f.eBits + 2
  let s := (FMulV6.step3Of f a b).expMulAdj
  let e6 := FMulV6.expMulAfterLeftShiftOf f a b
  let e8 := FMulV8.expMulAfterLeftShiftOf f a b
  change (FMulV8.step3Of f a b).rightShift.toNat =
    (FMulV3.rightShiftOf f s).toNat
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have hpowI := pow_eBits_int f hf
  have he2 : 2 ≤ f.eBits := hf.1
  have hsB : 2 - 2 * (f.bias : Int) - (f.mBits : Int) ≤ s.toInt ∧
      s.toInt ≤ 2 * (f.bias : Int) + 1 := by
    simpa [s] using v6_expMulAdj_bounds f hf hmb a b ha hb
  have h6B : 2 - 2 * (f.bias : Int) - (f.mBits : Int) ≤ e6.toInt ∧
      e6.toInt ≤ 2 * (f.bias : Int) := by
    simpa [e6] using v6_expAdjusted_bounds f hf hmb a b ha hb
  have hE8 : e8.toInt = e6.toInt + (f.bias : Int) := by
    simpa [e8, e6] using v8_expAdjusted_toInt f hf hmb a b ha hb
  have hAddOne : (e6 + BitVec.ofNat E 1).toInt = e6.toInt + 1 := by
    simpa [e6, E] using v6_expAdjusted_add_one_toInt f hf hmb a b ha hb
  have hC : (FMulV8.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) =
      (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) :=
    carry_eq_v6 f a b ha hb
  have hsDef : s = if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) then
      e6 + BitVec.ofNat E 1 else e6 := by
    simp only [s, e6, E, FMulV6.step3Of]
  have hR8Def : (FMulV8.step3Of f a b).rightShift =
      if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) then
        BitVec.setWidth f.eBits (BitVec.ofNat E 0 - e8)
      else BitVec.setWidth f.eBits (BitVec.ofNat E 1 - e8) := by
    simp only [FMulV8.step3Of, hC, e8, E]
  have hsub6 : FMulV6.outputSubnormalOf f a b = true := by
    rw [← outputSubnormal_eq_v6 f hf hmb a b ha hb]
    exact hsub
  have hltS : s.toInt < f.eMin := by
    unfold FMulV6.outputSubnormalOf at hsub6
    have h := of_decide_eq_true hsub6
    simpa [s] using h
  have hdPos : 0 < f.eMin - s.toInt := by omega
  have hdLt2e : f.eMin - s.toInt < ((2 ^ f.eBits : Nat) : Int) := by
    rw [eMin_eq_local, hpowI]
    omega
  have hdLtHalf : f.eMin - s.toInt < ((2 ^ (E - 1) : Nat) : Int) := by
    rw [eMin_eq_local, hhalf]
    omega
  have hdGtNegHalf : -((2 ^ (E - 1) : Nat) : Int) < f.eMin - s.toInt := by
    rw [eMin_eq_local, hhalf]
    omega
  have hpowLtE : ((2 ^ f.eBits : Nat) : Int) < ((2 ^ E : Nat) : Int) := by
    have hNat : 2 ^ f.eBits < 2 ^ E :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by dsimp [E]; omega)
    exact_mod_cast hNat
  have hRS6To : (FMulV3.rightShiftOf f s).toInt = f.eMin - s.toInt := by
    unfold FMulV3.rightShiftOf
    have hof : (BitVec.ofInt E f.eMin).toInt = f.eMin := by
      apply toInt_ofInt_of_range_local (w := E) hwE
      · rw [eMin_eq_local, hhalf]
        omega
      · rw [eMin_eq_local, hhalf]
        omega
    have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
        (BitVec.ofInt E f.eMin).toInt - s.toInt := by
      rw [hof]
      omega
    have hhi : (BitVec.ofInt E f.eMin).toInt - s.toInt <
        ((2 ^ (E - 1) : Nat) : Int) := by
      rw [hof]
      omega
    rw [toInt_sub_of_range_local hwE _ _ hlo hhi, hof]
  have hRS6Nat : (FMulV3.rightShiftOf f s).toNat =
      (f.eMin - s.toInt).toNat := by
    have h0 : 0 ≤ (FMulV3.rightShiftOf f s).toInt := by
      rw [hRS6To]
      omega
    have hltE : (FMulV3.rightShiftOf f s).toInt < ((2 ^ E : Nat) : Int) := by
      rw [hRS6To]
      omega
    rw [toNat_of_toInt_nonneg_lt_local _ h0 hltE, hRS6To]
  rw [hR8Def]
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    have hsEq : s = e6 + BitVec.ofNat E 1 := by
      rw [hsDef]
      simp [hc]
    have hsTo : s.toInt = e6.toInt + 1 := by
      rw [hsEq, hAddOne]
    have he8lo : 2 - (f.bias : Int) - (f.mBits : Int) ≤ e8.toInt := by
      rw [hE8]
      omega
    have he8hi : e8.toInt ≤ 3 * (f.bias : Int) := by
      rw [hE8]
      omega
    have h0to : (BitVec.ofNat E 0).toInt = 0 := by
      dsimp [E]
      exact ofNat_eBits_add_two_zero_toInt f hf
    have hqlo : -((2 ^ (E - 1) : Nat) : Int) ≤
        (BitVec.ofNat E 0).toInt - e8.toInt := by
      rw [h0to, hhalf]
      omega
    have hqhi : (BitVec.ofNat E 0).toInt - e8.toInt <
        ((2 ^ (E - 1) : Nat) : Int) := by
      rw [h0to, hhalf]
      omega
    have hqTo : (BitVec.ofNat E 0 - e8).toInt = f.eMin - s.toInt := by
      rw [toInt_sub_of_range_local hwE _ _ hqlo hqhi, h0to]
      rw [hE8, hsTo, eMin_eq_local]
      omega
    have hq0 : 0 ≤ (BitVec.ofNat E 0 - e8).toInt := by
      rw [hqTo]
      omega
    have hqLtE : (BitVec.ofNat E 0 - e8).toInt < ((2 ^ E : Nat) : Int) := by
      rw [hqTo]
      omega
    have hqNat : (BitVec.ofNat E 0 - e8).toNat =
        (f.eMin - s.toInt).toNat := by
      rw [toNat_of_toInt_nonneg_lt_local _ hq0 hqLtE, hqTo]
    rw [hRS6Nat, BitVec.toNat_setWidth, hqNat]
    apply Nat.mod_eq_of_lt
    rw [Int.toNat_lt' (Nat.two_pow_pos f.eBits)]
    exact hdLt2e
  · have hcf : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    have hidx : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
    have hcf' : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
      rw [← BitVec.getLsbD_eq_getElem hidx]
      exact hcf
    simp only [hcf, Bool.false_eq_true, ite_false]
    have hsEq : s = e6 := by
      rw [hsDef]
      simp [hcf']
    have hsTo : s.toInt = e6.toInt := by rw [hsEq]
    have he8lo : 2 - (f.bias : Int) - (f.mBits : Int) ≤ e8.toInt := by
      rw [hE8]
      omega
    have he8hi : e8.toInt ≤ 3 * (f.bias : Int) := by
      rw [hE8]
      omega
    have h1to : (BitVec.ofNat E 1).toInt = 1 := by
      dsimp [E]
      exact ofNat_eBits_add_two_one_toInt f hf
    have hqlo : -((2 ^ (E - 1) : Nat) : Int) ≤
        (BitVec.ofNat E 1).toInt - e8.toInt := by
      rw [h1to, hhalf]
      omega
    have hqhi : (BitVec.ofNat E 1).toInt - e8.toInt <
        ((2 ^ (E - 1) : Nat) : Int) := by
      rw [h1to, hhalf]
      omega
    have hqTo : (BitVec.ofNat E 1 - e8).toInt = f.eMin - s.toInt := by
      rw [toInt_sub_of_range_local hwE _ _ hqlo hqhi, h1to]
      rw [hE8, hsTo, eMin_eq_local]
      omega
    have hq0 : 0 ≤ (BitVec.ofNat E 1 - e8).toInt := by
      rw [hqTo]
      omega
    have hqLtE : (BitVec.ofNat E 1 - e8).toInt < ((2 ^ E : Nat) : Int) := by
      rw [hqTo]
      omega
    have hqNat : (BitVec.ofNat E 1 - e8).toNat =
        (f.eMin - s.toInt).toNat := by
      rw [toNat_of_toInt_nonneg_lt_local _ hq0 hqLtE, hqTo]
    rw [hRS6Nat, BitVec.toNat_setWidth, hqNat]
    apply Nat.mod_eq_of_lt
    rw [Int.toNat_lt' (Nat.two_pow_pos f.eBits)]
    exact hdLt2e

private theorem shiftRight_eq_of_toNat {w v1 v2 : Nat} (x : BitVec w)
    (s1 : BitVec v1) (s2 : BitVec v2) (h : s1.toNat = s2.toNat) :
    (x >>> s1) = (x >>> s2) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_shiftRight_bv, toNat_shiftRight_bv, h]

private theorem resManAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV8.resManAfterShiftOf f a b = FMulV6.resManAfterShiftOf f a b := by
  have hsubEq := outputSubnormal_eq_v6 f hf hmb a b ha hb
  have hfields := step3_mul_fields_eq f a b ha hb
  have hres := hfields.1
  by_cases hsub8 : (FMulV8.step3Of f a b).outputSubnormal = true
  · have hsub6 : FMulV6.outputSubnormalOf f a b = true := by
      rw [← hsubEq]
      exact hsub8
    unfold FMulV8.resManAfterShiftOf FMulV6.resManAfterShiftOf
    unfold FMulV3.resManAfterShiftOf
    simp only [hsub8, hsub6, hres, ite_true]
    apply congrArg (BitVec.setWidth f.mBits)
    apply shiftRight_eq_of_toNat
    exact rightShift_toNat_eq_v6 f hf hmb a b ha hb hsub8
  · have hsub6 : FMulV6.outputSubnormalOf f a b = false := by
      rw [← hsubEq]
      exact Bool.eq_false_iff.mpr hsub8
    have hsub8f : (FMulV8.step3Of f a b).outputSubnormal = false :=
      Bool.eq_false_iff.mpr hsub8
    unfold FMulV8.resManAfterShiftOf FMulV6.resManAfterShiftOf
    simp only [hsub8f, hsub6, hres, Bool.false_eq_true, ite_false]

private theorem roundAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV8.roundBitAfterShiftOf f a b = FMulV6.roundBitAfterShiftOf f a b := by
  have hsubEq := outputSubnormal_eq_v6 f hf hmb a b ha hb
  have hfields := step3_mul_fields_eq f a b ha hb
  have hres := hfields.1
  have hround := hfields.2.1
  by_cases hsub8 : (FMulV8.step3Of f a b).outputSubnormal = true
  · have hsub6 : FMulV6.outputSubnormalOf f a b = true := by
      rw [← hsubEq]
      exact hsub8
    have hRS := rightShift_toNat_eq_v6 f hf hmb a b ha hb hsub8
    unfold FMulV8.roundBitAfterShiftOf FMulV6.roundBitAfterShiftOf
    unfold FMulV3.roundBitAfterShiftOf
    simp only [hsub8, hsub6, hres, hround, ite_true]
    rw [hRS]
  · have hsub6 : FMulV6.outputSubnormalOf f a b = false := by
      rw [← hsubEq]
      exact Bool.eq_false_iff.mpr hsub8
    have hsub8f : (FMulV8.step3Of f a b).outputSubnormal = false :=
      Bool.eq_false_iff.mpr hsub8
    unfold FMulV8.roundBitAfterShiftOf FMulV6.roundBitAfterShiftOf
    simp only [hsub8f, hsub6, hround, Bool.false_eq_true, ite_false]

private theorem stickyAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV8.stickyBitAfterShiftOf f a b = FMulV6.stickyBitAfterShiftOf f a b := by
  have hsubEq := outputSubnormal_eq_v6 f hf hmb a b ha hb
  have hfields := step3_mul_fields_eq f a b ha hb
  have hres := hfields.1
  have hround := hfields.2.1
  have hsticky := hfields.2.2
  by_cases hsub8 : (FMulV8.step3Of f a b).outputSubnormal = true
  · have hsub6 : FMulV6.outputSubnormalOf f a b = true := by
      rw [← hsubEq]
      exact hsub8
    have hRS := rightShift_toNat_eq_v6 f hf hmb a b ha hb hsub8
    unfold FMulV8.stickyBitAfterShiftOf FMulV6.stickyBitAfterShiftOf
    unfold FMulV3.stickyBitAfterShiftOf
    simp only [hsub8, hsub6, hres, hround, hsticky, ite_true]
    rw [hRS]
  · have hsub6 : FMulV6.outputSubnormalOf f a b = false := by
      rw [← hsubEq]
      exact Bool.eq_false_iff.mpr hsub8
    have hsub8f : (FMulV8.step3Of f a b).outputSubnormal = false :=
      Bool.eq_false_iff.mpr hsub8
    unfold FMulV8.stickyBitAfterShiftOf FMulV6.stickyBitAfterShiftOf
    simp only [hsub8f, hsub6, hsticky, Bool.false_eq_true, ite_false]

private theorem v8_expMulAdj_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV8.step3Of f a b).expMulAdj.toInt =
      (FMulV6.step3Of f a b).expMulAdj.toInt + (f.bias : Int) := by
  let E := f.eBits + 2
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have hBnd := v6_expMulAdj_bounds f hf hmb a b ha hb
  have hBto := ofNat_eBits_add_two_bias_toInt f hf
  have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
      (FMulV6.step3Of f a b).expMulAdj.toInt +
        (BitVec.ofNat E f.bias).toInt := by
    rw [hBto, hhalf]
    omega
  have hhi : (FMulV6.step3Of f a b).expMulAdj.toInt +
        (BitVec.ofNat E f.bias).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
    rw [hBto, hhalf]
    omega
  have hRel := expMulAdj_rel f hf hmb a b ha hb
  have hto := congrArg BitVec.toInt hRel
  rw [toInt_add_of_range_local hwE _ _ hlo hhi, hBto] at hto
  exact hto

private theorem expAfterShift_rel (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV8.expMulAdjAfterShiftOf f a b =
      BitVec.signExtend (f.eBits + 2) (FMulV6.expMulAdjAfterShiftOf f a b)
        + BitVec.ofNat (f.eBits + 2) f.bias := by
  let E := f.eBits + 2
  let s6 := (FMulV6.step3Of f a b).expMulAdj
  let s8 := (FMulV8.step3Of f a b).expMulAdj
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hhalfBits : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 :=
    pow_eBits_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have hBto := ofNat_eBits_add_two_bias_toInt f hf
  have hsubEq := outputSubnormal_eq_v6 f hf hmb a b ha hb
  have hs8To : s8.toInt = s6.toInt + (f.bias : Int) := by
    simpa [s8, s6] using v8_expMulAdj_toInt f hf hmb a b ha hb
  have hsB : 2 - 2 * (f.bias : Int) - (f.mBits : Int) ≤ s6.toInt ∧
      s6.toInt ≤ 2 * (f.bias : Int) + 1 := by
    simpa [s6] using v6_expMulAdj_bounds f hf hmb a b ha hb
  by_cases hsub8 : (FMulV8.step3Of f a b).outputSubnormal = true
  · have hsub6 : FMulV6.outputSubnormalOf f a b = true := by
      rw [← hsubEq]
      exact hsub8
    unfold FMulV8.expMulAdjAfterShiftOf FMulV6.expMulAdjAfterShiftOf
    unfold FMulV3.expMulAdjAfterShiftOf
    simp only [hsub8, hsub6, ite_true]
    apply BitVec.eq_of_toInt_eq
    have h0 : (BitVec.ofNat E 0).toInt = 0 := by
      dsimp [E]
      exact ofNat_eBits_add_two_zero_toInt f hf
    have hof : (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt =
        -(f.bias : Int) := by
      apply toInt_ofInt_of_range_local (w := f.eBits + 1)
      · omega
      · rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
        omega
      · rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
        omega
    have hS := toInt_signExtend_of_le (w := f.eBits + 1) (v := f.eBits + 2)
      (by omega) (by omega) (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))
    have hR : (BitVec.signExtend (f.eBits + 2)
          (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))
        + BitVec.ofNat (f.eBits + 2) f.bias).toInt =
        -(f.bias : Int) + (f.bias : Int) := by
      have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
          (BitVec.signExtend E
            (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))).toInt +
              (BitVec.ofNat E f.bias).toInt := by
        rw [show E = f.eBits + 2 from rfl, hS, hof, hBto, hhalf]
        omega
      have hhi : (BitVec.signExtend E
            (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)))).toInt +
              (BitVec.ofNat E f.bias).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
        rw [show E = f.eBits + 2 from rfl, hS, hof, hBto, hhalf]
        omega
      rw [toInt_add_of_range_local hwE _ _ hlo hhi, hS, hof, hBto]
    rw [h0, hR]
    omega
  · have hsub6f : FMulV6.outputSubnormalOf f a b = false := by
      rw [← hsubEq]
      exact Bool.eq_false_iff.mpr hsub8
    have hsub8f : (FMulV8.step3Of f a b).outputSubnormal = false :=
      Bool.eq_false_iff.mpr hsub8
    have hnotlt : ¬ s6.toInt < f.eMin := by
      have h := hsub6f
      unfold FMulV6.outputSubnormalOf at h
      have hn := of_decide_eq_false h
      simpa [s6] using hn
    have hsGe : f.eMin ≤ s6.toInt := by omega
    have hsGe' : 1 - (f.bias : Int) ≤ s6.toInt := by
      rw [eMin_eq_local] at hsGe
      exact hsGe
    unfold FMulV8.expMulAdjAfterShiftOf FMulV6.expMulAdjAfterShiftOf
    unfold FMulV3.expMulAdjAfterShiftOf
    simp only [hsub8f, hsub6f, Bool.false_eq_true, ite_false]
    have hsw : (BitVec.setWidth (f.eBits + 1) s6).toInt = s6.toInt := by
      have hlo : -((2 ^ ((f.eBits + 1) - 1) : Nat) : Int) ≤ s6.toInt := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
        omega
      have hhi : s6.toInt < ((2 ^ ((f.eBits + 1) - 1) : Nat) : Int) := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
        omega
      exact toInt_setWidth_eq (w := E) (v := f.eBits + 1)
        (by omega) (by show f.eBits + 1 ≤ E; dsimp [E]; omega) s6 hlo hhi
    have hS := toInt_signExtend_of_le (w := f.eBits + 1) (v := f.eBits + 2)
      (by omega) (by omega) (BitVec.setWidth (f.eBits + 1) s6)
    have hR : (BitVec.signExtend (f.eBits + 2)
          (BitVec.setWidth (f.eBits + 1) s6)
        + BitVec.ofNat (f.eBits + 2) f.bias).toInt =
        s6.toInt + (f.bias : Int) := by
      have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
          (BitVec.signExtend E (BitVec.setWidth (f.eBits + 1) s6)).toInt +
              (BitVec.ofNat E f.bias).toInt := by
        rw [show E = f.eBits + 2 from rfl, hS, hsw, hBto, hhalf]
        omega
      have hhi : (BitVec.signExtend E (BitVec.setWidth (f.eBits + 1) s6)).toInt +
              (BitVec.ofNat E f.bias).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
        rw [show E = f.eBits + 2 from rfl, hS, hsw, hBto, hhalf]
        omega
      rw [toInt_add_of_range_local hwE _ _ hlo hhi, hS, hsw, hBto]
    apply BitVec.eq_of_toInt_eq
    rw [hR]
    exact hs8To

private theorem v6_manAActual_eq_v3_normal (f : Format) (a : BitVec f.width)
    (hA : FMulV6.isSubnormalA f a = false) :
    FMulV6.manAActualOf f a =
      FMulV3.manActualOf f (f.expField a) (f.manField a) := by
  have hA' : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = false := by
    simpa [FMulV6.isSubnormalA] using hA
  unfold FMulV6.manAActualOf FMulV3.manActualOf
  simp [hA, hA']

private theorem v6_manBActual_eq_v3_normal (f : Format) (b : BitVec f.width)
    (hB : FMulV6.isSubnormalB f b = false) :
    FMulV6.manBActualOf f b =
      FMulV3.manActualOf f (f.expField b) (f.manField b) := by
  have hB' : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = false := by
    simpa [FMulV6.isSubnormalB] using hB
  unfold FMulV6.manBActualOf FMulV3.manActualOf
  simp [hB, hB']

private theorem v6_mulAdjusted_eq_v3_normal (f : Format) (a b : BitVec f.width)
    (hA : FMulV6.isSubnormalA f a = false)
    (hB : FMulV6.isSubnormalB f b = false) :
    FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)) := by
  have hMA := v6_manAActual_eq_v3_normal f a hA
  have hMB := v6_manBActual_eq_v3_normal f b hB
  unfold FMulV6.mulLeftShiftedOf
  simp only [hA, hB, Bool.false_eq_true, Bool.or_self, ite_false]
  unfold FMulV6.mulOf FMulV3.mulOf
  rw [hMA, hMB]

private theorem v6_expAdjusted_eq_v3_normal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = false)
    (hB : FMulV6.isSubnormalB f b = false) :
    FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b)) := by
  let E := f.eBits + 2
  let uA := FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)
  let uB := FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)
  let EA := FMulV3.expActualOf f (f.expField a) (f.manField a)
  let EB := FMulV3.expActualOf f (f.expField b) (f.manField b)
  have hA' : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = false := by
    simpa [FMulV6.isSubnormalA] using hA
  have hB' : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = false := by
    simpa [FMulV6.isSubnormalB] using hB
  have he2 : 2 ≤ f.eBits := hf.1
  have hcond : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false := by
    simp [hA, hB]
  have hEA : EA.toInt = uA.toInt := by
    unfold EA uA FMulV3.expActualOf FMulV3.expUnbiasedOf
    simp only [hA', Bool.false_eq_true, ite_false]
    exact toInt_signExtend_of_le (w := f.eBits) (v := f.eBits + 1)
      (by omega) (by omega)
      (f.expActual (f.expField a))
  have hEB : EB.toInt = uB.toInt := by
    unfold EB uB FMulV3.expActualOf FMulV3.expUnbiasedOf
    simp only [hB', Bool.false_eq_true, ite_false]
    exact toInt_signExtend_of_le (w := f.eBits) (v := f.eBits + 1)
      (by omega) (by omega)
      (f.expActual (f.expField b))
  have huAb : f.eMin ≤ uA.toInt ∧ uA.toInt ≤ (f.bias : Int) := by
    simpa [uA] using expUnbiasedOf_toInt_bounds f hf hmb a ha
  have huBb : f.eMin ≤ uB.toInt ∧ uB.toInt ≤ (f.bias : Int) := by
    simpa [uB] using expUnbiasedOf_toInt_bounds f hf hmb b hb
  have hEAb : f.eMin - (f.mBits : Int) ≤ EA.toInt ∧
      EA.toInt ≤ (f.bias : Int) := by
    constructor
    · rw [hEA]
      have h := huAb.1
      omega
    · rw [hEA]
      exact huAb.2
  have hEBb : f.eMin - (f.mBits : Int) ≤ EB.toInt ∧
      EB.toInt ≤ (f.bias : Int) := by
    constructor
    · rw [hEB]
      have h := huBb.1
      omega
    · rw [hEB]
      exact huBb.2
  have hL : (FMulV6.expMulAfterLeftShiftOf f a b).toInt = uA.toInt + uB.toInt := by
    have h := v6_expAdjusted_toInt f hf hmb a b ha hb
    rw [hcond] at h
    simp only [Bool.false_eq_true, ite_false] at h
    simpa [uA, uB] using h
  have hR : (FMulV3.expMulOf f EA EB).toInt = uA.toInt + uB.toInt := by
    have h := FMulV3.expMulOf_toInt f hf hmb EA EB hEAb.1 hEAb.2 hEBb.1 hEBb.2
    rw [hEA, hEB] at h
    exact h
  apply BitVec.eq_of_toInt_eq
  rw [hL, hR]

private theorem v6_resMan_eq_v5_normal (f : Format) (a b : BitVec f.width)
    (hA : FMulV6.isSubnormalA f a = false)
    (hB : FMulV6.isSubnormalB f b = false) :
    (FMulV6.step3Of f a b).resMan = FMulV5.step3ResManOf f a b := by
  have hmul := v6_mulAdjusted_eq_v3_normal f a b hA hB
  simp only [FMulV6.step3Of, FMulV5.step3ResManOf, hmul]

private theorem v6_expMulAdj_eq_v5_normal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = false)
    (hB : FMulV6.isSubnormalB f b = false) :
    (FMulV6.step3Of f a b).expMulAdj = FMulV5.step3ExpMulAdjOf f a b := by
  have hmul := v6_mulAdjusted_eq_v3_normal f a b hA hB
  have hexp := v6_expAdjusted_eq_v3_normal f hf hmb a b ha hb hA hB
  simp only [FMulV6.step3Of, FMulV5.step3ExpMulAdjOf, FMulV3.expMulAdjOf,
    hmul, hexp]

private theorem mantAfterPlus_toNat (f : Format) (r : BitVec f.mBits)
    (inc : Bool) :
    (FMulV2.mantAfterPlus f r inc).toNat =
      r.toNat + (if inc then 1 else 0) := by
  unfold FMulV2.mantAfterPlus
  let x := BitVec.zeroExtend (f.mBits + 1) r
  let y := BitVec.ofNat (f.mBits + 1) (if inc then 1 else 0)
  have hze : x.toNat = r.toNat := by
    dsimp [x]
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hlt := r.isLt
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hy : y.toNat = (if inc then 1 else 0) := by
    dsimp [y]
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    cases inc <;> simp [Nat.two_pow_pos]
  have hlt : r.toNat + (if inc then 1 else 0) < 2 ^ (f.mBits + 1) := by
    have hr := r.isLt
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    cases inc <;> simp <;> omega
  have hsumlt : x.toNat + y.toNat < 2 ^ (f.mBits + 1) := by
    rw [hze, hy]
    exact hlt
  change (x + y).toNat = _
  rw [BitVec.toNat_add_of_lt hsumlt, hze, hy]

private theorem specNormalQ_lt_of_specK_max (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hK : FMulV3.specK f a b = 2 * (f.bias : Int) + 1) :
    FMulV5.specNormalQ f a b < 2 ^ (f.mBits + 1) - 1 := by
  let M := FMulV3.specM f a b
  let L := Nat.log2 M
  have hm1 : 1 ≤ f.mBits := hf.2
  have hmA := FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)
  have hmB := FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)
  have hMApos : 0 < FMulV3.normMan f (f.expField a) (f.manField a) := by
    have h : 2 ^ f.mBits ≤ FMulV3.normMan f (f.expField a) (f.manField a) := hmA.1
    exact Nat.lt_of_lt_of_le (Nat.two_pow_pos f.mBits) h
  have hMBpos : 0 < FMulV3.normMan f (f.expField b) (f.manField b) := by
    have h : 2 ^ f.mBits ≤ FMulV3.normMan f (f.expField b) (f.manField b) := hmB.1
    exact Nat.lt_of_lt_of_le (Nat.two_pow_pos f.mBits) h
  have hMne : M ≠ 0 := by
    dsimp [M, FMulV3.specM]
    exact Nat.mul_ne_zero (Nat.ne_of_gt hMApos) (Nat.ne_of_gt hMBpos)
  have hMlt : M < 2 ^ (2 * f.mBits + 2) := by
    dsimp [M, FMulV3.specM]
    have hAhi : FMulV3.normMan f (f.expField a) (f.manField a) < 2 ^ (f.mBits + 1) :=
      hmA.2
    have hBhi : FMulV3.normMan f (f.expField b) (f.manField b) < 2 ^ (f.mBits + 1) :=
      hmB.2
    have hprod := Nat.mul_lt_mul'' hAhi hBhi
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) =
        2 ^ (2 * f.mBits + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    omega
  have hLogLt : L < 2 * f.mBits + 2 :=
    (Nat.log2_lt hMne (k := 2 * f.mBits + 2)).mpr hMlt
  have hE := FMulV3.normExp_bounds f hf hmb a ha
  have hE' := FMulV3.normExp_bounds f hf hmb b hb
  have hEle : FMulV3.specE f a b ≤ 2 * (f.bias : Int) := by
    dsimp [FMulV3.specE]
    omega
  have hLle : (L : Int) ≤ 2 * (f.mBits : Int) + 1 := by
    have : (L : Int) < 2 * (f.mBits : Int) + 2 := by exact_mod_cast hLogLt
    omega
  have hKdef : FMulV3.specK f a b =
      FMulV3.specE f a b + ((L : Int) - 2 * (f.mBits : Int)) := rfl
  have hLeq : (L : Int) - 2 * (f.mBits : Int) = 1 := by
    have h := hK
    rw [hKdef] at h
    omega
  have hL : L = 2 * f.mBits + 1 := by
    have : (L : Int) = 2 * (f.mBits : Int) + 1 := by omega
    exact_mod_cast this
  have hQ : FMulV5.specNormalQ f a b = M / 2 ^ (f.mBits + 1) := by
    unfold FMulV5.specNormalQ
    change M / 2 ^ (L - f.mBits) = M / 2 ^ (f.mBits + 1)
    rw [hL]
    have hsub : 2 * f.mBits + 1 - f.mBits = f.mBits + 1 := by omega
    rw [hsub]
  have hMle : M ≤ (2 ^ (f.mBits + 1) - 1) * (2 ^ (f.mBits + 1) - 1) := by
    dsimp [M, FMulV3.specM]
    have hAlo : FMulV3.normMan f (f.expField a) (f.manField a) ≤
        2 ^ (f.mBits + 1) - 1 := by have := hmA.2; omega
    have hBlo : FMulV3.normMan f (f.expField b) (f.manField b) ≤
        2 ^ (f.mBits + 1) - 1 := by have := hmB.2; omega
    exact Nat.mul_le_mul hAlo hBlo
  let T := 2 ^ (f.mBits + 1)
  have hTpos : 0 < T := Nat.two_pow_pos _
  have hTge : 2 ≤ T := pow_two_ge_two (f.mBits + 1) (by omega)
  have hTm1pos : 0 < T - 1 := by omega
  have hMltT : M < (T - 1) * T := by
    have hsq : M ≤ (T - 1) * (T - 1) := by simpa [T] using hMle
    have hlt : (T - 1) * (T - 1) < (T - 1) * T :=
      Nat.mul_lt_mul_of_pos_left (by omega : T - 1 < T) hTm1pos
    omega
  have hdiv : M / T < T - 1 := by
    rw [Nat.div_lt_iff_lt_mul hTpos]
    exact hMltT
  rw [hQ]
  omega

private theorem v6_expMulAdj_le_two_of_subnormalA (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hAt : FMulV6.isSubnormalA f a = true) :
    (FMulV6.step3Of f a b).expMulAdj.toInt ≤ 2 := by
  have hsubA : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
    simpa [FMulV6.isSubnormalA] using hAt
  have hcond : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true := by
    simp [hAt]
  have hform := v6_expAdjusted_toInt f hf hmb a b ha hb
  rw [hcond] at hform
  simp only [ite_true] at hform
  have huA : (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt = f.eMin :=
    expUnbiasedOf_toInt_subnormal f hf _ _ hsubA
  have huB := (expUnbiasedOf_toInt_bounds f hf hmb b hb).2
  have hAdjLe : (FMulV6.expMulAfterLeftShiftOf f a b).toInt ≤ 1 := by
    rw [hform, huA, eMin_eq_local]
    have hsh : (0 : Int) ≤ ((FMulV6.manLeftShiftOf f a b : Nat) : Int) := by
      exact_mod_cast Nat.zero_le _
    omega
  simp only [FMulV6.step3Of]
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    rw [v6_expAdjusted_add_one_toInt f hf hmb a b ha hb]
    omega
  · have hcf : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    omega

private theorem v6_expMulAdj_le_two_of_subnormalB (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hBt : FMulV6.isSubnormalB f b = true) :
    (FMulV6.step3Of f a b).expMulAdj.toInt ≤ 2 := by
  have hsubB : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = true := by
    simpa [FMulV6.isSubnormalB] using hBt
  have hcond : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true := by
    simp [hBt]
  have hform := v6_expAdjusted_toInt f hf hmb a b ha hb
  rw [hcond] at hform
  simp only [ite_true] at hform
  have huB : (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt = f.eMin :=
    expUnbiasedOf_toInt_subnormal f hf _ _ hsubB
  have huA := (expUnbiasedOf_toInt_bounds f hf hmb a ha).2
  have hAdjLe : (FMulV6.expMulAfterLeftShiftOf f a b).toInt ≤ 1 := by
    rw [hform, huB, eMin_eq_local]
    have hsh : (0 : Int) ≤ ((FMulV6.manLeftShiftOf f a b : Nat) : Int) := by
      exact_mod_cast Nat.zero_le _
    omega
  simp only [FMulV6.step3Of]
  by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, ite_true]
    rw [v6_expAdjusted_add_one_toInt f hf hmb a b ha hb]
    omega
  · have hcf : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    omega

private theorem v6_subnormal_false_of_expMulAdj_max (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hmax : (FMulV6.step3Of f a b).expMulAdj.toInt =
      2 * (f.bias : Int) + 1) :
    FMulV6.isSubnormalA f a = false ∧ FMulV6.isSubnormalB f b = false := by
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have hm1 : (1 : Int) ≤ (f.mBits : Int) := by exact_mod_cast hf.2
  have hgt : (2 : Int) < 2 * (f.bias : Int) + 1 := by omega
  constructor
  · by_cases hAt : FMulV6.isSubnormalA f a = true
    · have hle := v6_expMulAdj_le_two_of_subnormalA f hf hmb a b ha hb hAt
      omega
    · exact Bool.eq_false_iff.mpr hAt
  · by_cases hBt : FMulV6.isSubnormalB f b = true
    · have hle := v6_expMulAdj_le_two_of_subnormalB f hf hmb a b ha hb hBt
      omega
    · exact Bool.eq_false_iff.mpr hBt

private theorem v6_expMulAdj_max_resMan_lt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hmax : (FMulV6.step3Of f a b).expMulAdj.toInt =
      2 * (f.bias : Int) + 1) :
    (FMulV6.step3Of f a b).resMan.toNat < 2 ^ f.mBits - 1 := by
  have hnorm := v6_subnormal_false_of_expMulAdj_max f hf hmb a b ha hb hmax
  have hA := hnorm.1
  have hB := hnorm.2
  have hfacts := FMulV5.step3_facts f hf hmb a b ha hb
  rcases hfacts with ⟨hman, hround, hsticky, hKstep, hlsb, hu1, hQlo, hQhi,
    hKlow, hKhi⟩
  have hV6res := v6_resMan_eq_v5_normal f a b hA hB
  have hV6adj := v6_expMulAdj_eq_v5_normal f hf hmb a b ha hb hA hB
  have hK : FMulV3.specK f a b = 2 * (f.bias : Int) + 1 := by
    have h2 : (FMulV6.step3Of f a b).expMulAdj.toInt =
        FMulV3.specK f a b := by
      rw [hV6adj]
      exact hKstep
    omega
  have hQ := specNormalQ_lt_of_specK_max f hf hmb a b ha hb hK
  rw [hV6res, hman]
  have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

private def v6CarryAfterPlus (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  (FMulV2.mantAfterPlus f (FMulV6.resManAfterShiftOf f a b)
    (FAddV2.roundingLogic rm (FMulV3.specSign f a b)
      (FMulV6.roundBitAfterShiftOf f a b) (FMulV6.stickyBitAfterShiftOf f a b)
      ((FMulV6.resManAfterShiftOf f a b).getLsbD 0))).getLsbD f.mBits

private theorem v6_finiteOf_expAfterPlus_eq (f : Format)
    (a b : BitVec f.width) (rm : RoundingMode) :
    (FMulV6.finiteOf f a b rm).expAfterPlus =
      if v6CarryAfterPlus f a b rm then
        FMulV6.expMulAdjAfterShiftOf f a b + BitVec.ofNat (f.eBits + 1) 1
      else FMulV6.expMulAdjAfterShiftOf f a b := by
  unfold FMulV6.finiteOf v6CarryAfterPlus
  unfold FMulV3.expMulAdjAfterPlusOf
  rfl

private theorem ofInt_negBias_toInt (f : Format) (hf : f.Valid) :
    (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt = -(f.bias : Int) := by
  have hhalfBits : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 :=
    pow_eBits_int f hf
  apply toInt_ofInt_of_range_local (w := f.eBits + 1)
  · omega
  · rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
    omega
  · rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
    omega

private theorem v6_expAfterShift_true_toInt (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hsub : FMulV6.outputSubnormalOf f a b = true) :
    (FMulV6.expMulAdjAfterShiftOf f a b).toInt = -(f.bias : Int) := by
  unfold FMulV6.expMulAdjAfterShiftOf
  unfold FMulV3.expMulAdjAfterShiftOf
  simp only [hsub, ite_true]
  exact ofInt_negBias_toInt f hf

private theorem v6_expAfterShift_false_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : FMulV6.outputSubnormalOf f a b = false) :
    (FMulV6.expMulAdjAfterShiftOf f a b).toInt =
      (FMulV6.step3Of f a b).expMulAdj.toInt := by
  have hhalfBits : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 :=
    pow_eBits_int f hf
  have hge : f.eMin ≤ (FMulV6.step3Of f a b).expMulAdj.toInt := by
    have h := hsub
    unfold FMulV6.outputSubnormalOf at h
    have hn := of_decide_eq_false h
    omega
  have hge' : 1 - (f.bias : Int) ≤ (FMulV6.step3Of f a b).expMulAdj.toInt := by
    have h := hge
    rw [eMin_eq_local] at h
    exact h
  have hbounds := v6_expMulAdj_bounds f hf hmb a b ha hb
  unfold FMulV6.expMulAdjAfterShiftOf
  unfold FMulV3.expMulAdjAfterShiftOf
  simp only [hsub, Bool.false_eq_true, ite_false]
  have hsw : (BitVec.setWidth (f.eBits + 1)
        (FMulV6.step3Of f a b).expMulAdj).toInt =
      (FMulV6.step3Of f a b).expMulAdj.toInt := by
    have hlo : -((2 ^ ((f.eBits + 1) - 1) : Nat) : Int) ≤
        (FMulV6.step3Of f a b).expMulAdj.toInt := by
      rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
      omega
    have hhi : (FMulV6.step3Of f a b).expMulAdj.toInt <
        ((2 ^ ((f.eBits + 1) - 1) : Nat) : Int) := by
      rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
      omega
    exact toInt_setWidth_eq (w := f.eBits + 2) (v := f.eBits + 1)
      (by omega) (by omega) (FMulV6.step3Of f a b).expMulAdj hlo hhi
  rw [hsw]

private theorem getLsbD_false_of_toNat_lt {w i : Nat} (x : BitVec w)
    (_hi : i < w) (h : x.toNat < 2 ^ i) : x.getLsbD i = false := by
  by_cases hb : x.getLsbD i = true
  · exfalso
    have hlen : x.toNat < 2 ^ (i + 1) := by
      have hpow : 2 ^ i < 2 ^ (i + 1) := by
        rw [Nat.pow_succ]
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        omega
      omega
    have hle := (getLsbD_eq_true_iff_two_pow_le x i hlen).mp hb
    omega
  · exact Bool.eq_false_iff.mpr hb

private theorem v6_expAfterShift_toInt_bounds (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    -(f.bias : Int) ≤ (FMulV6.expMulAdjAfterShiftOf f a b).toInt ∧
      (FMulV6.expMulAdjAfterShiftOf f a b).toInt ≤ 2 * (f.bias : Int) + 1 := by
  have hhalfBits : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 :=
    pow_eBits_int f hf
  by_cases hsub : FMulV6.outputSubnormalOf f a b = true
  · unfold FMulV6.expMulAdjAfterShiftOf
    unfold FMulV3.expMulAdjAfterShiftOf
    simp only [hsub, ite_true]
    have hof : (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt =
        -(f.bias : Int) := by
      apply toInt_ofInt_of_range_local (w := f.eBits + 1)
      · omega
      · rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
        omega
      · rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
        omega
    rw [hof]
    omega
  · have hsubf : FMulV6.outputSubnormalOf f a b = false :=
      Bool.eq_false_iff.mpr hsub
    have hge : f.eMin ≤ (FMulV6.step3Of f a b).expMulAdj.toInt := by
      have h := hsubf
      unfold FMulV6.outputSubnormalOf at h
      have hn := of_decide_eq_false h
      omega
    have hge' : 1 - (f.bias : Int) ≤ (FMulV6.step3Of f a b).expMulAdj.toInt := by
      have h := hge
      rw [eMin_eq_local] at h
      exact h
    have hbounds := v6_expMulAdj_bounds f hf hmb a b ha hb
    unfold FMulV6.expMulAdjAfterShiftOf
    unfold FMulV3.expMulAdjAfterShiftOf
    simp only [hsubf, Bool.false_eq_true, ite_false]
    have hsw : (BitVec.setWidth (f.eBits + 1)
          (FMulV6.step3Of f a b).expMulAdj).toInt =
        (FMulV6.step3Of f a b).expMulAdj.toInt := by
      have hlo : -((2 ^ ((f.eBits + 1) - 1) : Nat) : Int) ≤
          (FMulV6.step3Of f a b).expMulAdj.toInt := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
        omega
      have hhi : (FMulV6.step3Of f a b).expMulAdj.toInt <
          ((2 ^ ((f.eBits + 1) - 1) : Nat) : Int) := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega, hhalfBits]
        omega
      exact toInt_setWidth_eq (w := f.eBits + 2) (v := f.eBits + 1)
        (by omega) (by omega) (FMulV6.step3Of f a b).expMulAdj hlo hhi
    rw [hsw]
    constructor
    · omega
    · have h := hbounds.2
      omega

private theorem v6_carryAfterPlus_true_imp_expAfterShift_le (f : Format)
    (hf : f.Valid) (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (hc : v6CarryAfterPlus f a b rm = true) :
    (FMulV6.expMulAdjAfterShiftOf f a b).toInt ≤ 2 * (f.bias : Int) := by
  have hbpos : (1 : Int) ≤ (f.bias : Int) := by
    have hm1 : 1 ≤ f.mBits := hf.2
    have : 1 ≤ f.bias := by omega
    exact_mod_cast this
  have hbounds := v6_expAfterShift_toInt_bounds f hf hmb a b ha hb
  by_cases hmax : (FMulV6.expMulAdjAfterShiftOf f a b).toInt =
      2 * (f.bias : Int) + 1
  · exfalso
    have hsubf : FMulV6.outputSubnormalOf f a b = false := by
      by_cases hsub : FMulV6.outputSubnormalOf f a b = true
      · have ht := v6_expAfterShift_true_toInt f hf a b hsub
        omega
      · exact Bool.eq_false_iff.mpr hsub
    have hAdjMax : (FMulV6.step3Of f a b).expMulAdj.toInt =
        2 * (f.bias : Int) + 1 := by
      have h := v6_expAfterShift_false_toInt f hf hmb a b ha hb hsubf
      omega
    have hreslt := v6_expMulAdj_max_resMan_lt f hf hmb a b ha hb hAdjMax
    have hres4 : (FMulV6.resManAfterShiftOf f a b).toNat < 2 ^ f.mBits - 1 := by
      unfold FMulV6.resManAfterShiftOf
      simp only [hsubf, Bool.false_eq_true, ite_false]
      exact hreslt
    have hcarryFalse : v6CarryAfterPlus f a b rm = false := by
      unfold v6CarryAfterPlus
      let inc := FAddV2.roundingLogic rm (FMulV3.specSign f a b)
        (FMulV6.roundBitAfterShiftOf f a b) (FMulV6.stickyBitAfterShiftOf f a b)
        ((FMulV6.resManAfterShiftOf f a b).getLsbD 0)
      have htoNat := mantAfterPlus_toNat f (FMulV6.resManAfterShiftOf f a b) inc
      have hincle : (if inc then (1 : Nat) else 0) ≤ 1 := by
        cases inc <;> simp
      have hlt : (FMulV2.mantAfterPlus f (FMulV6.resManAfterShiftOf f a b)
          inc).toNat < 2 ^ f.mBits := by
        rw [htoNat]
        omega
      exact getLsbD_false_of_toNat_lt
        (FMulV2.mantAfterPlus f (FMulV6.resManAfterShiftOf f a b) inc)
        (by omega) hlt
    rw [hcarryFalse] at hc
    simp at hc
  · have h := hbounds.2
    omega

private theorem v6_finiteOf_expAfterPlus_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    (FMulV6.finiteOf f a b rm).expAfterPlus.toInt =
      (FMulV6.expMulAdjAfterShiftOf f a b).toInt +
        (if v6CarryAfterPlus f a b rm then (1 : Int) else 0) := by
  have hbpos : (1 : Int) ≤ (f.bias : Int) := by
    have hm1 : 1 ≤ f.mBits := hf.2
    have : 1 ≤ f.bias := by omega
    exact_mod_cast this
  have he2 : 2 ≤ f.eBits := hf.1
  have hpowI := pow_eBits_int f hf
  have hhalfBits : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := hpowI
  let E1 := f.eBits + 1
  have hw : 1 ≤ E1 := by dsimp [E1]; omega
  have hbounds := v6_expAfterShift_toInt_bounds f hf hmb a b ha hb
  have hOne : (BitVec.ofNat (f.eBits + 1) 1).toInt = 1 := by
    apply toInt_ofNat_small_local (w := f.eBits + 1)
    · omega
    · rw [show f.eBits + 1 - 1 = f.eBits by omega]
      exact Nat.one_lt_two_pow (by omega)
  have hstep := v6_finiteOf_expAfterPlus_eq f a b rm
  by_cases hc : v6CarryAfterPlus f a b rm = true
  · rw [hstep]
    simp only [hc, ite_true]
    have hle := v6_carryAfterPlus_true_imp_expAfterShift_le f hf hmb a b ha hb rm hc
    have hlo : -((2 ^ (E1 - 1) : Nat) : Int) ≤
        (FMulV6.expMulAdjAfterShiftOf f a b).toInt +
          (BitVec.ofNat (f.eBits + 1) 1).toInt := by
      rw [hOne]
      have h := hbounds.1
      have hE : ((2 ^ (E1 - 1) : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
        dsimp [E1]
        exact hpowI
      rw [hE]
      omega
    have hhi : (FMulV6.expMulAdjAfterShiftOf f a b).toInt +
          (BitVec.ofNat (f.eBits + 1) 1).toInt <
        ((2 ^ (E1 - 1) : Nat) : Int) := by
      rw [hOne]
      have hE : ((2 ^ (E1 - 1) : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
        dsimp [E1]
        exact hpowI
      rw [hE]
      omega
    rw [toInt_add_of_range_local hw _ _ hlo hhi, hOne]
  · have hcf : v6CarryAfterPlus f a b rm = false := Bool.eq_false_iff.mpr hc
    rw [hstep]
    simp only [hcf, Bool.false_eq_true, ite_false]
    omega

private theorem v6_finiteOf_expAfterPlus_bound (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    (FMulV6.finiteOf f a b rm).expAfterPlus.toInt ≤
      2 * (f.bias : Int) + 1 := by
  have hto := v6_finiteOf_expAfterPlus_toInt f hf hmb a b ha hb rm
  have hbounds := v6_expAfterShift_toInt_bounds f hf hmb a b ha hb
  by_cases hc : v6CarryAfterPlus f a b rm = true
  · have hle := v6_carryAfterPlus_true_imp_expAfterShift_le f hf hmb a b ha hb rm hc
    rw [hto]
    simp only [hc, ite_true]
    omega
  · rw [hto]
    have hcf : v6CarryAfterPlus f a b rm = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    omega

private def v8CarryAfterPlus (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  (FMulV2.mantAfterPlus f (FMulV8.resManAfterShiftOf f a b)
    (FAddV2.roundingLogic rm (FMulV3.specSign f a b)
      (FMulV8.roundBitAfterShiftOf f a b) (FMulV8.stickyBitAfterShiftOf f a b)
      ((FMulV8.resManAfterShiftOf f a b).getLsbD 0))).getLsbD f.mBits

private theorem v8CarryAfterPlus_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    v8CarryAfterPlus f a b rm = v6CarryAfterPlus f a b rm := by
  unfold v8CarryAfterPlus v6CarryAfterPlus
  rw [resManAfterShift_eq_v6 f hf hmb a b ha hb,
    roundAfterShift_eq_v6 f hf hmb a b ha hb,
    stickyAfterShift_eq_v6 f hf hmb a b ha hb]

private theorem v8_finiteOf_expAfterPlus_eq (f : Format)
    (a b : BitVec f.width) (rm : RoundingMode) :
    (FMulV8.finiteOf f a b rm).expAfterPlus =
      if v8CarryAfterPlus f a b rm then
        FMulV8.expMulAdjAfterShiftOf f a b + BitVec.ofNat (f.eBits + 2) 1
      else FMulV8.expMulAdjAfterShiftOf f a b := by
  unfold FMulV8.finiteOf v8CarryAfterPlus
  rfl

private theorem v8_expAfterShift_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV8.expMulAdjAfterShiftOf f a b).toInt =
      (FMulV6.expMulAdjAfterShiftOf f a b).toInt + (f.bias : Int) := by
  have hC := outputSubnormal_eq_v6 f hf hmb a b ha hb
  by_cases hsub8 : (FMulV8.step3Of f a b).outputSubnormal = true
  · have hsub6 : FMulV6.outputSubnormalOf f a b = true := by
      rw [← hC]
      exact hsub8
    unfold FMulV8.expMulAdjAfterShiftOf FMulV6.expMulAdjAfterShiftOf
    unfold FMulV3.expMulAdjAfterShiftOf
    simp only [hsub8, hsub6, ite_true]
    rw [ofNat_eBits_add_two_zero_toInt f hf, ofInt_negBias_toInt f hf]
    omega
  · have hsub8f : (FMulV8.step3Of f a b).outputSubnormal = false :=
      Bool.eq_false_iff.mpr hsub8
    have hsub6f : FMulV6.outputSubnormalOf f a b = false := by
      rw [← hC]
      exact hsub8f
    unfold FMulV8.expMulAdjAfterShiftOf
    simp only [hsub8f, Bool.false_eq_true, ite_false]
    have hV8adj := v8_expMulAdj_toInt f hf hmb a b ha hb
    have hV6sh := v6_expAfterShift_false_toInt f hf hmb a b ha hb hsub6f
    rw [hV8adj, hV6sh]

private theorem v6_finiteOf_expAfterPlus_bounds (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    -(f.bias : Int) ≤ (FMulV6.finiteOf f a b rm).expAfterPlus.toInt ∧
      (FMulV6.finiteOf f a b rm).expAfterPlus.toInt ≤ 2 * (f.bias : Int) + 1 := by
  have hto := v6_finiteOf_expAfterPlus_toInt f hf hmb a b ha hb rm
  have hbnd := v6_finiteOf_expAfterPlus_bound f hf hmb a b ha hb rm
  have hsh := v6_expAfterShift_toInt_bounds f hf hmb a b ha hb
  constructor
  · rw [hto]
    by_cases hc : v6CarryAfterPlus f a b rm = true
    · simp only [hc, ite_true]
      have h := hsh.1
      omega
    · have hcf : v6CarryAfterPlus f a b rm = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ite_false]
      have h := hsh.1
      omega
  · exact hbnd

private theorem v8_expAfterPlus_eq (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    (FMulV8.finiteOf f a b rm).expAfterPlus =
      BitVec.signExtend (f.eBits + 2) (FMulV6.finiteOf f a b rm).expAfterPlus
        + BitVec.ofNat (f.eBits + 2) f.bias := by
  let E := f.eBits + 2
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have hC := v8CarryAfterPlus_eq_v6 f hf hmb a b ha hb rm
  have hV8sh := v8_expAfterShift_toInt f hf hmb a b ha hb
  have hV6shB := v6_expAfterShift_toInt_bounds f hf hmb a b ha hb
  have hV6plusTo := v6_finiteOf_expAfterPlus_toInt f hf hmb a b ha hb rm
  have hV6plusB := v6_finiteOf_expAfterPlus_bound f hf hmb a b ha hb rm
  have hV6plusLo : -(f.bias : Int) ≤
      (FMulV6.finiteOf f a b rm).expAfterPlus.toInt := by
    rw [hV6plusTo]
    by_cases hc : v6CarryAfterPlus f a b rm = true
    · simp only [hc, ite_true]
      have h := hV6shB.1
      omega
    · have hcf : v6CarryAfterPlus f a b rm = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ite_false]
      have h := hV6shB.1
      omega
  have hBto := ofNat_eBits_add_two_bias_toInt f hf
  have hOneE : (BitVec.ofNat E 1).toInt = 1 := by
    dsimp [E]
    exact ofNat_eBits_add_two_one_toInt f hf
  have hV8fin := v8_finiteOf_expAfterPlus_eq f a b rm
  have hsign := toInt_signExtend_of_le (w := f.eBits + 1) (v := E)
    (by omega) (by dsimp [E]; omega)
    (FMulV6.finiteOf f a b rm).expAfterPlus
  have hRadd : (BitVec.signExtend E (FMulV6.finiteOf f a b rm).expAfterPlus
        + BitVec.ofNat E f.bias).toInt =
      (FMulV6.finiteOf f a b rm).expAfterPlus.toInt + (f.bias : Int) := by
    have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
        (BitVec.signExtend E (FMulV6.finiteOf f a b rm).expAfterPlus).toInt +
          (BitVec.ofNat E f.bias).toInt := by
      rw [hsign, hBto, hhalf]
      omega
    have hhi : (BitVec.signExtend E
          (FMulV6.finiteOf f a b rm).expAfterPlus).toInt +
          (BitVec.ofNat E f.bias).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
      rw [hsign, hBto, hhalf]
      omega
    rw [toInt_add_of_range_local hwE _ _ hlo hhi, hsign, hBto]
  apply BitVec.eq_of_toInt_eq
  rw [hV8fin, hC]
  by_cases hc : v6CarryAfterPlus f a b rm = true
  · simp only [hc, ite_true]
    rw [hRadd]
    have hL : (FMulV8.expMulAdjAfterShiftOf f a b + BitVec.ofNat E 1).toInt =
        ((FMulV6.expMulAdjAfterShiftOf f a b).toInt + (f.bias : Int)) + 1 := by
      have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
          (FMulV8.expMulAdjAfterShiftOf f a b).toInt +
            (BitVec.ofNat E 1).toInt := by
        rw [hOneE]
        have h := hV6shB.1
        have h' := hV6shB.2
        rw [hV8sh]
        omega
      have hhi : (FMulV8.expMulAdjAfterShiftOf f a b).toInt +
            (BitVec.ofNat E 1).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
        rw [hOneE]
        have h := hV6shB.2
        rw [hV8sh]
        omega
      rw [toInt_add_of_range_local hwE _ _ hlo hhi, hV8sh, hOneE]
    have hV6p : (FMulV6.finiteOf f a b rm).expAfterPlus.toInt =
        (FMulV6.expMulAdjAfterShiftOf f a b).toInt + 1 := by
      have h := hV6plusTo
      simp only [hc, ite_true] at h
      exact h
    rw [hL, hV6p]
    omega
  · have hcf : v6CarryAfterPlus f a b rm = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    rw [hRadd]
    have hV6p : (FMulV6.finiteOf f a b rm).expAfterPlus.toInt =
        (FMulV6.expMulAdjAfterShiftOf f a b).toInt := by
      have h := hV6plusTo
      simp only [hcf, Bool.false_eq_true, ite_false] at h
      omega
    rw [hV8sh, hV6p]

private theorem v8_finiteOf_expAfterPlus_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    (FMulV8.finiteOf f a b rm).expAfterPlus.toInt =
      (FMulV6.finiteOf f a b rm).expAfterPlus.toInt + (f.bias : Int) := by
  let E := f.eBits + 2
  have hwE : 1 ≤ E := by dsimp [E]; omega
  have hhalf : ((2 ^ (E - 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    dsimp [E]
    exact pow_eBits_add_one_int f hf
  have hb0 : (0 : Int) ≤ (f.bias : Int) := by
    have h : 0 ≤ f.bias := Nat.zero_le _
    exact_mod_cast h
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have hbounds := v6_finiteOf_expAfterPlus_bounds f hf hmb a b ha hb rm
  have hBto := ofNat_eBits_add_two_bias_toInt f hf
  have hsign := toInt_signExtend_of_le (w := f.eBits + 1) (v := E)
    (by omega) (by dsimp [E]; omega)
    (FMulV6.finiteOf f a b rm).expAfterPlus
  have hRel := v8_expAfterPlus_eq f hf hmb a b ha hb rm
  have hlo : -((2 ^ (E - 1) : Nat) : Int) ≤
      (BitVec.signExtend E (FMulV6.finiteOf f a b rm).expAfterPlus).toInt +
        (BitVec.ofNat E f.bias).toInt := by
    rw [hsign, hBto, hhalf]
    omega
  have hhi : (BitVec.signExtend E (FMulV6.finiteOf f a b rm).expAfterPlus).toInt +
        (BitVec.ofNat E f.bias).toInt < ((2 ^ (E - 1) : Nat) : Int) := by
    rw [hsign, hBto, hhalf]
    omega
  have hto := congrArg BitVec.toInt hRel
  rw [toInt_add_of_range_local hwE _ _ hlo hhi, hsign, hBto] at hto
  exact hto

private theorem overflowOf_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FMulV8.overflowOf f a b rm = FMulV6.overflowOf f a b rm := by
  unfold FMulV8.overflowOf FMulV6.overflowOf
  have hV8 := v8_finiteOf_expAfterPlus_toInt f hf hmb a b ha hb rm
  have heMax : f.eMax = (f.bias : Int) := rfl
  apply decide_eq_decide.mpr
  rw [hV8, heMax]
  constructor <;> intro h <;> omega

private theorem finiteOf_resManFinal_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    (FMulV8.finiteOf f a b rm).resManFinal =
      (FMulV6.finiteOf f a b rm).resManFinal := by
  have hres := resManAfterShift_eq_v6 f hf hmb a b ha hb
  have hround := roundAfterShift_eq_v6 f hf hmb a b ha hb
  have hsticky := stickyAfterShift_eq_v6 f hf hmb a b ha hb
  unfold FMulV8.finiteOf FMulV6.finiteOf
  rw [hres, hround, hsticky]

private theorem expField_eq_of_bounds (f : Format) (hf : f.Valid)
    (x6 : BitVec (f.eBits + 1)) (x8 : BitVec (f.eBits + 2))
    (hInt : x8.toInt = x6.toInt + (f.bias : Int))
    (hLo : -(f.bias : Int) ≤ x6.toInt)
    (hHi : x6.toInt ≤ (f.bias : Int)) :
    BitVec.setWidth f.eBits x8 =
      ((x6 + BitVec.ofNat (f.eBits + 1) f.bias).extractLsb' 0 f.eBits) := by
  have hhalfBits : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 :=
    pow_eBits_int f hf
  have hpowE1 := pow_eBits_add_one_int f hf
  have he2 : 2 ≤ f.eBits := hf.1
  have hhalf1 : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega]
    exact hhalfBits
  let y := x6 + BitVec.ofNat (f.eBits + 1) f.bias
  have hw1 : 1 ≤ f.eBits + 1 := by omega
  have hB1to : (BitVec.ofNat (f.eBits + 1) f.bias).toInt = (f.bias : Int) := by
    apply toInt_ofNat_small_local (w := f.eBits + 1)
    · omega
    · rw [show f.eBits + 1 - 1 = f.eBits by omega]
      rw [pow_eBits_eq_two_bias_add_two_local f hf]
      omega
  have hyInt : y.toInt = x6.toInt + (f.bias : Int) := by
    dsimp [y]
    rw [toInt_add_of_range_local hw1 _ _ (by rw [hB1to, hhalf1]; omega)
      (by rw [hB1to, hhalf1]; omega), hB1to]
  have hx8nonneg : 0 ≤ x8.toInt := by rw [hInt]; omega
  have hx8ltE : x8.toInt < ((2 ^ (f.eBits + 2) : Nat) : Int) := by
    have hmono : ((2 ^ f.eBits : Nat) : Int) < ((2 ^ (f.eBits + 2) : Nat) : Int) := by
      have hnat : 2 ^ f.eBits < 2 ^ (f.eBits + 2) :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      exact_mod_cast hnat
    rw [hInt]
    omega
  have hx8nat : x8.toNat = x8.toInt.toNat :=
    toNat_of_toInt_nonneg_lt_local x8 hx8nonneg hx8ltE
  have hx8natS : x8.toNat = (x6.toInt + (f.bias : Int)).toNat := by
    rw [hx8nat, hInt]
  have hyNonneg : 0 ≤ y.toInt := by rw [hyInt]; omega
  have hyLt : y.toInt < ((2 ^ (f.eBits + 1) : Nat) : Int) := by
    rw [hyInt]
    rw [show ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 by
      exact hpowE1]
    omega
  have hyNat : y.toNat = y.toInt.toNat :=
    toNat_of_toInt_nonneg_lt_local y hyNonneg hyLt
  have hyNatS : y.toNat = (x6.toInt + (f.bias : Int)).toNat := by
    rw [hyNat, hyInt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hx8natS, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    hyNatS]

private theorem finiteResult_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FMulV8.finiteResult f a b rm = FMulV6.finiteResult f a b rm := by
  have hOv := overflowOf_eq_v6 f hf hmb a b ha hb rm
  have hMan := finiteOf_resManFinal_eq_v6 f hf hmb a b ha hb rm
  have hExp := v8_finiteOf_expAfterPlus_toInt f hf hmb a b ha hb rm
  have hV6b := v6_finiteOf_expAfterPlus_bounds f hf hmb a b ha hb rm
  unfold FMulV8.finiteResult FMulV6.finiteResult
  rw [hOv]
  by_cases hov : FMulV6.overflowOf f a b rm = true
  · simp only [hov, ite_true]
  · have hovf : FMulV6.overflowOf f a b rm = false := Bool.eq_false_iff.mpr hov
    simp only [hovf, Bool.false_eq_true, ite_false]
    rw [hMan]
    have hnot : ¬ f.eMax < (FMulV6.finiteOf f a b rm).expAfterPlus.toInt := by
      have h := hovf
      unfold FMulV6.overflowOf at h
      exact of_decide_eq_false h
    have heMax : f.eMax = (f.bias : Int) := rfl
    have hHi : (FMulV6.finiteOf f a b rm).expAfterPlus.toInt ≤ (f.bias : Int) := by
      omega
    have hfield := expField_eq_of_bounds f hf
      (FMulV6.finiteOf f a b rm).expAfterPlus
      (FMulV8.finiteOf f a b rm).expAfterPlus hExp hV6b.1 hHi
    rw [hfield]

private theorem isZero_not_isInf (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isZero x = true) : f.isInf x = false := by
  unfold Format.isZero at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, hm⟩ := h
  have hne : (f.expField x).toNat ≠ 2 ^ f.eBits - 1 := by
    have hpos : 2 ^ f.eBits - 1 ≠ 0 := by
      have h2 := pow_two_ge_two f.eBits hf.1
      omega
    omega
  unfold Format.isInf
  simp [hne]

private theorem isZero_not_isNaN (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isZero x = true) : f.isNaN x = false := by
  unfold Format.isZero at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, hm⟩ := h
  have hne : (f.expField x).toNat ≠ 2 ^ f.eBits - 1 := by
    have hpos : 2 ^ f.eBits - 1 ≠ 0 := by
      have h2 := pow_two_ge_two f.eBits hf.1
      omega
    omega
  unfold Format.isNaN
  simp [hne]

private theorem isInf_not_isZero (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isInf x = true) : f.isZero x = false := by
  unfold Format.isInf at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, hm⟩ := h
  have hne : (f.expField x).toNat ≠ 0 := by
    have hpos : 2 ^ f.eBits - 1 ≠ 0 := by
      have h2 := pow_two_ge_two f.eBits hf.1
      omega
    omega
  unfold Format.isZero
  simp [hne]

private theorem isInf_not_isNaN (f : Format) (_hf : f.Valid) (x : BitVec f.width)
    (h : f.isInf x = true) : f.isNaN x = false := by
  unfold Format.isInf at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, hm⟩ := h
  unfold Format.isNaN
  simp [hm]

private theorem isNaN_not_isZero (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isNaN x = true) : f.isZero x = false := by
  unfold Format.isNaN at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, hm⟩ := h
  have hne : (f.expField x).toNat ≠ 0 := by
    have hpos : 2 ^ f.eBits - 1 ≠ 0 := by
      have h2 := pow_two_ge_two f.eBits hf.1
      omega
    omega
  unfold Format.isZero
  simp [hne]

private theorem isNaN_not_isInf (f : Format) (_hf : f.Valid) (x : BitVec f.width)
    (h : f.isNaN x = true) : f.isInf x = false := by
  unfold Format.isNaN at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨he, hm⟩ := h
  unfold Format.isInf
  simp [hm]

private theorem v8_select_eq_v4 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (sign : Bool) (rm : RoundingMode)
    (finite : BitVec f.width) :
    FMulV8.select f a b sign finite = FMulV4.select f a b sign rm finite := by
  unfold FMulV8.select FMulV4.select
  by_cases hza : f.isZero a = true
  · have hnia := isZero_not_isNaN f hf a hza
    have hiia := isZero_not_isInf f hf a hza
    by_cases hnb : f.isNaN b = true
    · simp [hza, hnb, hnia]
    · have hnbf : f.isNaN b = false := Bool.eq_false_iff.mpr hnb
      by_cases hib : f.isInf b = true
      · simp [hza, hnb, hib, hnia, hiia]
      · have hibf : f.isInf b = false := Bool.eq_false_iff.mpr hib
        simp [hza, hnb, hibf, hnia, hiia]
  · have hzaf : f.isZero a = false := Bool.eq_false_iff.mpr hza
    by_cases hia : f.isInf a = true
    · have hnaa := isInf_not_isNaN f hf a hia
      by_cases hnb : f.isNaN b = true
      · simp [hzaf, hia, hnaa, hnb]
      · have hnbf : f.isNaN b = false := Bool.eq_false_iff.mpr hnb
        by_cases hzb : f.isZero b = true
        · simp [hzaf, hia, hnaa, hnb, hzb]
        · have hzbf : f.isZero b = false := Bool.eq_false_iff.mpr hzb
          simp [hzaf, hia, hnaa, hnb, hzbf]
    · have hiaf : f.isInf a = false := Bool.eq_false_iff.mpr hia
      by_cases hna : f.isNaN a = true
      · simp [hzaf, hiaf, hna]
      · have hnaf : f.isNaN a = false := Bool.eq_false_iff.mpr hna
        by_cases hzb : f.isZero b = true
        · have hnb := isZero_not_isNaN f hf b hzb
          have hib := isZero_not_isInf f hf b hzb
          simp [hzaf, hiaf, hnaf, hzb, hnb, hib]
        · have hzbf : f.isZero b = false := Bool.eq_false_iff.mpr hzb
          by_cases hib : f.isInf b = true
          · have hnb := isInf_not_isNaN f hf b hib
            simp [hzaf, hiaf, hnaf, hzbf, hib, hnb]
          · have hibf : f.isInf b = false := Bool.eq_false_iff.mpr hib
            by_cases hnb : f.isNaN b = true
            · simp [hzaf, hiaf, hnaf, hzbf, hibf, hnb]
            · have hnbf : f.isNaN b = false := Bool.eq_false_iff.mpr hnb
              simp [hzaf, hiaf, hnaf, hzbf, hibf, hnbf]

private theorem tinyAfterRound_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FMulV8.tinyAfterRoundOf f a b rm = FMulV6.tinyAfterRoundOf f a b rm := by
  have hAdj := v8_expMulAdj_toInt f hf hmb a b ha hb
  have hflds := step3_mul_fields_eq f a b ha hb
  simp only [FMulV8.tinyAfterRoundOf, FMulV6.tinyAfterRoundOf]
  rw [hAdj, hflds.1, hflds.2.1, hflds.2.2]
  have hlt : decide ((FMulV6.step3Of f a b).expMulAdj.toInt + (f.bias : Int) < 0)
      = decide ((FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin - 1) := by
    apply decide_eq_decide.mpr
    rw [eMin_eq_local]
    omega
  have hgt : decide (0 < (FMulV6.step3Of f a b).expMulAdj.toInt + (f.bias : Int))
      = decide (f.eMin - 1 < (FMulV6.step3Of f a b).expMulAdj.toInt) := by
    apply decide_eq_decide.mpr
    rw [eMin_eq_local]
    omega
  rw [hlt, hgt]

private theorem flags_eq_v6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (tm : TininessMode) :
    FMulV8.flags f a b rm tm = FMulV6.flags f a b rm tm := by
  have hOv := overflowOf_eq_v6 f hf hmb a b ha hb rm
  have hRound := roundAfterShift_eq_v6 f hf hmb a b ha hb
  have hSticky := stickyAfterShift_eq_v6 f hf hmb a b ha hb
  have hTinyB := outputSubnormal_eq_v6 f hf hmb a b ha hb
  have hTinyA := tinyAfterRound_eq_v6 f hf hmb a b ha hb rm
  simp only [FMulV8.flags, FMulV6.flags, FMulV8.tinyAfterShiftOf,
    FMulV6.tinyAfterShiftOf, FMulV8.outputSubnormalOf]
  rw [hOv, hRound, hSticky, hTinyB]
  cases tm <;> simp [hTinyA]

private theorem finiteB_true_of_not_special (f : Format) (x : BitVec f.width)
    (hz : f.isZero x = false) (hi : f.isInf x = false)
    (hn : f.isNaN x = false) : f.isFiniteNonzeroB x = true := by
  unfold Format.isFiniteNonzeroB
  simp [hz, hi, hn]

private theorem special_or_of_finiteB_false (f : Format) (x : BitVec f.width)
    (h : f.isFiniteNonzeroB x = false) :
    (f.isZero x || f.isInf x || f.isNaN x) = true := by
  unfold Format.isFiniteNonzeroB at h
  by_cases hz : f.isZero x = true
  · simp [hz]
  · by_cases hi : f.isInf x = true
    · simp [hi]
    · by_cases hn : f.isNaN x = true
      · simp [hn]
      · exfalso
        have hzf : f.isZero x = false := Bool.eq_false_iff.mpr hz
        have hif : f.isInf x = false := Bool.eq_false_iff.mpr hi
        have hnf : f.isNaN x = false := Bool.eq_false_iff.mpr hn
        simp [hzf, hif, hnf] at h

private theorem v8_select_irrelevant_of_not_both_finite (f : Format)
    (hf : f.Valid) (a b : BitVec f.width) (sign : Bool)
    (x y : BitVec f.width)
    (hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false) :
    FMulV8.select f a b sign x = FMulV8.select f a b sign y := by
  unfold FMulV8.select
  by_cases hza : f.isZero a = true
  · simp [hza]
  · have hzaf : f.isZero a = false := Bool.eq_false_iff.mpr hza
    by_cases hia : f.isInf a = true
    · simp [hzaf, hia]
    · have hiaf : f.isInf a = false := Bool.eq_false_iff.mpr hia
      by_cases hna : f.isNaN a = true
      · simp [hzaf, hiaf, hna]
      · have hnaf : f.isNaN a = false := Bool.eq_false_iff.mpr hna
        have haB : f.isFiniteNonzeroB a = true :=
          finiteB_true_of_not_special f a hzaf hiaf hnaf
        have hbB : f.isFiniteNonzeroB b = false := by
          by_cases hb : f.isFiniteNonzeroB b = true
          · exfalso
            have : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true := by
              simp [haB, hb]
            rw [this] at hfin
            exact Bool.noConfusion hfin
          · exact Bool.eq_false_iff.mpr hb
        have hbs := special_or_of_finiteB_false f b hbB
        rw [Bool.or_eq_true, Bool.or_eq_true] at hbs
        rcases hbs with (hzb | hib) | hnb
        · simp [hzaf, hiaf, hnaf, hzb]
        · have hzbf := isInf_not_isZero f hf b hib
          simp [hzaf, hiaf, hnaf, hzbf, hib]
        · have hzbf := isNaN_not_isZero f hf b hnb
          have hibf := isNaN_not_isInf f hf b hnb
          simp [hzaf, hiaf, hnaf, hzbf, hibf, hnb]

private theorem flags_eq_v6_nonfinite (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode)
    (hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false) :
    FMulV8.flags f a b rm tm = FMulV6.flags f a b rm tm := by
  unfold FMulV8.flags FMulV6.flags
  simp [hfin]

private theorem FMulV8_eq_FMulV6 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FMulV8 f a b rm tm = FMulV6 f a b rm tm := by
  simp only [FMulV8, FMulV6]
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · have hfinA : f.isFiniteNonzeroB a = true :=
      (Bool.and_eq_true_iff.mp hfin).1
    have hfinB : f.isFiniteNonzeroB b = true :=
      (Bool.and_eq_true_iff.mp hfin).2
    have ha : f.isFiniteNonzero a :=
      (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
    have hb : f.isFiniteNonzero b :=
      (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
    have hSel := v8_select_eq_v4 f hf a b (FMulV3.specSign f a b) rm
      (FMulV8.finiteResult f a b rm)
    have hRes := finiteResult_eq_v6 f hf hmb a b ha hb rm
    have hFl := flags_eq_v6 f hf hmb a b ha hb rm tm
    rw [hSel, hRes, hFl]
  · have hfinF : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfin
    have hSel := v8_select_eq_v4 f hf a b (FMulV3.specSign f a b) rm
      (FMulV8.finiteResult f a b rm)
    have hI := v8_select_irrelevant_of_not_both_finite f hf a b
      (FMulV3.specSign f a b)
      (FMulV8.finiteResult f a b rm) (FMulV6.finiteResult f a b rm) hfinF
    have hV4I : FMulV4.select f a b (FMulV3.specSign f a b) rm
          (FMulV8.finiteResult f a b rm) =
        FMulV4.select f a b (FMulV3.specSign f a b) rm
          (FMulV6.finiteResult f a b rm) := by
      rw [← v8_select_eq_v4 f hf a b (FMulV3.specSign f a b) rm
            (FMulV8.finiteResult f a b rm),
          ← v8_select_eq_v4 f hf a b (FMulV3.specSign f a b) rm
            (FMulV6.finiteResult f a b rm)]
      exact hI
    have hFl := flags_eq_v6_nonfinite f hf a b rm tm hfinF
    rw [hSel, hV4I, hFl]

theorem FMulV8_correct : FMulV8_correct_statement := by
  unfold FMulV8_correct_statement
  intro f hf hm a b rm tm
  have hmb : f.mBits < f.bias := by
    have hm1 : 1 ≤ f.mBits := hf.2
    omega
  unfold FMulV8.spec
  rw [FMulV8_eq_FMulV6 f hf hmb a b rm tm, FMulV6_correct f hf hm a b rm tm]

end Fpu
