import Fpu.FMul.Impl.FMulV7
import Fpu.FMul.Spec.FMulV7Spec
import Fpu.FMul.Proof.FMulV6Proof
import Fpu.FMul.Proof.FMulV3Proof
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 2000000

namespace Fpu

private theorem pow_eBits_eq_two_bias_add_two_local (f : Format) (hf : f.Valid) :
    2 ^ f.eBits = 2 * f.bias + 2 := by
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have h := pow_two_eq_two_mul_pred f.eBits he1
  have hb := Nat.one_le_two_pow (n := f.eBits - 1)
  unfold Format.bias
  omega

private theorem pow_eBits_add_one_eq_local (f : Format) (hf : f.Valid) :
    2 ^ (f.eBits + 1) = 4 * f.bias + 4 := by
  have h := pow_eBits_eq_two_bias_add_two_local f hf
  rw [Nat.pow_succ, h]
  omega

private theorem pow_eBits_minus_two_eq_local (f : Format) (hf : f.Valid) :
    ((2 ^ f.eBits - 2 : Nat) : Int) = 2 * (f.bias : Int) := by
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hge := pow_two_ge_two f.eBits hf.1
  have hsubI := Int.ofNat_sub (m := 2) (n := 2 ^ f.eBits)
    (by omega : 2 ≤ 2 ^ f.eBits)
  have hcast : ((2 ^ f.eBits : Nat) : Int) =
      2 * (f.bias : Int) + 2 := by exact_mod_cast hpowE
  rw [hsubI, hcast]
  omega
private theorem pow_two_intCast_mul_nat_local (w : Nat) (hw : 1 ≤ w) :
    ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
  have h := pow_two_eq_two_mul_pred w hw
  rw [h]
  simp [Int.natCast_mul]

private theorem zeroExtend_toNat_eq_local {w v : Nat} (h : w ≤ v) (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  calc
    x.toNat < 2 ^ w := x.isLt
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h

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

private theorem mantAfterPlus_toNat_local (f : Format) (r : BitVec f.mBits)
    (inc : Bool) :
    (FMulV2.mantAfterPlus f r inc).toNat =
      r.toNat + (if inc then 1 else 0) := by
  unfold FMulV2.mantAfterPlus
  let x := BitVec.zeroExtend (f.mBits + 1) r
  let y := BitVec.ofNat (f.mBits + 1) (if inc then 1 else 0)
  have hze : x.toNat = r.toNat := by
    dsimp [x]
    apply zeroExtend_toNat_eq_local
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

private theorem bias_add_one_eq_pow (f : Format) (_hf : f.Valid) :
    (2 ^ (f.eBits - 1) : Nat) = f.bias + 1 := by
  unfold Format.bias
  have h := Nat.one_le_two_pow (n := f.eBits - 1)
  omega

private theorem normMan_eq_mul_shift (f : Format) (_hf : f.Valid)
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

private theorem normMan_shift_lt (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hsub : FMulV3.isSubnormalField f e m = true) :
    m.toNat * 2 ^ FMulV3.manLeftShiftOf f m < 2 ^ (f.mBits + 1) := by
  rw [← normMan_eq_mul_shift f hf e m hsub]
  exact (FMulV3.normMan_bounds f hf e m).2

private theorem expUnbiasedOf_toInt_subnormal (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hsub : FMulV3.isSubnormalField f e m = true) :
    (FMulV3.expUnbiasedOf f e m).toInt = f.eMin := by
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have hb := bias_add_one_eq_pow f hf
  have hbI : ((2 ^ (f.eBits - 1) : Nat) : Int) = (f.bias : Int) + 1 := by
    exact_mod_cast hb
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

private theorem manAActualOf_toNat (f : Format) (x : BitVec f.width) :
    (FMulV6.manAActualOf f x).toNat =
      if FMulV3.isSubnormalField f (f.expField x) (f.manField x) then
        (f.manField x).toNat
      else
        2 ^ f.mBits + (f.manField x).toNat := by
  unfold FMulV6.manAActualOf FMulV6.isSubnormalA
  by_cases hsub : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = true
  · rw [ite_eq_left hsub, ite_eq_left hsub]
    rw [zeroExtend_toNat_eq_local (by omega : f.mBits ≤ f.mBits + 1)]
  · have hnot : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false :=
      Bool.eq_false_iff.mpr hsub
    rw [ite_eq_right (by simp [hnot]), ite_eq_right (by simp [hnot])]
    rw [BitVec.toNat_add_of_lt]
    · rw [zeroExtend_toNat_eq_local (by omega : f.mBits ≤ f.mBits + 1)]
      rw [BitVec.toNat_ofNat]
      have hm := (f.manField x).isLt
      have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
        have h2 := Nat.pow_succ 2 f.mBits
        have hp := Nat.two_pow_pos f.mBits
        omega
      have hmod : 2 ^ f.mBits % 2 ^ (f.mBits + 1) = 2 ^ f.mBits :=
        Nat.mod_eq_of_lt hpow
      rw [hmod]
      omega
    · rw [zeroExtend_toNat_eq_local (by omega : f.mBits ≤ f.mBits + 1),
        BitVec.toNat_ofNat]
      have hm := (f.manField x).isLt
      have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
        have h2 := Nat.pow_succ 2 f.mBits
        have hp := Nat.two_pow_pos f.mBits
        omega
      have hmod : 2 ^ f.mBits % 2 ^ (f.mBits + 1) = 2 ^ f.mBits :=
        Nat.mod_eq_of_lt hpow
      rw [hmod]
      omega

private theorem manBActualOf_toNat (f : Format) (x : BitVec f.width) :
    (FMulV6.manBActualOf f x).toNat =
      if FMulV3.isSubnormalField f (f.expField x) (f.manField x) then
        (f.manField x).toNat
      else
        2 ^ f.mBits + (f.manField x).toNat := by
  unfold FMulV6.manBActualOf FMulV6.isSubnormalB
  by_cases hsub : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = true
  · rw [ite_eq_left hsub, ite_eq_left hsub]
    rw [zeroExtend_toNat_eq_local (by omega : f.mBits ≤ f.mBits + 1)]
  · have hnot : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false :=
      Bool.eq_false_iff.mpr hsub
    rw [ite_eq_right (by simp [hnot]), ite_eq_right (by simp [hnot])]
    rw [BitVec.toNat_add_of_lt]
    · rw [zeroExtend_toNat_eq_local (by omega : f.mBits ≤ f.mBits + 1)]
      rw [BitVec.toNat_ofNat]
      have hm := (f.manField x).isLt
      have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
        have h2 := Nat.pow_succ 2 f.mBits
        have hp := Nat.two_pow_pos f.mBits
        omega
      have hmod : 2 ^ f.mBits % 2 ^ (f.mBits + 1) = 2 ^ f.mBits :=
        Nat.mod_eq_of_lt hpow
      rw [hmod]
      omega
    · rw [zeroExtend_toNat_eq_local (by omega : f.mBits ≤ f.mBits + 1),
        BitVec.toNat_ofNat]
      have hm := (f.manField x).isLt
      have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
        have h2 := Nat.pow_succ 2 f.mBits
        have hp := Nat.two_pow_pos f.mBits
        omega
      have hmod : 2 ^ f.mBits % 2 ^ (f.mBits + 1) = 2 ^ f.mBits :=
        Nat.mod_eq_of_lt hpow
      rw [hmod]
      omega

private theorem mulOf_toNat (f : Format) (a b : BitVec f.width) :
    (FMulV6.mulOf f a b).toNat =
      (FMulV6.manAActualOf f a).toNat *
        (FMulV6.manBActualOf f b).toNat := by
  unfold FMulV6.mulOf
  exact FMulV3.mulOf_toNat f (FMulV6.manAActualOf f a)
    (FMulV6.manBActualOf f b)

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

private theorem expMulOf_toInt (f : Format) (hf : f.Valid)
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
  have hAb : f.eMin ≤ uA.toInt ∧ uA.toInt ≤ (f.bias : Int) := by
    dsimp [uA]
    exact expUnbiasedOf_toInt_bounds f hf hmb a ha
  have hBb : f.eMin ≤ uB.toInt ∧ uB.toInt ≤ (f.bias : Int) := by
    dsimp [uB]
    exact expUnbiasedOf_toInt_bounds f hf hmb b hb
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



/-- Step-3 shared fields of V7 and V6 agree. -/
theorem FMulV7.step3_shared (f : Format) (a b : BitVec f.width) :
    let v7 := FMulV7.step3Of f a b
    let v6 := FMulV6.step3Of f a b
    v7.expMulAdj = v6.expMulAdj ∧ v7.resMan = v6.resMan ∧
      v7.roundBit = v6.roundBit ∧ v7.stickyBit = v6.stickyBit := by
  simp [FMulV7.step3Of, FMulV6.step3Of, FMulV7.mulLeftShiftedOf,
    FMulV7.expMulAfterLeftShiftOf, FMulV6.mulLeftShiftedOf, FMulV6.expMulAfterLeftShiftOf]

/-- A signed `Int` in the range of a bit-vector width has its exact unsigned
value after conversion. -/
private theorem toNat_ofInt_of_range_local {w : Nat} (x : Int)
    (h0 : 0 ≤ x) (hlt : x < ((2 ^ w : Nat) : Int)) :
    (BitVec.ofInt w x).toNat = x.toNat := by
  rw [BitVec.toNat_ofInt]
  have hmod : x % ((2 ^ w : Nat) : Int) = x :=
    Int.emod_eq_of_lt h0 hlt
  rw [hmod]

/-- The V6 adjusted exponent after undoing a subnormal left shift, at width
`eBits + 2`. -/
private theorem expAdjustedOf_toInt_bounds (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    2 * f.eMin - (f.mBits : Int) ≤ (FMulV6.expMulAfterLeftShiftOf f a b).toInt ∧
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt ≤ 2 * (f.bias : Int) := by
  have hmb : f.mBits < f.bias := by omega
  let uA := FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)
  let uB := FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)
  let em := FMulV6.expMulOf f a b
  let shift := FMulV6.manLeftShiftOf f a b
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have hem : em.toInt = uA.toInt + uB.toInt := by
    dsimp [em, uA, uB]
    exact expMulOf_toInt f hf hmb a b ha hb
  have hAb : f.eMin ≤ uA.toInt ∧ uA.toInt ≤ (f.bias : Int) := by
    dsimp [uA]
    exact expUnbiasedOf_toInt_bounds f hf hmb a ha
  have hBb : f.eMin ≤ uB.toInt ∧ uB.toInt ≤ (f.bias : Int) := by
    dsimp [uB]
    exact expUnbiasedOf_toInt_bounds f hf hmb b hb
  have hlowMul : 2 * f.eMin ≤ em.toInt := by rw [hem]; omega
  rw [eMin_eq_local] at hlowMul
  have hhiMul : em.toInt ≤ 2 * (f.bias : Int) := by rw [hem]; omega
  have hshiftle : shift ≤ f.mBits := by
    dsimp [shift, FMulV6.manLeftShiftOf]
    split
    · unfold FMulV3.manLeftShiftOf
      split <;> omega
    · unfold FMulV3.manLeftShiftOf
      split <;> omega
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowE1 := pow_eBits_add_one_eq_local f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpowE
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpowE1
  have hshiftlt : shift < 2 ^ (f.eBits + 1) := by
    have hle : shift ≤ f.mBits := hshiftle
    omega
  have hsign : (BitVec.signExtend (f.eBits + 2) em).toInt = em.toInt := by
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) em
  have hshiftInt : (BitVec.ofNat (f.eBits + 2) shift).toInt = (shift : Int) := by
    exact toInt_ofNat_small_local (w := f.eBits + 2) (by omega) hshiftlt
  unfold FMulV6.expMulAfterLeftShiftOf
  dsimp only
  by_cases hsub : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true
  · rw [ite_eq_left hsub]
    have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
        (BitVec.signExtend (f.eBits + 2) em).toInt
          - (BitVec.ofNat (f.eBits + 2) shift).toInt := by
      rw [hsign, hshiftInt, show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1I]
      omega
    have hhi : (BitVec.signExtend (f.eBits + 2) em).toInt
          - (BitVec.ofNat (f.eBits + 2) shift).toInt <
        ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
      rw [hsign, hshiftInt, show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1I]
      omega
    rw [toInt_sub_of_range_local (w := f.eBits + 2) (by omega)
      (BitVec.signExtend (f.eBits + 2) em)
      (BitVec.ofNat (f.eBits + 2) shift) hlo hhi, hsign, hshiftInt]
    constructor
    · -- lower bound for the shifted exponent
      have hshiftleI : (shift : Int) ≤ (f.mBits : Int) := by exact_mod_cast hshiftle
      omega
    · omega
  · have hnot : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false :=
      Bool.eq_false_iff.mpr hsub
    rw [ite_eq_right (by simp [hnot])]
    rw [hsign]
    constructor <;> omega


/-- The V7 step-3 `outputSubnormal` and `rightShift` are computed from the
pre-carry adjusted exponent, exactly as in the Scala. -/
private theorem step3_outputSubnormal_formula (f : Format) (a b : BitVec f.width) :
    let carry := (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1)
    let E := (FMulV6.expMulAfterLeftShiftOf f a b).toInt
    (FMulV7.step3Of f a b).outputSubnormal =
      if carry then decide (E < -(f.bias : Int))
      else decide (E < 1 - (f.bias : Int)) := by
  simp [FMulV7.step3Of, FMulV7.mulLeftShiftedOf, FMulV7.expMulAfterLeftShiftOf,
    FMulV6.mulLeftShiftedOf, FMulV6.expMulAfterLeftShiftOf]

private theorem step3_rightShift_formula (f : Format) (a b : BitVec f.width) :
    let carry := (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1)
    let E := (FMulV6.expMulAfterLeftShiftOf f a b).toInt
    (FMulV7.step3Of f a b).rightShift =
      if carry then BitVec.ofInt f.eBits (-(f.bias : Int) - E)
      else BitVec.ofInt f.eBits (1 - (f.bias : Int) - E) := by
  simp [FMulV7.step3Of, FMulV7.mulLeftShiftedOf, FMulV7.expMulAfterLeftShiftOf,
    FMulV6.mulLeftShiftedOf, FMulV6.expMulAfterLeftShiftOf]

/-- The V6 step-3 exponent after rounding-carry adjustment, as an integer. -/
private theorem step3_expMulAdj_toInt (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV6.step3Of f a b).expMulAdj.toInt =
      (FMulV6.expMulAfterLeftShiftOf f a b).toInt +
        (if (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) then 1 else 0) := by
  let E := (FMulV6.expMulAfterLeftShiftOf f a b).toInt
  let carry := (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1)
  have hE := expAdjustedOf_toInt_bounds f hf hm a b ha hb
  have hElo : 2 * f.eMin - (f.mBits : Int) ≤ E := hE.1
  have hEhi : E ≤ 2 * (f.bias : Int) := hE.2
  have hmI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
  rw [eMin_eq_local] at hElo
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast pow_eBits_add_one_eq_local f hf
  have hbnonneg : (0 : Int) ≤ (f.bias : Int) := by exact_mod_cast Nat.zero_le f.bias
  have hstep : (FMulV6.step3Of f a b).expMulAdj =
      if carry then FMulV6.expMulAfterLeftShiftOf f a b + BitVec.ofNat (f.eBits + 2) 1
      else FMulV6.expMulAfterLeftShiftOf f a b := by
    simp [FMulV6.step3Of, carry]
  by_cases hc : carry = true
  · rw [hstep, ite_eq_left hc]
    have h1 : (BitVec.ofNat (f.eBits + 2) 1).toInt = (1 : Int) := by
      apply toInt_ofNat_small_local (w := f.eBits + 2) (by omega)
      have hpos : (2 ^ (f.eBits + 1) : Nat) = 4 * f.bias + 4 :=
        pow_eBits_add_one_eq_local f hf
      rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpos]
      omega
    have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
        (FMulV6.expMulAfterLeftShiftOf f a b).toInt
          + (BitVec.ofNat (f.eBits + 2) 1).toInt := by
      rw [h1, show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1I]
      omega
    have hhi : (FMulV6.expMulAfterLeftShiftOf f a b).toInt
          + (BitVec.ofNat (f.eBits + 2) 1).toInt <
        ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
      rw [h1, show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpow1I]
      omega
    rw [toInt_add_of_range_local (w := f.eBits + 2) (by omega)
      (FMulV6.expMulAfterLeftShiftOf f a b) (BitVec.ofNat (f.eBits + 2) 1) hlo hhi,
      h1]
    have hc_exp : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true := by
      simpa [carry] using hc
    have hidx : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
    have hc_elem : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = true := by
      rw [← BitVec.getLsbD_eq_getElem hidx]
      exact hc_exp
    simp [hc_elem]
  · have hcf : carry = false := Bool.eq_false_iff.mpr hc
    rw [hstep, ite_eq_right (by simp [hcf])]
    have hcf_exp : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false := by
      simpa [carry] using hcf
    have hidx : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
    have hcf_elem : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
      rw [← BitVec.getLsbD_eq_getElem hidx]
      exact hcf_exp
    simp [hcf_elem]

/-- V7 and V6 agree on the provisional subnormal-output decision for finite
nonzero operands. -/
private theorem outputSubnormal_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV7.step3Of f a b).outputSubnormal =
      FMulV6.outputSubnormalOf f a b := by
  let E := (FMulV6.expMulAfterLeftShiftOf f a b).toInt
  let carry := (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1)
  have hrel := step3_expMulAdj_toInt f hf hm a b ha hb
  unfold FMulV6.outputSubnormalOf
  rw [step3_outputSubnormal_formula]
  by_cases hc : carry = true
  · have hc_exp : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true := by
      simpa [carry] using hc
    have hidx : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
    have hc_elem : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = true := by
      rw [← BitVec.getLsbD_eq_getElem hidx]
      exact hc_exp
    simp only [hc_exp, ite_true]
    have hErel : (FMulV6.step3Of f a b).expMulAdj.toInt = E + 1 := by
      simpa [E, carry, hc_exp, hc_elem] using hrel
    rw [hErel]
    apply decide_eq_decide.mpr
    rw [eMin_eq_local]
    omega
  · have hcf : carry = false := Bool.eq_false_iff.mpr hc
    have hcf_exp : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false := by
      simpa [carry] using hcf
    have hidx : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
    have hcf_elem : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
      rw [← BitVec.getLsbD_eq_getElem hidx]
      exact hcf_exp
    simp only [hcf_exp, Bool.false_eq_true, ite_false]
    have hErel : (FMulV6.step3Of f a b).expMulAdj.toInt = E := by
      simpa [E, carry, hcf_exp, hcf_elem] using hrel
    rw [hErel]
    apply decide_eq_decide.mpr
    rw [eMin_eq_local]

/-- The V3 right-shift amount, interpreted as an unsigned integer, equals
`eMin - expMulAdj` whenever that difference is nonnegative and in range. -/
private theorem rightShiftOf_toNat_eq (f : Format) (hf : f.Valid)
    (x : BitVec (f.eBits + 2))
    (hxlt : x.toInt < f.eMin)
    (hdhi : f.eMin - x.toInt < ((2 ^ (f.eBits + 1) : Nat) : Int)) :
    (FMulV3.rightShiftOf f x).toNat = (f.eMin - x.toInt).toNat := by
  let w := f.eBits + 2
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast pow_eBits_add_one_eq_local f hf
  have hbnonneg : (0 : Int) ≤ (f.bias : Int) := by exact_mod_cast Nat.zero_le f.bias
  have hdNonneg : 0 ≤ f.eMin - x.toInt := by omega
  have hof : (BitVec.ofInt w f.eMin).toInt = f.eMin := by
    apply toInt_ofInt_of_range_local (w := w) hw f.eMin
    · rw [show w - 1 = f.eBits + 1 by dsimp [w], hpow1I, eMin_eq_local]
      omega
    · rw [show w - 1 = f.eBits + 1 by dsimp [w], hpow1I, eMin_eq_local]
      omega
  have hsub : (BitVec.ofInt w f.eMin - x).toInt = f.eMin - x.toInt := by
    have h := toInt_sub_of_range_local (w := w) hw (BitVec.ofInt w f.eMin) x
      (by
        rw [hof]
        have hpos : (0 : Int) ≤ ((2 ^ (f.eBits + 1) : Nat) : Int) := by
          exact_mod_cast Nat.zero_le _
        rw [show w - 1 = f.eBits + 1 by dsimp [w], hpow1I]
        omega)
      (by
        rw [hof]
        rw [show w - 1 = f.eBits + 1 by dsimp [w], hpow1I]
        omega)
    rw [hof] at h
    exact h
  unfold FMulV3.rightShiftOf
  change (BitVec.ofInt w f.eMin - x).toNat = (f.eMin - x.toInt).toNat
  have h0 : 0 ≤ (BitVec.ofInt w f.eMin - x).toInt := by
    rw [hsub]; exact hdNonneg
  have hlt : (BitVec.ofInt w f.eMin - x).toInt < ((2 ^ w : Nat) : Int) := by
    rw [hsub]
    have hstep : ((2 ^ (f.eBits + 1) : Nat) : Int) <
        ((2 ^ (f.eBits + 2) : Nat) : Int) := by
      have hnat : 2 ^ (f.eBits + 1) < 2 ^ (f.eBits + 2) :=
        Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
      exact_mod_cast hnat
    dsimp [w]
    calc
      f.eMin - x.toInt < ((2 ^ (f.eBits + 1) : Nat) : Int) := hdhi
      _ < ((2 ^ (f.eBits + 2) : Nat) : Int) := hstep
  have h := toNat_of_toInt_nonneg_lt_local (BitVec.ofInt w f.eMin - x) h0 hlt
  rw [h, hsub]

/-- When the V7 provisional result is subnormal, the stored `eBits`-wide
right-shift amount has the same unsigned value as the `eBits+2`-wide V6
right shift. -/
private theorem rightShift_toNat_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : (FMulV7.step3Of f a b).outputSubnormal = true) :
    (FMulV7.step3Of f a b).rightShift.toNat =
      (FMulV3.rightShiftOf f (FMulV6.step3Of f a b).expMulAdj).toNat := by
  let E := (FMulV6.expMulAfterLeftShiftOf f a b).toInt
  let carry := (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1)
  have hE := expAdjustedOf_toInt_bounds f hf hm a b ha hb
  have hrel := step3_expMulAdj_toInt f hf hm a b ha hb
  have hout := outputSubnormal_eq_v6 f hf hm a b ha hb
  have hsub6 : FMulV6.outputSubnormalOf f a b = true := by
    rw [← hout, hsub]
  unfold FMulV6.outputSubnormalOf at hsub6
  have hKlt : (FMulV6.step3Of f a b).expMulAdj.toInt < f.eMin :=
    of_decide_eq_true hsub6
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowE1 := pow_eBits_add_one_eq_local f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpowE
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) = 4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpowE1
  have hmI : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm
  have hbnonneg : (0 : Int) ≤ (f.bias : Int) := by exact_mod_cast Nat.zero_le f.bias
  have hKlow : 2 * f.eMin - (f.mBits : Int) ≤
      (FMulV6.step3Of f a b).expMulAdj.toInt := by
    by_cases hc : carry = true
    · have hidx : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
      have hc_elem : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = true := by
        rw [← BitVec.getLsbD_eq_getElem hidx]
        simpa [carry] using hc
      have hc_exp : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true := by
        simpa [carry] using hc
      have hErel : (FMulV6.step3Of f a b).expMulAdj.toInt = E + 1 := by
        simpa [E, carry, hc_exp, hc_elem] using hrel
      rw [hErel]
      omega
    · have hcf : carry = false := Bool.eq_false_iff.mpr hc
      have hidx : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
      have hcf_elem : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
        rw [← BitVec.getLsbD_eq_getElem hidx]
        simpa [carry] using hcf
      have hcf_exp : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false := by
        simpa [carry] using hcf
      have hErel : (FMulV6.step3Of f a b).expMulAdj.toInt = E := by
        simpa [E, carry, hcf_exp, hcf_elem] using hrel
      rw [hErel]
      omega
  have hdNonneg : (0 : Int) ≤ f.eMin -
      (FMulV6.step3Of f a b).expMulAdj.toInt := by omega
  have hdltBits : f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt <
      ((2 ^ f.eBits : Nat) : Int) := by
    have hlow := hKlow
    rw [eMin_eq_local] at hKlt hlow
    rw [eMin_eq_local, hpowI]
    omega
  have hdltBits1 : f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt <
      ((2 ^ (f.eBits + 1) : Nat) : Int) := by
    have hle : ((2 ^ f.eBits : Nat) : Int) ≤
        ((2 ^ (f.eBits + 1) : Nat) : Int) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    omega
  have hnat7 : (FMulV7.step3Of f a b).rightShift.toNat =
      (f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt).toNat := by
    rw [step3_rightShift_formula]
    by_cases hc : carry = true
    · have hc_exp : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true := by
        simpa [carry] using hc
      have hidx : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
      have hc_elem : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = true := by
        rw [← BitVec.getLsbD_eq_getElem hidx]
        exact hc_exp
      simp only [hc_exp, ite_true]
      have hErel : (FMulV6.step3Of f a b).expMulAdj.toInt = E + 1 := by
        simpa [E, carry, hc_exp, hc_elem] using hrel
      have hx : -(f.bias : Int) - E =
          f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt := by
        rw [hErel, eMin_eq_local]
        omega
      have h0 : 0 ≤ -(f.bias : Int) - E := by rw [hx]; exact hdNonneg
      have hlt : -(f.bias : Int) - E < ((2 ^ f.eBits : Nat) : Int) := by
        rw [hx]; exact hdltBits
      rw [toNat_ofInt_of_range_local (w := f.eBits) _ h0 hlt, hx]
    · have hcf : carry = false := Bool.eq_false_iff.mpr hc
      have hcf_exp : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false := by
        simpa [carry] using hcf
      have hidx : 2 * f.mBits + 1 < 2 * f.mBits + 2 := by omega
      have hcf_elem : (FMulV6.mulLeftShiftedOf f a b)[2 * f.mBits + 1] = false := by
        rw [← BitVec.getLsbD_eq_getElem hidx]
        exact hcf_exp
      simp only [hcf_exp, Bool.false_eq_true, ite_false]
      have hErel : (FMulV6.step3Of f a b).expMulAdj.toInt = E := by
        simpa [E, carry, hcf_exp, hcf_elem] using hrel
      have hx : 1 - (f.bias : Int) - E =
          f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt := by
        rw [hErel, eMin_eq_local]
      have h0 : 0 ≤ 1 - (f.bias : Int) - E := by rw [hx]; exact hdNonneg
      have hlt : 1 - (f.bias : Int) - E < ((2 ^ f.eBits : Nat) : Int) := by
        rw [hx]; exact hdltBits
      rw [toNat_ofInt_of_range_local (w := f.eBits) _ h0 hlt, hx]
  have hnat3 : (FMulV3.rightShiftOf f (FMulV6.step3Of f a b).expMulAdj).toNat =
      (f.eMin - (FMulV6.step3Of f a b).expMulAdj.toInt).toNat := by
    apply rightShiftOf_toNat_eq f hf
    · rw [eMin_eq_local] at hKlt
      exact hKlt
    · -- upper bound by the `eBits+1` signed width
      have hlow := hKlow
      rw [eMin_eq_local] at hKlt
      omega
  rw [hnat7, hnat3]


/-- A right shift by two bit-vector amounts with equal unsigned values is the
same operation. -/
private theorem shiftRight_congr_toNat {w : Nat} (x : BitVec w) {v1 v2 : Nat}
    (s1 : BitVec v1) (s2 : BitVec v2) (h : s1.toNat = s2.toNat) :
    x >>> s1 = x >>> s2 := by
  rw [show x >>> s1 = x >>> s1.toNat from rfl,
    show x >>> s2 = x >>> s2.toNat from rfl, h]

/-- Step-4 mantissa equality between V7 and V6. -/
private theorem resManAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV7.resManAfterShiftOf f a b = FMulV6.resManAfterShiftOf f a b := by
  have hs := FMulV7.step3_shared f a b
  have hres : (FMulV7.step3Of f a b).resMan =
      (FMulV6.step3Of f a b).resMan := by simpa using hs.2.1
  have hout := outputSubnormal_eq_v6 f hf hm a b ha hb
  unfold FMulV7.resManAfterShiftOf FMulV6.resManAfterShiftOf
  rw [← hout]
  by_cases h : (FMulV7.step3Of f a b).outputSubnormal = true
  · simp only [h, ite_true]
    unfold FMulV3.resManAfterShiftOf
    have hshift := rightShift_toNat_eq_v6 f hf hm a b ha hb h
    have hman : FMulV7.manWithLeadingOneOf f (FMulV7.step3Of f a b).resMan =
        FMulV3.manWithLeadingOneOf f (FMulV6.step3Of f a b).resMan := by
      rw [← hres]
      rfl
    rw [hman]
    exact congrArg (BitVec.setWidth f.mBits)
      (shiftRight_congr_toNat _ _ _ hshift)
  · have hf' : (FMulV7.step3Of f a b).outputSubnormal = false :=
      Bool.eq_false_iff.mpr h
    simp only [hf', Bool.false_eq_true, ite_false]
    exact hres

/-- Step-4 round-bit equality between V7 and V6. -/
private theorem roundAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV7.roundBitAfterShiftOf f a b = FMulV6.roundBitAfterShiftOf f a b := by
  have hs := FMulV7.step3_shared f a b
  have hres : (FMulV7.step3Of f a b).resMan =
      (FMulV6.step3Of f a b).resMan := by simpa using hs.2.1
  have hround : (FMulV7.step3Of f a b).roundBit =
      (FMulV6.step3Of f a b).roundBit := by simpa using hs.2.2.1
  have hout := outputSubnormal_eq_v6 f hf hm a b ha hb
  unfold FMulV7.roundBitAfterShiftOf FMulV6.roundBitAfterShiftOf
  rw [← hout]
  by_cases h : (FMulV7.step3Of f a b).outputSubnormal = true
  · simp only [h, ite_true]
    unfold FMulV3.roundBitAfterShiftOf
    have hshift := rightShift_toNat_eq_v6 f hf hm a b ha hb h
    have hman : FMulV7.manWithLeadingOneOf f (FMulV7.step3Of f a b).resMan =
        FMulV3.manWithLeadingOneOf f (FMulV6.step3Of f a b).resMan := by
      rw [← hres]
      rfl
    dsimp only
    rw [hman, hshift]
  · have hf' : (FMulV7.step3Of f a b).outputSubnormal = false :=
      Bool.eq_false_iff.mpr h
    simp only [hf', Bool.false_eq_true, ite_false]
    exact hround

/-- Step-4 sticky-bit equality between V7 and V6. -/
private theorem stickyAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV7.stickyBitAfterShiftOf f a b = FMulV6.stickyBitAfterShiftOf f a b := by
  have hs := FMulV7.step3_shared f a b
  have hres : (FMulV7.step3Of f a b).resMan =
      (FMulV6.step3Of f a b).resMan := by simpa using hs.2.1
  have hround : (FMulV7.step3Of f a b).roundBit =
      (FMulV6.step3Of f a b).roundBit := by simpa using hs.2.2.1
  have hsticky : (FMulV7.step3Of f a b).stickyBit =
      (FMulV6.step3Of f a b).stickyBit := by simpa using hs.2.2.2
  have hout := outputSubnormal_eq_v6 f hf hm a b ha hb
  unfold FMulV7.stickyBitAfterShiftOf FMulV6.stickyBitAfterShiftOf
  rw [← hout]
  by_cases h : (FMulV7.step3Of f a b).outputSubnormal = true
  · simp only [h, ite_true]
    unfold FMulV3.stickyBitAfterShiftOf
    have hshift := rightShift_toNat_eq_v6 f hf hm a b ha hb h
    have hman : FMulV7.manWithLeadingOneOf f (FMulV7.step3Of f a b).resMan =
        FMulV3.manWithLeadingOneOf f (FMulV6.step3Of f a b).resMan := by
      rw [← hres]
      rfl
    dsimp only
    rw [hsticky, hround, hman, hshift]
  · have hf' : (FMulV7.step3Of f a b).outputSubnormal = false :=
      Bool.eq_false_iff.mpr h
    simp only [hf', Bool.false_eq_true, ite_false]
    exact hsticky

/-- Step-4 exponent equality between V7 and V6. -/
private theorem expAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV7.expMulAdjAfterShiftOf f a b = FMulV6.expMulAdjAfterShiftOf f a b := by
  have hs := FMulV7.step3_shared f a b
  have hexp : (FMulV7.step3Of f a b).expMulAdj =
      (FMulV6.step3Of f a b).expMulAdj := by simpa using hs.1
  have hout := outputSubnormal_eq_v6 f hf hm a b ha hb
  unfold FMulV7.expMulAdjAfterShiftOf FMulV6.expMulAdjAfterShiftOf FMulV3.expMulAdjAfterShiftOf
  rw [← hout]
  by_cases h : (FMulV7.step3Of f a b).outputSubnormal = true
  · simp only [h, ite_true]
  · have hf' : (FMulV7.step3Of f a b).outputSubnormal = false :=
      Bool.eq_false_iff.mpr h
    simp only [hf', Bool.false_eq_true, ite_false]
    rw [hexp]

/-- Hardware tininess-before-rounding equality. -/
private theorem tinyAfterShift_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV7.tinyAfterShiftOf f a b = FMulV6.tinyAfterShiftOf f a b := by
  unfold FMulV7.tinyAfterShiftOf FMulV6.tinyAfterShiftOf
  exact outputSubnormal_eq_v6 f hf hm a b ha hb

/-- Hardware tininess-after-rounding equality. -/
private theorem tinyAfterRound_eq_v6 (f : Format) (_hf : f.Valid)
    (_hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (_ha : f.isFiniteNonzero a) (_hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FMulV7.tinyAfterRoundOf f a b rm = FMulV6.tinyAfterRoundOf f a b rm := by
  have hs := FMulV7.step3_shared f a b
  have hexp : (FMulV7.step3Of f a b).expMulAdj =
      (FMulV6.step3Of f a b).expMulAdj := by simpa using hs.1
  have hres : (FMulV7.step3Of f a b).resMan =
      (FMulV6.step3Of f a b).resMan := by simpa using hs.2.1
  have hround : (FMulV7.step3Of f a b).roundBit =
      (FMulV6.step3Of f a b).roundBit := by simpa using hs.2.2.1
  have hsticky : (FMulV7.step3Of f a b).stickyBit =
      (FMulV6.step3Of f a b).stickyBit := by simpa using hs.2.2.2
  unfold FMulV7.tinyAfterRoundOf FMulV6.tinyAfterRoundOf
  dsimp only
  rw [hexp, hres, hround, hsticky]

/-- Finite step-6 state equality. -/
private theorem finiteOf_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FMulV7.finiteOf f a b rm = FMulV6.finiteOf f a b rm := by
  unfold FMulV7.finiteOf FMulV6.finiteOf
  dsimp only
  rw [resManAfterShift_eq_v6 f hf hm a b ha hb,
    roundAfterShift_eq_v6 f hf hm a b ha hb,
    stickyAfterShift_eq_v6 f hf hm a b ha hb,
    expAfterShift_eq_v6 f hf hm a b ha hb]

/-- Finite overflow decision equality. -/
private theorem overflowOf_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FMulV7.overflowOf f a b rm = FMulV6.overflowOf f a b rm := by
  unfold FMulV7.overflowOf FMulV6.overflowOf
  rw [finiteOf_eq_v6 f hf hm a b ha hb rm]

/-- Finite result equality. -/
private theorem finiteResult_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FMulV7.finiteResult f a b rm = FMulV6.finiteResult f a b rm := by
  unfold FMulV7.finiteResult FMulV6.finiteResult
  rw [finiteOf_eq_v6 f hf hm a b ha hb rm,
    overflowOf_eq_v6 f hf hm a b ha hb rm]

/-- Exception-flag equality. -/
private theorem flags_eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) :
    FMulV7.flags f a b rm tm = FMulV6.flags f a b rm tm := by
  by_cases hfinB : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · have haB : f.isFiniteNonzeroB a = true := (Bool.and_eq_true_iff.mp hfinB).1
    have hbB : f.isFiniteNonzeroB b = true := (Bool.and_eq_true_iff.mp hfinB).2
    have ha : f.isFiniteNonzero a := (Format.isFiniteNonzeroB_eq_true_iff f a).mp haB
    have hb : f.isFiniteNonzero b := (Format.isFiniteNonzeroB_eq_true_iff f b).mp hbB
    unfold FMulV7.flags FMulV6.flags
    dsimp only
    rw [overflowOf_eq_v6 f hf hm a b ha hb rm,
      roundAfterShift_eq_v6 f hf hm a b ha hb,
      stickyAfterShift_eq_v6 f hf hm a b ha hb,
      tinyAfterShift_eq_v6 f hf hm a b ha hb,
      tinyAfterRound_eq_v6 f hf hm a b ha hb rm]
    simp [hfinB]
    cases tm <;> rfl
  · have hfinBf : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfinB
    unfold FMulV7.flags FMulV6.flags
    simp [hfinBf]

/-- A finite nonzero operand is never zero, infinity, or NaN. -/
private theorem finiteNonzero_not_special (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    f.isZero x = false ∧ f.isInf x = false ∧ f.isNaN x = false := by
  have h := (Format.isFiniteNonzeroB_eq_true_iff f x).mpr hx
  unfold Format.isFiniteNonzeroB at h
  simp at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Selecting with two finite-nonzero operands returns the finite argument. -/
private theorem select_eq_of_finite (f : Format) (a b : BitVec f.width)
    (sign : Bool) (rm : RoundingMode) (x y : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) (hxy : x = y) :
    FMulV4.select f a b sign rm x = FMulV4.select f a b sign rm y := by
  have haS := finiteNonzero_not_special f a ha
  have hbS := finiteNonzero_not_special f b hb
  unfold FMulV4.select
  simp [haS.1, haS.2.1, haS.2.2, hbS.1, hbS.2.1, hbS.2.2, hxy]

/-- Selecting with at least one non-finite operand ignores the finite
argument. -/
private theorem select_eq_of_not_finite (f : Format) (a b : BitVec f.width)
    (sign : Bool) (rm : RoundingMode) (x y : BitVec f.width)
    (h : ¬(f.isFiniteNonzero a ∧ f.isFiniteNonzero b)) :
    FMulV4.select f a b sign rm x = FMulV4.select f a b sign rm y := by
  unfold FMulV4.select
  by_cases c1 : (f.isNaN a || f.isNaN b) = true
  · simp [c1]
  · have c1f : (f.isNaN a || f.isNaN b) = false := Bool.eq_false_iff.mpr c1
    by_cases c2 : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = true
    · simp [c1f, c2]
    · have c2f : ((f.isZero a && f.isInf b) ||
          (f.isInf a && f.isZero b)) = false := Bool.eq_false_iff.mpr c2
      by_cases c3 : (f.isInf a || f.isInf b) = true
      · simp [c1f, c2f, c3]
      · have c3f : (f.isInf a || f.isInf b) = false := Bool.eq_false_iff.mpr c3
        by_cases c4 : (f.isZero a || f.isZero b) = true
        · simp [c1f, c2f, c3f, c4]
        · exfalso
          have c4f : (f.isZero a || f.isZero b) = false := Bool.eq_false_iff.mpr c4
          have hna : f.isNaN a = false := (Bool.or_eq_false_iff.mp c1f).1
          have hnb : f.isNaN b = false := (Bool.or_eq_false_iff.mp c1f).2
          have hia : f.isInf a = false := (Bool.or_eq_false_iff.mp c3f).1
          have hib : f.isInf b = false := (Bool.or_eq_false_iff.mp c3f).2
          have hza : f.isZero a = false := (Bool.or_eq_false_iff.mp c4f).1
          have hzb : f.isZero b = false := (Bool.or_eq_false_iff.mp c4f).2
          have haB : f.isFiniteNonzeroB a = true := by
            unfold Format.isFiniteNonzeroB
            simp [hza, hia, hna]
          have hbB : f.isFiniteNonzeroB b = true := by
            unfold Format.isFiniteNonzeroB
            simp [hzb, hib, hnb]
          exact h ⟨(Format.isFiniteNonzeroB_eq_true_iff f a).mp haB,
            (Format.isFiniteNonzeroB_eq_true_iff f b).mp hbB⟩

/-- Model-level equality of FMulV7 and FMulV6: the V7 datapath computes the
subnormal decision and right-shift amount in parallel but produces the same
result and flags. -/
theorem FMulV7.eq_v6 (f : Format) (hf : f.Valid)
    (hm : f.mBits + 2 ≤ f.bias) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) :
    FMulV7 f a b rm tm = FMulV6 f a b rm tm := by
  unfold FMulV7 FMulV6
  apply Prod.ext
  · by_cases hfin : f.isFiniteNonzero a ∧ f.isFiniteNonzero b
    · have hfr := finiteResult_eq_v6 f hf hm a b hfin.1 hfin.2 rm
      rw [hfr]
    · exact select_eq_of_not_finite f a b (FMulV3.specSign f a b) rm
        (FMulV7.finiteResult f a b rm) (FMulV6.finiteResult f a b rm) hfin
  · exact flags_eq_v6 f hf hm a b rm tm


/-- Correctness of FMulV7, obtained from the model-level equality with FMulV6
and FMulV6 correctness. -/
theorem FMulV7_correct : FMulV7_correct_statement := by
  unfold FMulV7_correct_statement
  intro f hf hm a b rm tm
  rw [FMulV7.eq_v6 f hf hm a b rm tm]
  exact FMulV6_correct f hf hm a b rm tm

end Fpu
