import Fpu.FMul.Impl.FMulV6
import Fpu.FMul.Spec.FMulV6Spec
import Fpu.FMul.Proof.FMulV5Proof
import Fpu.FMul.Proof.FMulV4Proof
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

private theorem mod_pow_decomp (M u d : Nat) :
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
        rw [Nat.add_mul]
        simp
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

private theorem div_mod_pow_eq (M u d : Nat) :
    (M % 2 ^ (u + d)) / 2 ^ u = M / 2 ^ u % 2 ^ d := by
  rw [mod_pow_decomp]
  have hRlt : M % 2 ^ u < 2 ^ u := Nat.mod_lt M (Nat.two_pow_pos u)
  have hqlt : M / 2 ^ u % 2 ^ d < 2 ^ d :=
    Nat.mod_lt (M / 2 ^ u) (Nat.two_pow_pos d)
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_add_right _ _
  · have h1 : (M / 2 ^ u % 2 ^ d) * 2 ^ u + M % 2 ^ u <
        (M / 2 ^ u % 2 ^ d + 1) * 2 ^ u := by
      have h2 : (M / 2 ^ u % 2 ^ d + 1) * 2 ^ u =
          (M / 2 ^ u % 2 ^ d) * 2 ^ u + 2 ^ u := by
        rw [Nat.add_mul]
        simp
      omega
    have h2 : (M / 2 ^ u % 2 ^ d + 1) * 2 ^ u ≤ 2 ^ d * 2 ^ u :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hqlt)
    omega

private theorem mod_pow_half_le_iff (M u d : Nat) (hd : 1 ≤ d) :
    2 ^ (u + d - 1) ≤ M % 2 ^ (u + d) ↔
      2 ^ (d - 1) ≤ M / 2 ^ u % 2 ^ d := by
  rw [mod_pow_decomp]
  let q := M / 2 ^ u % 2 ^ d
  let R := M % 2 ^ u
  change 2 ^ (u + d - 1) ≤ q * 2 ^ u + R ↔ 2 ^ (d - 1) ≤ q
  have hRlt : R < 2 ^ u := Nat.mod_lt M (Nat.two_pow_pos u)
  have hqlt : q < 2 ^ d := Nat.mod_lt (M / 2 ^ u) (Nat.two_pow_pos d)
  have hpow : u + d - 1 = u + (d - 1) := by omega
  have heq : 2 ^ (u + d - 1) = 2 ^ u * 2 ^ (d - 1) := by
    rw [hpow, Nat.pow_add, Nat.mul_comm]
  rw [heq]
  constructor
  · intro hle
    by_cases hq : 2 ^ (d - 1) ≤ q
    · exact hq
    · have hqle : q < 2 ^ (d - 1) := Nat.lt_of_not_le hq
      have h1 : q * 2 ^ u + R < (q + 1) * 2 ^ u := by
        have h2 : (q + 1) * 2 ^ u = q * 2 ^ u + 2 ^ u := by
          rw [Nat.add_mul]
          simp
        omega
      have h2 : (q + 1) * 2 ^ u ≤ 2 ^ (d - 1) * 2 ^ u :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hqle)
      have hcomm : 2 ^ u * 2 ^ (d - 1) = 2 ^ (d - 1) * 2 ^ u :=
        Nat.mul_comm _ _
      have hlt : q * 2 ^ u + R < 2 ^ u * 2 ^ (d - 1) := by
        rw [hcomm]
        omega
      omega
  · intro hq
    have h1 : 2 ^ (d - 1) * 2 ^ u ≤ q * 2 ^ u :=
      Nat.mul_le_mul_right _ hq
    have hcomm : 2 ^ u * 2 ^ (d - 1) = 2 ^ (d - 1) * 2 ^ u :=
      Nat.mul_comm _ _
    rw [hcomm]
    omega

private theorem mod_pow_sticky_iff (M u d : Nat) (hd : 1 ≤ d) :
    (M % 2 ^ (u + d)) % 2 ^ (u + d - 1) ≠ 0 ↔
      (M % 2 ^ u ≠ 0 ∨ (M / 2 ^ u) % 2 ^ (d - 1) ≠ 0) := by
  rw [mod_pow_decomp]
  let q := M / 2 ^ u % 2 ^ d
  let R := M % 2 ^ u
  let qlow := q % 2 ^ (d - 1)
  change (q * 2 ^ u + R) % 2 ^ (u + d - 1) ≠ 0 ↔
    (R ≠ 0 ∨ (M / 2 ^ u) % 2 ^ (d - 1) ≠ 0)
  have hBpos : 0 < 2 ^ (d - 1) := Nat.two_pow_pos _
  have hqlowlt : qlow < 2 ^ (d - 1) := Nat.mod_lt q hBpos
  have hdecompQ : q = qlow + (q / 2 ^ (d - 1)) * 2 ^ (d - 1) := by
    have h := Nat.div_add_mod q (2 ^ (d - 1))
    rw [Nat.mul_comm] at h
    rw [Nat.add_comm]
    exact h.symm
  have hS : u + d - 1 = u + (d - 1) := by omega
  have hpowcomm : 2 ^ (u + d - 1) = 2 ^ (d - 1) * 2 ^ u := by
    rw [hS, Nat.pow_add, Nat.mul_comm]
  have hstep :
      (q * 2 ^ u + R) % 2 ^ (u + d - 1) = qlow * 2 ^ u + R := by
    have hq' : q * 2 ^ u + R =
        qlow * 2 ^ u + R + (q / 2 ^ (d - 1)) * 2 ^ (u + d - 1) := by
      have hq0 : q * 2 ^ u =
          (qlow + (q / 2 ^ (d - 1)) * 2 ^ (d - 1)) * 2 ^ u :=
        congrArg (fun x : Nat => x * 2 ^ u) hdecompQ
      calc
        q * 2 ^ u + R
            = (qlow + (q / 2 ^ (d - 1)) * 2 ^ (d - 1)) * 2 ^ u + R := by
              rw [hq0]
        _ = qlow * 2 ^ u + R
              + (q / 2 ^ (d - 1)) * 2 ^ (u + d - 1) := by
              rw [Nat.add_mul, Nat.mul_assoc, hpowcomm]
              ac_rfl
    rw [hq', Nat.add_mul_mod_self_right]
    apply Nat.mod_eq_of_lt
    have h1 : qlow * 2 ^ u + R < (qlow + 1) * 2 ^ u := by
      have h2 : (qlow + 1) * 2 ^ u = qlow * 2 ^ u + 2 ^ u := by
        rw [Nat.add_mul]; simp
      omega
    have h2 : (qlow + 1) * 2 ^ u ≤ 2 ^ (d - 1) * 2 ^ u :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hqlowlt)
    have hpow : 2 ^ (d - 1) * 2 ^ u = 2 ^ (u + d - 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    omega
  rw [hstep]
  have hmod : qlow = (M / 2 ^ u) % 2 ^ (d - 1) := by
    dsimp [qlow, q]
    exact Nat.mod_mod_of_dvd (M / 2 ^ u)
      (Nat.pow_dvd_pow 2 (by omega : d - 1 ≤ d))
  rw [← hmod]
  have hzero : qlow * 2 ^ u + R ≠ 0 ↔ (qlow ≠ 0 ∨ R ≠ 0) := by
    by_cases hq0 : qlow = 0 <;> by_cases hR0 : R = 0
    · simp [hq0, hR0]
    · have hRpos : 0 < R := Nat.pos_of_ne_zero hR0
      have hpos : 0 < qlow * 2 ^ u + R := by omega
      have hne : qlow * 2 ^ u + R ≠ 0 := Nat.ne_of_gt hpos
      simp [hq0, hR0]
    · have hqpos : 0 < qlow := Nat.pos_of_ne_zero hq0
      have hmulpos : 0 < qlow * 2 ^ u :=
        Nat.mul_pos hqpos (Nat.two_pow_pos u)
      have hne2 : qlow * 2 ^ u ≠ 0 := Nat.ne_of_gt hmulpos
      simp [hq0, hR0, hne2]
    · have hRpos : 0 < R := Nat.pos_of_ne_zero hR0
      have hpos : 0 < qlow * 2 ^ u + R := by omega
      have hne : qlow * 2 ^ u + R ≠ 0 := Nat.ne_of_gt hpos
      simp [hq0, hR0]
  rw [hzero]
  constructor
  · intro h
    cases h with
    | inl hq => exact Or.inr hq
    | inr hR => exact Or.inl hR
  · intro h
    cases h with
    | inl hR => exact Or.inr hR
    | inr hq => exact Or.inl hq


private theorem round_or_sticky_eq (R u : Nat) (_hu : 1 ≤ u) :
    (decide (2 ^ (u - 1) ≤ R) || decide (R % 2 ^ (u - 1) ≠ 0)) =
      decide (R ≠ 0) := by
  have hpowpos : 0 < 2 ^ (u - 1) := Nat.two_pow_pos _
  by_cases hR : R = 0
  · simp [hR]
  · have hRpos : 0 < R := Nat.pos_of_ne_zero hR
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      exact hR
    · intro _
      by_cases hle : 2 ^ (u - 1) ≤ R
      · exact Or.inl hle
      · have hlt : R < 2 ^ (u - 1) := Nat.lt_of_not_le hle
        have hmod : R % 2 ^ (u - 1) = R := Nat.mod_eq_of_lt hlt
        exact Or.inr (by rw [hmod]; exact hR)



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

private def v5Step3 (f : Format) (a b : BitVec f.width) : FMulV6.Step3 f :=
  { expMulAdj := FMulV5.step3ExpMulAdjOf f a b
    resMan := FMulV5.step3ResManOf f a b
    roundBit := FMulV5.step3RoundBitOf f a b
    stickyBit := FMulV5.step3StickyBitOf f a b }

private theorem step3_expMulAdj_eq_v5 (f : Format)
    (a b : BitVec f.width)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)))
    (hexp : FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b))) :
    (FMulV6.step3Of f a b).expMulAdj = FMulV5.step3ExpMulAdjOf f a b := by
  unfold FMulV6.step3Of FMulV5.step3ExpMulAdjOf
  dsimp only
  rw [hmul, hexp]
  unfold FMulV3.expMulAdjOf
  rfl

private theorem step3_resMan_eq_v5 (f : Format) (a b : BitVec f.width)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b))) :
    (FMulV6.step3Of f a b).resMan = FMulV5.step3ResManOf f a b := by
  unfold FMulV6.step3Of FMulV5.step3ResManOf
  dsimp only
  rw [hmul]

private theorem step3_roundBit_eq_v5 (f : Format) (a b : BitVec f.width)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b))) :
    (FMulV6.step3Of f a b).roundBit = FMulV5.step3RoundBitOf f a b := by
  unfold FMulV6.step3Of FMulV5.step3RoundBitOf
  dsimp only
  rw [hmul]

private theorem step3_stickyBit_eq_v5 (f : Format) (a b : BitVec f.width)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b))) :
    (FMulV6.step3Of f a b).stickyBit = FMulV5.step3StickyBitOf f a b := by
  unfold FMulV6.step3Of FMulV5.step3StickyBitOf
  dsimp only
  rw [hmul]

private theorem manLeftShiftOf_le (f : Format) (m : BitVec f.mBits) :
    FMulV3.manLeftShiftOf f m ≤ f.mBits := by
  unfold FMulV3.manLeftShiftOf
  by_cases hm : m.toNat = 0
  · simp [hm]
  · simp [hm]

private theorem normExp_subnormal_eq (f : Format) (_hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hsub : FMulV3.isSubnormalField f e m = true) :
    FMulV3.normExp f e m =
      f.eMin - (FMulV3.manLeftShiftOf f m : Int) := by
  have hmne : m.toNat ≠ 0 := by
    simp [FMulV3.isSubnormalField, decide_eq_true_eq] at hsub
    exact hsub.2
  have hspec : FMulV3.specIsSubnormal f e m = true := by
    simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hsub
  unfold FMulV3.normExp FMulV3.manLeftShiftOf
  simp [hspec, hmne]

private theorem expActualOf_toInt_eq_unbiased_normal (f : Format) (hf : f.Valid)
    (_hmb : f.mBits < f.bias)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x)
    (hnot : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false) :
    (FMulV3.expActualOf f (f.expField x) (f.manField x)).toInt =
      (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)).toInt := by
  have hb := normal_exp_bounds f x hx hnot
  rw [FMulV3.expActualOf_toInt_normal f hf _ _ hnot hb.1 hb.2]
  rw [expUnbiasedOf_toInt_normal f hf _ _ hnot hb.1 hb.2]
  unfold FMulV3.normExp
  have hspec : FMulV3.specIsSubnormal f (f.expField x) (f.manField x) = false := by
    simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hnot
  simp [hspec]

private theorem expActualOf_toInt_eq_unbiased_subnormal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (x : BitVec f.width) (_hx : f.isFiniteNonzero x)
    (hsub : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = true) :
    (FMulV3.expActualOf f (f.expField x) (f.manField x)).toInt =
      (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)).toInt -
        (FMulV3.manLeftShiftOf f (f.manField x) : Int) := by
  rw [FMulV3.expActualOf_toInt_subnormal f hf hmb _ _ hsub,
    expUnbiasedOf_toInt_subnormal f hf _ _ hsub,
    normExp_subnormal_eq f hf _ _ hsub]

private theorem expMulOf_toInt_range (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV3.expMulOf f
      (FMulV3.expActualOf f (f.expField a) (f.manField a))
      (FMulV3.expActualOf f (f.expField b) (f.manField b))).toInt =
      (FMulV3.expActualOf f (f.expField a) (f.manField a)).toInt +
        (FMulV3.expActualOf f (f.expField b) (f.manField b)).toInt := by
  apply FMulV3.expMulOf_toInt f hf hmb _ _
  · have h := (FMulV3.normExp_bounds f hf hmb a ha).1
    rw [← FMulV3.expActualOf_toInt f hf hmb a ha] at h
    exact h
  · have h := (FMulV3.normExp_bounds f hf hmb a ha).2
    rw [← FMulV3.expActualOf_toInt f hf hmb a ha] at h
    exact h
  · have h := (FMulV3.normExp_bounds f hf hmb b hb).1
    rw [← FMulV3.expActualOf_toInt f hf hmb b hb] at h
    exact h
  · have h := (FMulV3.normExp_bounds f hf hmb b hb).2
    rw [← FMulV3.expActualOf_toInt f hf hmb b hb] at h
    exact h

private theorem expAdjusted_eq_v3 (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬(FMulV6.isSubnormalA f a = true ∧
      FMulV6.isSubnormalB f b = true)) :
    FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b)) := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hm1 : 1 ≤ f.mBits := hf.2
  have hw : 1 ≤ f.eBits + 2 := by omega
  have hpowE1 := pow_eBits_add_one_eq_local f hf
  have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega]
    exact_mod_cast hpowE1
  have hpowHalf : ((2 ^ (f.eBits + 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpowE1
  have hbposNat : 3 ≤ f.bias := by omega
  have hbposI : (3 : Int) ≤ (f.bias : Int) := by exact_mod_cast hbposNat
  have hm : (FMulV6.expMulOf f a b).toInt =
      (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt +
        (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt :=
    expMulOf_toInt f hf hmb a b ha hb
  have huA := expUnbiasedOf_toInt_bounds f hf hmb a ha
  have huB := expUnbiasedOf_toInt_bounds f hf hmb b hb
  have hsign : (BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)).toInt =
      (FMulV6.expMulOf f a b).toInt := by
    exact toInt_signExtend_of_le (show 1 ≤ f.eBits + 1 by omega)
      (show f.eBits + 1 ≤ f.eBits + 2 by omega) (FMulV6.expMulOf f a b)
  have hv3 := expMulOf_toInt_range f hf hmb a b ha hb
  have hshleNat : FMulV6.manLeftShiftOf f a b ≤ f.mBits := by
    unfold FMulV6.manLeftShiftOf
    split
    · exact manLeftShiftOf_le f (f.manField a)
    · exact manLeftShiftOf_le f (f.manField b)
  have hshleI : (FMulV6.manLeftShiftOf f a b : Int) ≤ (f.mBits : Int) := by
    exact_mod_cast hshleNat
  have hbpow := bias_add_one_eq_pow f hf
  have hm2I : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm2
  have hshift_lt : (FMulV6.manLeftShiftOf f a b : Int) <
      ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
    have hbpowI : ((2 ^ (f.eBits - 1) : Nat) : Int) = (f.bias : Int) + 1 := by
      exact_mod_cast hbpow
    have hem1ge : 1 ≤ f.eBits - 1 := by omega
    have hpowle : ((2 ^ (f.eBits - 1) : Nat) : Int) ≤
        ((2 ^ (f.eBits + 1) : Nat) : Int) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    have hbias_lt : (f.bias : Int) < ((2 ^ (f.eBits - 1) : Nat) : Int) := by
      rw [hbpowI]
      omega
    have hm_lt : (f.mBits : Int) < ((2 ^ (f.eBits - 1) : Nat) : Int) := by omega
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega]
    omega
  have hofNatShift : (BitVec.ofNat (f.eBits + 2)
      (FMulV6.manLeftShiftOf f a b)).toInt =
      (FMulV6.manLeftShiftOf f a b : Int) := by
    apply toInt_ofNat_small_local (by omega)
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega]
    exact_mod_cast hshift_lt
  have huEq :
      (FMulV3.expActualOf f (f.expField a) (f.manField a)).toInt +
        (FMulV3.expActualOf f (f.expField b) (f.manField b)).toInt =
      (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt +
        (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt -
        (if (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) then
          (FMulV6.manLeftShiftOf f a b : Int) else 0) := by
    by_cases hA : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = true
    · have hA6 : FMulV6.isSubnormalA f a = true := by
        simpa [FMulV6.isSubnormalA] using hA
      have hBfield : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = false := by
        by_cases hB : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = true
        · exfalso
          apply hnotboth
          constructor
          · exact hA6
          · simpa [FMulV6.isSubnormalB] using hB
        · exact Bool.eq_false_iff.mpr hB
      have hB6 : FMulV6.isSubnormalB f b = false := by
        simpa [FMulV6.isSubnormalB] using hBfield
      rw [expActualOf_toInt_eq_unbiased_subnormal f hf hmb a ha hA,
        expActualOf_toInt_eq_unbiased_normal f hf hmb b hb hBfield]
      have hhas : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true := by
        simp [hA6]
      have hsh : FMulV6.manLeftShiftOf f a b =
          FMulV3.manLeftShiftOf f (f.manField a) := by
        unfold FMulV6.manLeftShiftOf
        simp [hA6]
      rw [ite_eq_left hhas, hsh]
      omega
    · have hAfalse := Bool.eq_false_iff.mpr hA
      have hA6 : FMulV6.isSubnormalA f a = false := by
        simpa [FMulV6.isSubnormalA] using hAfalse
      by_cases hB : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = true
      · have hB6 : FMulV6.isSubnormalB f b = true := by
          simpa [FMulV6.isSubnormalB] using hB
        rw [expActualOf_toInt_eq_unbiased_normal f hf hmb a ha hAfalse,
          expActualOf_toInt_eq_unbiased_subnormal f hf hmb b hb hB]
        have hhas : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true := by
          simp [hB6]
        have hsh : FMulV6.manLeftShiftOf f a b =
            FMulV3.manLeftShiftOf f (f.manField b) := by
          unfold FMulV6.manLeftShiftOf
          simp [hA6]
        rw [ite_eq_left hhas, hsh]
        omega
      · have hBfalse := Bool.eq_false_iff.mpr hB
        have hB6 : FMulV6.isSubnormalB f b = false := by
          simpa [FMulV6.isSubnormalB] using hBfalse
        rw [expActualOf_toInt_eq_unbiased_normal f hf hmb a ha hAfalse,
          expActualOf_toInt_eq_unbiased_normal f hf hmb b hb hBfalse]
        have hhasFalse : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false := by
          simp [hA6, hB6]
        rw [ite_eq_right (by simp [hhasFalse])]
        omega
  by_cases hs : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true
  · unfold FMulV6.expMulAfterLeftShiftOf
    simp only [hs, ite_true]
    apply BitVec.eq_of_toInt_eq
    have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
        (BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)).toInt -
          (BitVec.ofNat (f.eBits + 2) (FMulV6.manLeftShiftOf f a b)).toInt := by
      rw [hsign, hofNatShift, hm, hpowW]
      have h1 := huA.1
      have h2 := huB.1
      rw [eMin_eq_local] at h1 h2
      omega
    have hhi : (BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)).toInt -
          (BitVec.ofNat (f.eBits + 2) (FMulV6.manLeftShiftOf f a b)).toInt <
        ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
      rw [hsign, hofNatShift, hm, hpowW]
      have h1 := huA.2
      have h2 := huB.2
      omega
    rw [toInt_sub_of_range_local hw _ _ hlo hhi, hsign, hofNatShift, hm, hv3]
    rw [huEq]
    simp [hs]
  · unfold FMulV6.expMulAfterLeftShiftOf
    simp only [hs, Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toInt_eq
    rw [hsign, hm, hv3, huEq]
    simp [hs]

private theorem normMan_normal_eq (f : Format) (_hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hnot : FMulV3.isSubnormalField f e m = false) :
    FMulV3.normMan f e m = 2 ^ f.mBits + m.toNat := by
  have hspec : FMulV3.specIsSubnormal f e m = false := by
    simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hnot
  unfold FMulV3.normMan
  simp [hspec]

private theorem normMan_mul_lt (f : Format) (hf : f.Valid)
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

private theorem mulAdjustedOf_toNat (f : Format) (a b : BitVec f.width) :
    (FMulV6.mulLeftShiftedOf f a b).toNat =
      if (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true then
        ((FMulV6.mulOf f a b).toNat * 2 ^ FMulV6.manLeftShiftOf f a b) %
          2 ^ (2 * f.mBits + 2)
      else (FMulV6.mulOf f a b).toNat := by
  unfold FMulV6.mulLeftShiftedOf
  dsimp only
  by_cases hs : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true
  · simp only [hs, ite_true]
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  · have hsf : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false :=
      Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ite_false]

private theorem mulAdjusted_eq_v3 (f : Format) (hf : f.Valid)
    (_hmb : f.mBits < f.bias) (_hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (_ha : f.isFiniteNonzero a) (_hb : f.isFiniteNonzero b)
    (hnotboth : ¬(FMulV6.isSubnormalA f a = true ∧
      FMulV6.isSubnormalB f b = true)) :
    FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)) := by
  apply BitVec.eq_of_toNat_eq
  rw [FMulV3.mulOf_toNat,
    FMulV3.manActualOf_toNat f hf (f.expField a) (f.manField a),
    FMulV3.manActualOf_toNat f hf (f.expField b) (f.manField b)]
  have hA_bounds := FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)
  have hB_bounds := FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)
  have hlt := normMan_mul_lt f hf a b
  by_cases hA : FMulV6.isSubnormalA f a = true
  · have hAfield : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
      simpa [FMulV6.isSubnormalA] using hA
    have hBfield : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = false := by
      by_cases hB : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = true
      · exfalso
        apply hnotboth
        constructor
        · exact hA
        · simpa [FMulV6.isSubnormalB] using hB
      · exact Bool.eq_false_iff.mpr hB
    have hB6 : FMulV6.isSubnormalB f b = false := by
      simpa [FMulV6.isSubnormalB] using hBfield
    have hhas : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true := by
      simp [hA]
    have hshift : FMulV6.manLeftShiftOf f a b =
        FMulV3.manLeftShiftOf f (f.manField a) := by
      unfold FMulV6.manLeftShiftOf
      simp [hA]
    have hAnorm := normMan_eq_mul_shift f hf _ _ hAfield
    have hBnorm := normMan_normal_eq f hf _ _ hBfield
    have hAne : FMulV3.normMan f (f.expField a) (f.manField a) =
        (f.manField a).toNat * 2 ^ FMulV3.manLeftShiftOf f (f.manField a) := hAnorm
    have hBne : FMulV3.normMan f (f.expField b) (f.manField b) =
        2 ^ f.mBits + (f.manField b).toNat := hBnorm
    rw [mulAdjustedOf_toNat]
    simp only [hhas, ite_true]
    rw [hshift, mulOf_toNat, manAActualOf_toNat, manBActualOf_toNat]
    simp only [hAfield, hBfield, ite_true, ite_false, Bool.false_eq_true]
    rw [show ((f.manField a).toNat *
          (2 ^ f.mBits + (f.manField b).toNat)) *
          2 ^ FMulV3.manLeftShiftOf f (f.manField a) =
        FMulV3.normMan f (f.expField a) (f.manField a) *
          FMulV3.normMan f (f.expField b) (f.manField b) by
      rw [hAne, hBne]
      ac_rfl]
    rw [Nat.mod_eq_of_lt hlt]
  · have hAfalse : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = false := by
      have hA6 : FMulV6.isSubnormalA f a = false := Bool.eq_false_iff.mpr hA
      simpa [FMulV6.isSubnormalA] using hA6
    by_cases hB : FMulV6.isSubnormalB f b = true
    · have hBfield : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = true := by
        simpa [FMulV6.isSubnormalB] using hB
      have hhas : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true := by
        simp [hB]
      have hshift : FMulV6.manLeftShiftOf f a b =
          FMulV3.manLeftShiftOf f (f.manField b) := by
        unfold FMulV6.manLeftShiftOf
        have hAf6 : FMulV6.isSubnormalA f a = false := Bool.eq_false_iff.mpr hA
        simp [hAf6]
      have hAnorm := normMan_normal_eq f hf _ _ hAfalse
      have hBnorm := normMan_eq_mul_shift f hf _ _ hBfield
      have hAne : FMulV3.normMan f (f.expField a) (f.manField a) =
          2 ^ f.mBits + (f.manField a).toNat := hAnorm
      have hBne : FMulV3.normMan f (f.expField b) (f.manField b) =
          (f.manField b).toNat * 2 ^ FMulV3.manLeftShiftOf f (f.manField b) := hBnorm
      rw [mulAdjustedOf_toNat]
      simp only [hhas, ite_true]
      rw [hshift, mulOf_toNat, manAActualOf_toNat, manBActualOf_toNat]
      simp only [hAfalse, hBfield, ite_true, ite_false, Bool.false_eq_true]
      rw [show ((2 ^ f.mBits + (f.manField a).toNat) *
            (f.manField b).toNat) *
            2 ^ FMulV3.manLeftShiftOf f (f.manField b) =
          FMulV3.normMan f (f.expField a) (f.manField a) *
            FMulV3.normMan f (f.expField b) (f.manField b) by
        rw [hAne, hBne]
        ac_rfl]
      rw [Nat.mod_eq_of_lt hlt]
    · have hBfalse : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = false := by
        have hB6 : FMulV6.isSubnormalB f b = false := Bool.eq_false_iff.mpr hB
        simpa [FMulV6.isSubnormalB] using hB6
      have hhasFalse : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false := by
        have hA6 := Bool.eq_false_iff.mpr hA
        have hB6 := Bool.eq_false_iff.mpr hB
        simp [hA6, hB6]
      have hAnorm := normMan_normal_eq f hf _ _ hAfalse
      have hBnorm := normMan_normal_eq f hf _ _ hBfalse
      rw [mulAdjustedOf_toNat]
      simp only [hhasFalse, Bool.false_eq_true, ite_false]
      rw [mulOf_toNat, manAActualOf_toNat, manBActualOf_toNat]
      simp only [hAfalse, hBfalse, ite_false, Bool.false_eq_true]
      rw [hAnorm, hBnorm]

private theorem outputSubnormal_eq_v5 (f : Format) (a b : BitVec f.width)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)))
    (hexp : FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b))) :
    FMulV6.outputSubnormalOf f a b = FMulV5.outputSubnormalOf f a b := by
  unfold FMulV6.outputSubnormalOf FMulV5.outputSubnormalOf
  rw [step3_expMulAdj_eq_v5 f a b hmul hexp]
  rfl

private theorem roundAfterShift_eq_v5 (f : Format) (a b : BitVec f.width)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)))
    (hexp : FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b))) :
    FMulV6.roundBitAfterShiftOf f a b = FMulV5.roundBitAfterShiftOf f a b := by
  unfold FMulV6.roundBitAfterShiftOf FMulV5.roundBitAfterShiftOf
  dsimp only
  rw [outputSubnormal_eq_v5 f a b hmul hexp,
    step3_expMulAdj_eq_v5 f a b hmul hexp,
    step3_resMan_eq_v5 f a b hmul,
    step3_roundBit_eq_v5 f a b hmul]

private theorem stickyAfterShift_eq_v5 (f : Format) (a b : BitVec f.width)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)))
    (hexp : FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b))) :
    FMulV6.stickyBitAfterShiftOf f a b = FMulV5.stickyBitAfterShiftOf f a b := by
  unfold FMulV6.stickyBitAfterShiftOf FMulV5.stickyBitAfterShiftOf
  dsimp only
  rw [outputSubnormal_eq_v5 f a b hmul hexp,
    step3_expMulAdj_eq_v5 f a b hmul hexp,
    step3_resMan_eq_v5 f a b hmul,
    step3_roundBit_eq_v5 f a b hmul,
    step3_stickyBit_eq_v5 f a b hmul]

private theorem tinyAfterRound_eq_v5 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)))
    (hexp : FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b))) :
    FMulV6.tinyAfterRoundOf f a b rm = FMulV5.tinyAfterRoundOf f a b rm := by
  unfold FMulV6.tinyAfterRoundOf FMulV5.tinyAfterRoundOf
  dsimp only
  rw [step3_expMulAdj_eq_v5 f a b hmul hexp,
    step3_resMan_eq_v5 f a b hmul,
    step3_roundBit_eq_v5 f a b hmul,
    step3_stickyBit_eq_v5 f a b hmul]

private def v5FiniteOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : FMulV4.Finite f :=
  let sign := FMulV3.specSign f a b
  let resMan3 := FMulV5.step3ResManOf f a b
  let round3 := FMulV5.step3RoundBitOf f a b
  let sticky3 := FMulV5.step3StickyBitOf f a b
  let expMulAdj := FMulV5.step3ExpMulAdjOf f a b
  let outputSubnormal := FMulV5.outputSubnormalOf f a b
  let resMan4 :=
    if outputSubnormal then FMulV3.resManAfterShiftOf f expMulAdj resMan3
    else resMan3
  let round4 :=
    if outputSubnormal then FMulV3.roundBitAfterShiftOf f expMulAdj resMan3
    else round3
  let sticky4 :=
    if outputSubnormal then
      FMulV3.stickyBitAfterShiftOf f round3 sticky3 expMulAdj resMan3
    else sticky3
  let expAfterShift := FMulV3.expMulAdjAfterShiftOf f outputSubnormal expMulAdj
  let increment := FAddV2.roundingLogic rm sign round4 sticky4
    (resMan4.getLsbD 0)
  let resManAfterPlus := FMulV2.mantAfterPlus f resMan4 increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expAfterPlus := FMulV3.expMulAdjAfterPlusOf f expAfterShift carryAfterPlus
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  { expAfterPlus := expAfterPlus, resManFinal := resManFinal }

private theorem v5FiniteOf_eq_v4 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    v5FiniteOf f a b rm =
      FMulV4.finiteOf f (FMulV3.specSign f a b)
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm := by
  unfold v5FiniteOf FMulV4.finiteOf FMulV5.step3ExpMulAdjOf
    FMulV5.step3ResManOf FMulV5.step3RoundBitOf FMulV5.step3StickyBitOf
    FMulV5.outputSubnormalOf
  dsimp only
  rfl

private theorem finiteOf_eq_v5 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)))
    (hexp : FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b))) :
    FMulV6.finiteOf f a b rm = v5FiniteOf f a b rm := by
  unfold FMulV6.finiteOf FMulV6.resManAfterShiftOf
    FMulV6.roundBitAfterShiftOf FMulV6.stickyBitAfterShiftOf
    FMulV6.expMulAdjAfterShiftOf v5FiniteOf
  dsimp only
  rw [outputSubnormal_eq_v5 f a b hmul hexp,
    step3_expMulAdj_eq_v5 f a b hmul hexp,
    step3_resMan_eq_v5 f a b hmul,
    step3_roundBit_eq_v5 f a b hmul,
    step3_stickyBit_eq_v5 f a b hmul]

private theorem overflowOf_eq_v5 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)))
    (hexp : FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b))) :
    FMulV6.overflowOf f a b rm = FMulV5.overflowOf f a b rm := by
  unfold FMulV6.overflowOf FMulV5.overflowOf
  rw [finiteOf_eq_v5 f a b rm hmul hexp]
  rw [v5FiniteOf_eq_v4 f a b rm]

private theorem finiteResult_eq_v4 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)))
    (hexp : FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b))) :
    FMulV6.finiteResult f a b rm =
      FMulV4.finiteResult f (FMulV3.specSign f a b)
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm := by
  unfold FMulV6.finiteResult FMulV4.finiteResult FMulV6.overflowOf
  rw [finiteOf_eq_v5 f a b rm hmul hexp,
    v5FiniteOf_eq_v4 f a b rm]
  simp only [decide_eq_true_eq]

private theorem flags_eq_v5 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode)
    (hmul : FMulV6.mulLeftShiftedOf f a b =
      FMulV3.mulOf f
        (FMulV3.manActualOf f (f.expField a) (f.manField a))
        (FMulV3.manActualOf f (f.expField b) (f.manField b)))
    (hexp : FMulV6.expMulAfterLeftShiftOf f a b =
      FMulV3.expMulOf f
        (FMulV3.expActualOf f (f.expField a) (f.manField a))
        (FMulV3.expActualOf f (f.expField b) (f.manField b))) :
    FMulV6.flags f a b rm tm = FMulV5.flags f a b rm tm := by
  unfold FMulV6.flags FMulV5.flags FMulV6.tinyAfterShiftOf
  rw [overflowOf_eq_v5 f a b rm hmul hexp,
    roundAfterShift_eq_v5 f a b hmul hexp,
    stickyAfterShift_eq_v5 f a b hmul hexp,
    tinyAfterRound_eq_v5 f a b rm hmul hexp,
    outputSubnormal_eq_v5 f a b hmul hexp]
  rfl

private theorem roundBitAfterShift_false_of_gt (f : Format)
    (expMulAdj : BitVec (f.eBits + 2)) (resMan : BitVec f.mBits)
    (hgt : f.mBits + 1 <
      (FMulV3.rightShiftOf f expMulAdj).toNat) :
    FMulV3.roundBitAfterShiftOf f expMulAdj resMan = false := by
  unfold FMulV3.roundBitAfterShiftOf
  dsimp only
  have hne : (FMulV3.rightShiftOf f expMulAdj).toNat ≠ 0 := by omega
  have hnotle : ¬ (FMulV3.rightShiftOf f expMulAdj).toNat ≤ f.mBits + 1 := by omega
  simp only [hne, hnotle, ite_false, ite_false]

private theorem stickyBitAfterShift_true_of_gt (f : Format) (hf : f.Valid)
    (roundBit stickyBit : Bool)
    (expMulAdj : BitVec (f.eBits + 2)) (resMan : BitVec f.mBits)
    (hgt : f.mBits + 1 <
      (FMulV3.rightShiftOf f expMulAdj).toNat) :
    FMulV3.stickyBitAfterShiftOf f roundBit stickyBit expMulAdj resMan = true := by
  unfold FMulV3.stickyBitAfterShiftOf
  dsimp only
  have hmin : Nat.min (f.mBits + 1)
      ((FMulV3.rightShiftOf f expMulAdj).toNat - 1) = f.mBits + 1 := by
    apply Nat.min_eq_left
    omega
  have hW : (f.manWithOne resMan).toNat = 2 ^ f.mBits + resMan.toNat :=
    manWithOne_toNat f hf resMan
  have hWlt : (f.manWithOne resMan).toNat < 2 ^ (f.mBits + 1) := by
    rw [hW]
    have hpow : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have h := resMan.isLt
    omega
  have hmod : (f.manWithOne resMan).toNat % 2 ^ Nat.min (f.mBits + 1)
      ((FMulV3.rightShiftOf f expMulAdj).toNat - 1) =
      (f.manWithOne resMan).toNat := by
    rw [hmin]
    exact Nat.mod_eq_of_lt hWlt
  have hne : (f.manWithOne resMan).toNat ≠ 0 := by
    rw [hW]
    have h : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
    omega
  have hdec : decide ((f.manWithOne resMan).toNat % 2 ^ Nat.min (f.mBits + 1)
      ((FMulV3.rightShiftOf f expMulAdj).toNat - 1) ≠ 0) = true := by
    rw [hmod]
    simp [hne]
  rw [show FMulV3.manWithLeadingOneOf f resMan = f.manWithOne resMan from rfl]
  rw [hdec]
  simp

private theorem resManAfterShift_zero_of_gt (f : Format) (hf : f.Valid)
    (expMulAdj : BitVec (f.eBits + 2)) (resMan : BitVec f.mBits)
    (hgt : f.mBits + 1 <
      (FMulV3.rightShiftOf f expMulAdj).toNat) :
    FMulV3.resManAfterShiftOf f expMulAdj resMan = 0 := by
  apply BitVec.eq_of_toNat_eq
  unfold FMulV3.resManAfterShiftOf
  rw [BitVec.toNat_setWidth, toNat_shiftRight_bv]
  have hW : (f.manWithOne resMan).toNat = 2 ^ f.mBits + resMan.toNat :=
    manWithOne_toNat f hf resMan
  have hWlt : (f.manWithOne resMan).toNat < 2 ^ (f.mBits + 1) := by
    rw [hW]
    have hpow : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have h := resMan.isLt
    omega
  have hlt : (f.manWithOne resMan).toNat <
      2 ^ (FMulV3.rightShiftOf f expMulAdj).toNat := by
    have hp : 2 ^ (f.mBits + 1) ≤
        2 ^ (FMulV3.rightShiftOf f expMulAdj).toNat :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    omega
  have hdiv : (f.manWithOne resMan).toNat / 2 ^
      (FMulV3.rightShiftOf f expMulAdj).toNat = 0 :=
    Nat.div_eq_of_lt hlt
  rw [show FMulV3.manWithLeadingOneOf f resMan = f.manWithOne resMan from rfl]
  rw [hdiv]
  simp

private theorem manLeftShiftOf_pos_of_subnormal (f : Format) (_hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hsub : FMulV3.isSubnormalField f e m = true) :
    1 ≤ FMulV3.manLeftShiftOf f m := by
  have hmne : m.toNat ≠ 0 := by
    simp [FMulV3.isSubnormalField, decide_eq_true_eq] at hsub
    exact hsub.2
  have hlt : m.toNat < 2 ^ f.mBits := m.isLt
  have hlog : Nat.log2 m.toNat < f.mBits := (Nat.log2_lt hmne).mpr hlt
  unfold FMulV3.manLeftShiftOf
  simp [hmne]
  omega

private theorem manLeftShiftOf_lt_pow (f : Format) (hf : f.Valid)
    (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) :
    (FMulV6.manLeftShiftOf f a b : Int) <
      ((2 ^ (f.eBits + 1) : Nat) : Int) := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hshleNat : FMulV6.manLeftShiftOf f a b ≤ f.mBits := by
    unfold FMulV6.manLeftShiftOf
    split
    · exact manLeftShiftOf_le f (f.manField a)
    · exact manLeftShiftOf_le f (f.manField b)
  have hshleI : (FMulV6.manLeftShiftOf f a b : Int) ≤ (f.mBits : Int) := by
    exact_mod_cast hshleNat
  have hm2I : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm2
  have hbpow := bias_add_one_eq_pow f hf
  have hbpowI : ((2 ^ (f.eBits - 1) : Nat) : Int) = (f.bias : Int) + 1 := by
    exact_mod_cast hbpow
  have hpowle : ((2 ^ (f.eBits - 1) : Nat) : Int) ≤
      ((2 ^ (f.eBits + 1) : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
  omega

private theorem both_subnormal_step3_exp (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    (FMulV6.step3Of f a b).expMulAdj.toInt =
      2 * (f.eMin : Int) - (FMulV6.manLeftShiftOf f a b : Int) := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hm1 : 1 ≤ f.mBits := hf.2
  have hw : 1 ≤ f.eBits + 2 := by omega
  have hpowE1 := pow_eBits_add_one_eq_local f hf
  have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega]
    exact_mod_cast hpowE1
  have hpowHalf : ((2 ^ (f.eBits + 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpowE1
  have hbposNat : 3 ≤ f.bias := by omega
  have hbposI : (3 : Int) ≤ (f.bias : Int) := by exact_mod_cast hbposNat
  have hAfield : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
    simpa [FMulV6.isSubnormalA] using hA
  have hBfield : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = true := by
    simpa [FMulV6.isSubnormalB] using hB
  have hhas : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true := by
    simp [hA, hB]
  have hshiftA : FMulV6.manLeftShiftOf f a b =
      FMulV3.manLeftShiftOf f (f.manField a) := by
    unfold FMulV6.manLeftShiftOf
    simp [hA]
  have hAne : FMulV3.normMan f (f.expField a) (f.manField a) =
      (f.manField a).toNat * 2 ^ FMulV3.manLeftShiftOf f (f.manField a) :=
    normMan_eq_mul_shift f hf _ _ hAfield
  have hAnlo := (FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)).2
  have hBmlt : (f.manField b).toNat < 2 ^ f.mBits := (f.manField b).isLt
  have hprodlt : FMulV3.normMan f (f.expField a) (f.manField a) *
      (f.manField b).toNat < 2 ^ (2 * f.mBits + 1) := by
    have h := Nat.mul_lt_mul'' hAnlo hBmlt
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ f.mBits =
        2 ^ (2 * f.mBits + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rwa [hpow] at h
  have hmulNat : (FMulV6.mulLeftShiftedOf f a b).toNat =
      FMulV3.normMan f (f.expField a) (f.manField a) *
        (f.manField b).toNat := by
    rw [mulAdjustedOf_toNat]
    simp only [hhas, ite_true]
    rw [hshiftA, mulOf_toNat, manAActualOf_toNat, manBActualOf_toNat]
    simp only [hAfield, hBfield, ite_true]
    have hprodEq : ((f.manField a).toNat * (f.manField b).toNat) *
          2 ^ FMulV3.manLeftShiftOf f (f.manField a) =
        FMulV3.normMan f (f.expField a) (f.manField a) *
          (f.manField b).toNat := by
      rw [hAne]
      ac_rfl
    rw [hprodEq]
    apply Nat.mod_eq_of_lt
    have hpowle : 2 ^ (2 * f.mBits + 1) < 2 ^ (2 * f.mBits + 2) :=
      Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    omega
  have hmulLt : (FMulV6.mulLeftShiftedOf f a b).toNat < 2 ^ (2 * f.mBits + 1) := by
    rw [hmulNat]
    exact hprodlt
  have hcarry : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = false := by
    by_cases hc : (FMulV6.mulLeftShiftedOf f a b).getLsbD (2 * f.mBits + 1) = true
    · exfalso
      have hlen : (FMulV6.mulLeftShiftedOf f a b).toNat <
          2 ^ ((2 * f.mBits + 1) + 1) := by
        have hlt := (FMulV6.mulLeftShiftedOf f a b).isLt
        have hle : 2 ^ (2 * f.mBits + 2) ≤ 2 ^ ((2 * f.mBits + 1) + 1) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        calc
          (FMulV6.mulLeftShiftedOf f a b).toNat < 2 ^ (2 * f.mBits + 2) := hlt
          _ ≤ 2 ^ ((2 * f.mBits + 1) + 1) := hle
      have hle := (getLsbD_eq_true_iff_two_pow_le
        (FMulV6.mulLeftShiftedOf f a b) (2 * f.mBits + 1) hlen).mp hc
      omega
    · exact Bool.eq_false_iff.mpr hc
  have hexpMul : (FMulV6.expMulOf f a b).toInt = 2 * (f.eMin : Int) := by
    rw [expMulOf_toInt f hf hmb a b ha hb,
      expUnbiasedOf_toInt_subnormal f hf _ _ hAfield,
      expUnbiasedOf_toInt_subnormal f hf _ _ hBfield]
    omega
  have hsign : (BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)).toInt =
      (FMulV6.expMulOf f a b).toInt := by
    exact toInt_signExtend_of_le (show 1 ≤ f.eBits + 1 by omega)
      (show f.eBits + 1 ≤ f.eBits + 2 by omega) (FMulV6.expMulOf f a b)
  have hofNat : (BitVec.ofNat (f.eBits + 2)
      (FMulV6.manLeftShiftOf f a b)).toInt = (FMulV6.manLeftShiftOf f a b : Int) := by
    apply toInt_ofNat_small_local (by omega)
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega]
    exact_mod_cast manLeftShiftOf_lt_pow f hf hm2 a b
  have hshiftLe : (FMulV6.manLeftShiftOf f a b : Int) ≤ (f.mBits : Int) := by
    have hnat : FMulV6.manLeftShiftOf f a b ≤ f.mBits := by
      rw [hshiftA]
      exact manLeftShiftOf_le f (f.manField a)
    exact_mod_cast hnat
  have hm2I : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm2
  have hExpAdj : (FMulV6.expMulAfterLeftShiftOf f a b).toInt =
      2 * (f.eMin : Int) - (FMulV6.manLeftShiftOf f a b : Int) := by
    unfold FMulV6.expMulAfterLeftShiftOf
    simp only [hhas, ite_true]
    have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
        (BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)).toInt -
          (BitVec.ofNat (f.eBits + 2) (FMulV6.manLeftShiftOf f a b)).toInt := by
      rw [hsign, hofNat, hpowW, hexpMul]
      rw [eMin_eq_local] at *
      omega
    have hhi : (BitVec.signExtend (f.eBits + 2) (FMulV6.expMulOf f a b)).toInt -
          (BitVec.ofNat (f.eBits + 2) (FMulV6.manLeftShiftOf f a b)).toInt <
        ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
      rw [hsign, hofNat, hpowW, hexpMul]
      rw [eMin_eq_local] at *
      omega
    rw [toInt_sub_of_range_local hw _ _ hlo hhi, hsign, hofNat, hexpMul]
  have hstepExp : (FMulV6.step3Of f a b).expMulAdj = FMulV6.expMulAfterLeftShiftOf f a b := by
    unfold FMulV6.step3Of
    dsimp only
    simp only [hcarry, Bool.false_eq_true, ite_false]
  rw [hstepExp, hExpAdj]

private theorem both_subnormal_outputSubnormal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    FMulV6.outputSubnormalOf f a b = true := by
  have hExp := both_subnormal_step3_exp f hf hmb hm2 a b ha hb hA hB
  have hAfield : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
    simpa [FMulV6.isSubnormalA] using hA
  have hshpos := manLeftShiftOf_pos_of_subnormal f hf _ _ hAfield
  have hshpos6 : 1 ≤ FMulV6.manLeftShiftOf f a b := by
    unfold FMulV6.manLeftShiftOf
    simp only [hA, ite_true]
    exact hshpos
  have hshposI : (1 : Int) ≤ (FMulV6.manLeftShiftOf f a b : Int) := by
    exact_mod_cast hshpos6
  have hm2I : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm2
  have hemin : f.eMin ≤ -(f.mBits : Int) - 1 := by
    rw [eMin_eq_local]
    omega
  unfold FMulV6.outputSubnormalOf
  simp only [decide_eq_true_eq, hExp]
  omega

private theorem both_subnormal_rightShift_gt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    f.mBits + 1 <
      (FMulV3.rightShiftOf f (FMulV6.step3Of f a b).expMulAdj).toNat := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hm1 : 1 ≤ f.mBits := hf.2
  have hw : 1 ≤ f.eBits + 2 := by omega
  have hpowE1 := pow_eBits_add_one_eq_local f hf
  have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega]
    exact_mod_cast hpowE1
  have hpowHalf : ((2 ^ (f.eBits + 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by
    exact_mod_cast hpowE1
  have hbposNat : 3 ≤ f.bias := by omega
  have hbposI : (3 : Int) ≤ (f.bias : Int) := by exact_mod_cast hbposNat
  have hm2I : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm2
  have hExp := both_subnormal_step3_exp f hf hmb hm2 a b ha hb hA hB
  have hAfield : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
    simpa [FMulV6.isSubnormalA] using hA
  have hshpos := manLeftShiftOf_pos_of_subnormal f hf _ _ hAfield
  have hshpos6 : 1 ≤ FMulV6.manLeftShiftOf f a b := by
    unfold FMulV6.manLeftShiftOf
    simp only [hA, ite_true]
    exact hshpos
  have hshposI : (1 : Int) ≤ (FMulV6.manLeftShiftOf f a b : Int) := by
    exact_mod_cast hshpos6
  have hshleNat : FMulV6.manLeftShiftOf f a b ≤ f.mBits := by
    have hshiftA : FMulV6.manLeftShiftOf f a b =
        FMulV3.manLeftShiftOf f (f.manField a) := by
      unfold FMulV6.manLeftShiftOf
      simp [hA]
    rw [hshiftA]
    exact manLeftShiftOf_le f (f.manField a)
  have hshleI : (FMulV6.manLeftShiftOf f a b : Int) ≤ (f.mBits : Int) := by
    exact_mod_cast hshleNat
  let exp := (FMulV6.step3Of f a b).expMulAdj
  let rs := FMulV3.rightShiftOf f exp
  have hExpI : exp.toInt =
      2 * (f.eMin : Int) - (FMulV6.manLeftShiftOf f a b : Int) := hExp
  have heMin_eqI : f.eMin = 1 - (f.bias : Int) := eMin_eq_local f
  have hOfInt : (BitVec.ofInt (f.eBits + 2) f.eMin).toInt = f.eMin := by
    apply toInt_ofInt_of_range_local (w := f.eBits + 2) hw
    · rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpowHalf, heMin_eqI]
      omega
    · rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpowHalf, heMin_eqI]
      omega
  have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
      (BitVec.ofInt (f.eBits + 2) f.eMin).toInt - exp.toInt := by
    rw [hOfInt, show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpowHalf,
      hExpI, heMin_eqI]
    omega
  have hhi : (BitVec.ofInt (f.eBits + 2) f.eMin).toInt - exp.toInt <
      ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
    rw [hOfInt, show f.eBits + 2 - 1 = f.eBits + 1 by omega, hpowHalf,
      hExpI, heMin_eqI]
    omega
  have hRSint : rs.toInt =
      (FMulV6.manLeftShiftOf f a b : Int) - f.eMin := by
    dsimp [rs]
    unfold FMulV3.rightShiftOf
    rw [toInt_sub_of_range_local hw _ _ hlo hhi, hOfInt, hExpI]
    omega
  have h0 : 0 ≤ rs.toInt := by
    rw [hRSint]
    omega
  have hlt : rs.toInt < ((2 ^ (f.eBits + 2) : Nat) : Int) := by
    rw [hRSint]
    have hpow : ((2 ^ (f.eBits + 2) : Nat) : Int) =
        2 * ((2 ^ (f.eBits + 1) : Nat) : Int) := by
      have h := pow_two_eq_two_mul_pred (f.eBits + 2) (by omega)
      rw [show (f.eBits + 2) - 1 = f.eBits + 1 by omega] at h
      exact_mod_cast h
    rw [hpow]
    rw [show f.eBits + 1 = (f.eBits + 2) - 1 by omega]
    omega
  have hto := toNat_of_toInt_nonneg_lt_local rs h0 hlt
  have hcast : ((rs.toNat : Nat) : Int) =
      (FMulV6.manLeftShiftOf f a b : Int) + (f.bias : Int) - 1 := by
    have h0' : ((rs.toNat : Nat) : Int) = ((rs.toInt.toNat : Nat) : Int) := by
      rw [hto]
    have h0'' : ((rs.toInt.toNat : Nat) : Int) = rs.toInt :=
      Int.toNat_of_nonneg h0
    rw [h0', h0'', hRSint, heMin_eqI]
    omega
  have hInt : ((f.mBits + 1 : Nat) : Int) < ((rs.toNat : Nat) : Int) := by
    rw [hcast]
    push_cast
    omega
  have hfinal : f.mBits + 1 < rs.toNat := by
    exact_mod_cast hInt
  exact hfinal

private theorem negBias_add_bias_eq_zero (f : Format) (hf : f.Valid) :
    (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) +
      BitVec.ofNat (f.eBits + 1) f.bias) = 0 := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpowE
  have hw : 1 ≤ f.eBits + 1 := by omega
  have hw2 : 2 ≤ f.eBits + 1 := by omega
  have hx : (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt =
      -(f.bias : Int) := by
    apply toInt_ofInt_of_range_local (w := f.eBits + 1) hw
    · rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
      omega
    · rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
      omega
  have hy : (BitVec.ofNat (f.eBits + 1) f.bias).toInt = (f.bias : Int) := by
    apply toInt_ofNat_small_local hw2
    rw [show f.eBits + 1 - 1 = f.eBits by omega]
    omega
  have hhalf : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
      2 * (f.bias : Int) + 2 := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega]
    exact hpowI
  have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
      (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt +
        (BitVec.ofNat (f.eBits + 1) f.bias).toInt := by
    rw [hx, hy, hhalf]
    omega
  have hhi : (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt +
        (BitVec.ofNat (f.eBits + 1) f.bias).toInt <
      ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
    rw [hx, hy, hhalf]
    omega
  apply BitVec.eq_of_toInt_eq
  have hzero : BitVec.toInt (0 : BitVec (f.eBits + 1)) = 0 := BitVec.toInt_zero
  rw [toInt_add_of_range_local hw _ _ hlo hhi, hx, hy, hzero]
  omega

private theorem expAfterShift_true_toInt (f : Format) (hf : f.Valid)
    (expMulAdj : BitVec (f.eBits + 2)) :
    (FMulV3.expMulAdjAfterShiftOf f true expMulAdj).toInt = -(f.bias : Int) := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpowE
  unfold FMulV3.expMulAdjAfterShiftOf
  simp only [ite_true]
  have hw : 1 ≤ f.eBits + 1 := by omega
  have hpowW : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
      2 * (f.bias : Int) + 2 := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega]
    exact hpowI
  apply toInt_ofInt_of_range_local (w := f.eBits + 1) hw
  · rw [hpowW]
    omega
  · rw [hpowW]
    omega

private theorem roundingLogic_zero_sticky_eq (rm : RoundingMode) (sign : Bool)
    (M S : Nat) (hS : 1 ≤ S) (hMpos : M ≠ 0) (hMlt : M < 2 ^ (S - 1)) :
    FAddV2.roundingLogic rm sign false true false =
      FAddV3.roundIncrementBool rm sign 0 M S := by
  have hround : decide (2 ^ (S - 1) ≤ M) = false := by
    have hnot : ¬ 2 ^ (S - 1) ≤ M := by omega
    simp [hnot]
  have hsticky : decide (M % 2 ^ (S - 1) ≠ 0) = true := by
    have hmod : M % 2 ^ (S - 1) = M := Nat.mod_eq_of_lt hMlt
    simp [hmod, hMpos]
  have hlsb : decide (0 % 2 = 1) = false := by simp
  have hltS : M < 2 ^ S := by
    have hp : 2 ^ (S - 1) ≤ 2 ^ S :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    omega
  have h := FAddV2.roundingLogic_grs_signed rm sign 0 M S hS hltS
  simpa [hround, hsticky, hlsb] using h

private theorem extractLsb_zero_eq_zero (w n : Nat) :
    BitVec.extractLsb' 0 n (0#w) = 0#n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_zero]
  simp

private theorem roundIncrement_le_one (rm : RoundingMode) (sign : Bool)
    (M S : Nat) : FAddV3.roundIncrement rm sign 0 M S ≤ 1 := by
  unfold FAddV3.roundIncrement
  split <;> omega

private theorem both_subnormal_spec_core (f : Format) (hf : f.Valid)
    (_hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (_ha : f.isFiniteNonzero a) (_hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    let M := FMulV3.specM f a b
    let _E := FMulV3.specE f a b
    let L := Nat.log2 M
    let u := L - f.mBits
    let K := FMulV3.specK f a b
    let S := FMulV3.specS f a b
    K ≤ 2 * (f.eMin : Int) - 1 ∧ K < f.eMin ∧
    S = u + (f.eMin - K).toNat ∧
    FMulV3.specQ f a b = 0 ∧ FMulV3.specR f a b = M ∧
    1 ≤ S ∧ M ≠ 0 ∧ M < 2 ^ (S - 1) := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hm1 : 1 ≤ f.mBits := hf.2
  have hm2I : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm2
  have hAfield : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
    simpa [FMulV6.isSubnormalA] using hA
  have hBfield : FMulV3.isSubnormalField f (f.expField b) (f.manField b) = true := by
    simpa [FMulV6.isSubnormalB] using hB
  let A := FMulV3.normMan f (f.expField a) (f.manField a)
  let B := FMulV3.normMan f (f.expField b) (f.manField b)
  let M := FMulV3.specM f a b
  let E := FMulV3.specE f a b
  let L := Nat.log2 M
  let u := L - f.mBits
  let K := FMulV3.specK f a b
  let S := FMulV3.specS f a b
  have hMdef : M = A * B := rfl
  have hEdef : E = FMulV3.normExp f (f.expField a) (f.manField a) +
      FMulV3.normExp f (f.expField b) (f.manField b) := rfl
  have hAshiftPos := manLeftShiftOf_pos_of_subnormal f hf _ _ hAfield
  have hBshiftPos := manLeftShiftOf_pos_of_subnormal f hf _ _ hBfield
  have hAnormExp := normExp_subnormal_eq f hf _ _ hAfield
  have hBnormExp := normExp_subnormal_eq f hf _ _ hBfield
  have hAshiftI : (1 : Int) ≤ (FMulV3.manLeftShiftOf f (f.manField a) : Int) := by
    exact_mod_cast hAshiftPos
  have hBshiftI : (1 : Int) ≤ (FMulV3.manLeftShiftOf f (f.manField b) : Int) := by
    exact_mod_cast hBshiftPos
  have hE_le : E ≤ 2 * (f.eMin : Int) - 2 := by
    rw [hEdef, hAnormExp, hBnormExp]
    omega
  have hAb := FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)
  have hBb := FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)
  have hMge : 2 ^ (2 * f.mBits) ≤ M := by
    rw [hMdef]
    calc
      2 ^ (2 * f.mBits) = 2 ^ f.mBits * 2 ^ f.mBits := by
        rw [show 2 * f.mBits = f.mBits + f.mBits by omega, Nat.pow_add]
      _ ≤ A * B := Nat.mul_le_mul hAb.1 hBb.1
  have hMlt : M < 2 ^ (2 * f.mBits + 2) := by
    rw [hMdef]
    have h := Nat.mul_lt_mul'' hAb.2 hBb.2
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) =
        2 ^ (2 * f.mBits + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow] at h
    exact h
  have hMne : M ≠ 0 := by
    have hpos : 0 < 2 ^ (2 * f.mBits) := Nat.two_pow_pos _
    omega
  have hLge : 2 * f.mBits ≤ L := by
    have h := (Nat.le_log2 hMne).mpr hMge
    simpa [L] using h
  have hLogM : 2 ^ L ≤ M ∧ M < 2 ^ (L + 1) :=
    (Nat.log2_eq_iff hMne).mp rfl
  have hKle : K ≤ 2 * (f.eMin : Int) - 1 := by
    have hKdef : K = E + ((L : Int) - 2 * (f.mBits : Int)) := rfl
    have hLlt : L < 2 * f.mBits + 2 := by
      have h := (Nat.log2_lt hMne).mpr hMlt
      simpa using h
    have hLltI : (L : Int) < 2 * (f.mBits : Int) + 2 := by exact_mod_cast hLlt
    rw [hKdef]
    omega
  have heMin_le : f.eMin ≤ -(f.mBits : Int) - 1 := by
    rw [eMin_eq_local]
    omega
  have hKlt : K < f.eMin := by
    have : (f.eMin : Int) < 1 := by
      have hb1 : 3 ≤ f.bias := by omega
      have hbI : (3 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb1
      rw [eMin_eq_local]
      omega
    omega
  have hdIntPos : 0 < f.eMin - K := by omega
  have hdIntNonneg : 0 ≤ f.eMin - K := by omega
  let dInt : Int := f.eMin - K
  let d : Nat := dInt.toNat
  have hdEq : (d : Int) = dInt := by
    dsimp [d]
    exact Int.toNat_of_nonneg hdIntNonneg
  have hKdef : K = E + ((L : Int) - 2 * (f.mBits : Int)) := rfl
  have huInt : (u : Int) = (L : Int) - (f.mBits : Int) := by
    dsimp [u]
    exact Int.ofNat_sub (by omega : f.mBits ≤ L)
  have hSint : (f.mBits : Int) + f.eMin - E = ((u + d : Nat) : Int) := by
    rw [Int.natCast_add, huInt]
    have hd := hdEq
    dsimp [dInt] at hd
    rw [hd, hKdef]
    omega
  have hSspec : S = u + d := by
    unfold S FMulV3.specS
    have hnot : ¬ f.eMin ≤ FMulV3.specK f a b := by omega
    simp only [hnot, ite_false]
    change ((f.mBits : Int) + f.eMin - E).toNat = u + d
    rw [hSint]
    exact Int.toNat_natCast (u + d)
  have hd_ge : f.mBits + 2 ≤ d := by
    have hdInt : (f.mBits : Int) + 2 ≤ dInt := by
      dsimp [dInt]
      omega
    have hcast : ((f.mBits + 2 : Nat) : Int) ≤ (d : Int) := by
      rw [hdEq]
      exact hdInt
    exact_mod_cast hcast
  have hSpos : 1 ≤ S := by
    rw [hSspec]
    omega
  have hMltS : M < 2 ^ S := by
    have hu : u + f.mBits = L := by dsimp [u]; omega
    have hpow : L + 1 ≤ u + d := by
      dsimp [u]
      omega
    have hle : 2 ^ (L + 1) ≤ 2 ^ (u + d) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hpow
    rw [hSspec]
    omega
  have hSminus : L + 1 ≤ S - 1 := by
    rw [hSspec]
    dsimp [u]
    omega
  have hMltHalf : M < 2 ^ (S - 1) := by
    have hle : 2 ^ (L + 1) ≤ 2 ^ (S - 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hSminus
    omega
  have hQ0 : FMulV3.specQ f a b = 0 := by
    unfold FMulV3.specQ
    apply Nat.div_eq_of_lt
    simpa [M, S] using hMltS
  have hR : FMulV3.specR f a b = M := by
    unfold FMulV3.specR
    apply Nat.mod_eq_of_lt
    simpa [M, S] using hMltS
  exact ⟨hKle, hKlt, hSspec, hQ0, hR, hSpos, by omega, hMltHalf⟩

private theorem finiteResult_both_subnormal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    FMulV6.finiteResult f a b rm =
      f.pack (BitVec.ofBool (FMulV3.specSign f a b))
        (BitVec.ofNat f.eBits 0)
        (BitVec.ofNat f.mBits
          (FAddV3.roundIncrement rm (FMulV3.specSign f a b) 0
            (FMulV3.specM f a b) (FMulV3.specS f a b))) := by
  let M := FMulV3.specM f a b
  let S := FMulV3.specS f a b
  let sign := FMulV3.specSign f a b
  let incBool := FAddV3.roundIncrementBool rm sign 0 M S
  let incNat := FAddV3.roundIncrement rm sign 0 M S
  have hcore := both_subnormal_spec_core f hf hmb hm2 a b ha hb hA hB
  rcases hcore with ⟨hKle, hKlt, hSspec, hQ0, hR, hSpos, hMpos, hMltHalf⟩
  have hm1 : 1 ≤ f.mBits := hf.2
  have hOut := both_subnormal_outputSubnormal f hf hmb hm2 a b ha hb hA hB
  have hRSgt := both_subnormal_rightShift_gt f hf hmb hm2 a b ha hb hA hB
  have hResMan4 : FMulV6.resManAfterShiftOf f a b = 0 := by
    unfold FMulV6.resManAfterShiftOf
    dsimp only
    simp only [hOut, ite_true]
    exact resManAfterShift_zero_of_gt f hf (FMulV6.step3Of f a b).expMulAdj
      (FMulV6.step3Of f a b).resMan hRSgt
  have hRound4 : FMulV6.roundBitAfterShiftOf f a b = false := by
    unfold FMulV6.roundBitAfterShiftOf
    dsimp only
    simp only [hOut, ite_true]
    exact roundBitAfterShift_false_of_gt f (FMulV6.step3Of f a b).expMulAdj
      (FMulV6.step3Of f a b).resMan hRSgt
  have hSticky4 : FMulV6.stickyBitAfterShiftOf f a b = true := by
    unfold FMulV6.stickyBitAfterShiftOf
    dsimp only
    simp only [hOut, ite_true]
    exact stickyBitAfterShift_true_of_gt f hf (FMulV6.step3Of f a b).roundBit
      (FMulV6.step3Of f a b).stickyBit (FMulV6.step3Of f a b).expMulAdj
      (FMulV6.step3Of f a b).resMan hRSgt
  have hIncBool : FAddV2.roundingLogic rm sign false true false = incBool := by
    exact roundingLogic_zero_sticky_eq rm sign M S hSpos hMpos hMltHalf
  have hInc : FAddV2.roundingLogic rm sign
      (FMulV6.roundBitAfterShiftOf f a b) (FMulV6.stickyBitAfterShiftOf f a b)
      ((FMulV6.resManAfterShiftOf f a b).getLsbD 0) = incBool := by
    rw [hResMan4, hRound4, hSticky4]
    simpa using hIncBool
  let after0 := FMulV2.mantAfterPlus f (0 : BitVec f.mBits) incBool
  have hAfterToNat : after0.toNat = incNat := by
    dsimp [after0, incNat]
    rw [mantAfterPlus_toNat_local f (0#f.mBits) incBool]
    unfold FAddV3.roundIncrement
    simp [incBool]
  have hIncLt : incNat < 2 ^ f.mBits := by
    have hle := roundIncrement_le_one rm sign M S
    have hpow : 1 < 2 ^ f.mBits :=
      Nat.one_lt_two_pow (n := f.mBits) (by omega)
    dsimp [incNat]
    omega
  have hCarryFalse0 : after0.getLsbD f.mBits = false := by
    by_cases hc : after0.getLsbD f.mBits = true
    · exfalso
      have hlen : after0.toNat < 2 ^ (f.mBits + 1) := by
        have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have := after0.isLt
        have h2 := hIncLt
        rw [hAfterToNat]
        omega
      have hle := (getLsbD_eq_true_iff_two_pow_le after0 f.mBits hlen).mp hc
      rw [hAfterToNat] at hle
      omega
    · exact Bool.eq_false_iff.mpr hc
  have hExpShiftEq : FMulV6.expMulAdjAfterShiftOf f a b =
      FMulV3.expMulAdjAfterShiftOf f true (FMulV6.step3Of f a b).expMulAdj := by
    unfold FMulV6.expMulAdjAfterShiftOf
    dsimp only
    rw [hOut]
  have hIncE : FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true false =
      incBool := by
    simpa [sign] using hIncBool
  have hlsbZero : (BitVec.getLsbD (0 : BitVec f.mBits) 0) = false := by simp
  have hExpPlus : (FMulV6.finiteOf f a b rm).expAfterPlus =
      BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
    unfold FMulV6.finiteOf
    dsimp only
    rw [hResMan4, hRound4, hSticky4, hlsbZero, hIncE, hExpShiftEq]
    rw [show FMulV2.mantAfterPlus f (0 : BitVec f.mBits) incBool = after0 from rfl,
      hCarryFalse0]
    unfold FMulV3.expMulAdjAfterPlusOf
    simp only [Bool.false_eq_true, ite_false]
    unfold FMulV3.expMulAdjAfterShiftOf
    simp only [ite_true]
  have hExpPlusToInt : (FMulV6.finiteOf f a b rm).expAfterPlus.toInt =
      -(f.bias : Int) := by
    rw [hExpPlus]
    have he2 : 2 ≤ f.eBits := hf.1
    have hw : 1 ≤ f.eBits + 1 := by omega
    have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
    have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
      exact_mod_cast hpowE
    apply toInt_ofInt_of_range_local (w := f.eBits + 1) hw
    · rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
      omega
    · rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
      omega
  have hManFinal : (FMulV6.finiteOf f a b rm).resManFinal =
      BitVec.ofNat f.mBits incNat := by
    unfold FMulV6.finiteOf
    dsimp only
    rw [hResMan4, hRound4, hSticky4, hlsbZero, hIncE]
    rw [show FMulV2.mantAfterPlus f (0 : BitVec f.mBits) incBool = after0 from rfl,
      hCarryFalse0]
    simp only [Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hAfterToNat,
      BitVec.toNat_ofNat]
  have hOvFalse : FMulV6.overflowOf f a b rm = false := by
    unfold FMulV6.overflowOf
    rw [hExpPlusToInt]
    have hnot : ¬ f.eMax < -(f.bias : Int) := by
      have heMax : f.eMax = (f.bias : Int) := rfl
      have hb0 : (0 : Int) ≤ (f.bias : Int) := by exact_mod_cast Nat.zero_le f.bias
      rw [heMax]
      omega
    simp [hnot]
  unfold FMulV6.finiteResult
  dsimp only
  rw [hOvFalse]
  simp only [Bool.false_eq_true, ite_false]
  rw [hExpPlus]
  have hsumzero := negBias_add_bias_eq_zero f hf
  rw [hsumzero]
  rw [hManFinal]
  dsimp [incNat, sign, M, S]
  rw [extractLsb_zero_eq_zero]

private theorem both_subnormal_step4_simple (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    FMulV6.resManAfterShiftOf f a b = 0 ∧
    FMulV6.roundBitAfterShiftOf f a b = false ∧
    FMulV6.stickyBitAfterShiftOf f a b = true := by
  have hOut := both_subnormal_outputSubnormal f hf hmb hm2 a b ha hb hA hB
  have hRSgt := both_subnormal_rightShift_gt f hf hmb hm2 a b ha hb hA hB
  have hRes : FMulV6.resManAfterShiftOf f a b = 0 := by
    unfold FMulV6.resManAfterShiftOf
    dsimp only
    simp only [hOut, ite_true]
    exact resManAfterShift_zero_of_gt f hf (FMulV6.step3Of f a b).expMulAdj
      (FMulV6.step3Of f a b).resMan hRSgt
  have hRound : FMulV6.roundBitAfterShiftOf f a b = false := by
    unfold FMulV6.roundBitAfterShiftOf
    dsimp only
    simp only [hOut, ite_true]
    exact roundBitAfterShift_false_of_gt f (FMulV6.step3Of f a b).expMulAdj
      (FMulV6.step3Of f a b).resMan hRSgt
  have hSticky : FMulV6.stickyBitAfterShiftOf f a b = true := by
    unfold FMulV6.stickyBitAfterShiftOf
    dsimp only
    simp only [hOut, ite_true]
    exact stickyBitAfterShift_true_of_gt f hf (FMulV6.step3Of f a b).roundBit
      (FMulV6.step3Of f a b).stickyBit (FMulV6.step3Of f a b).expMulAdj
      (FMulV6.step3Of f a b).resMan hRSgt
  exact ⟨hRes, hRound, hSticky⟩

private theorem both_subnormal_tinyAfterRound (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    FMulV6.tinyAfterRoundOf f a b rm = true := by
  have hExp := both_subnormal_step3_exp f hf hmb hm2 a b ha hb hA hB
  have hAfield : FMulV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
    simpa [FMulV6.isSubnormalA] using hA
  have hshpos := manLeftShiftOf_pos_of_subnormal f hf _ _ hAfield
  have hshposI : (1 : Int) ≤ (FMulV6.manLeftShiftOf f a b : Int) := by
    have h6 : 1 ≤ FMulV6.manLeftShiftOf f a b := by
      unfold FMulV6.manLeftShiftOf
      simp only [hA, ite_true]
      exact hshpos
    exact_mod_cast h6
  have hshleNat : FMulV6.manLeftShiftOf f a b ≤ f.mBits := by
    have hshiftA : FMulV6.manLeftShiftOf f a b =
        FMulV3.manLeftShiftOf f (f.manField a) := by
      unfold FMulV6.manLeftShiftOf
      simp [hA]
    rw [hshiftA]
    exact manLeftShiftOf_le f (f.manField a)
  have hshleI : (FMulV6.manLeftShiftOf f a b : Int) ≤ (f.mBits : Int) := by
    exact_mod_cast hshleNat
  have hm2I : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm2
  have hemin : f.eMin ≤ -(f.mBits : Int) - 1 := by
    rw [eMin_eq_local]
    omega
  unfold FMulV6.tinyAfterRoundOf
  dsimp only
  rw [hExp]
  have hlt : 2 * (f.eMin : Int) - (FMulV6.manLeftShiftOf f a b : Int) <
      f.eMin - 1 := by
    omega
  have hdec : decide (2 * (f.eMin : Int) -
      (FMulV6.manLeftShiftOf f a b : Int) < f.eMin - 1) = true := by
    simp [hlt]
  rw [hdec]
  simp

private theorem special_false_of_finiteNonzero (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    f.isZero x = false ∧ f.isInf x = false ∧ f.isNaN x = false ∧
      f.isSNaN x = false := by
  have hB : f.isFiniteNonzeroB x = true :=
    (Format.isFiniteNonzeroB_eq_true_iff f x).mpr hx
  have hz : f.isZero x = false := by
    by_cases h : f.isZero x = true
    · have hfalse : f.isFiniteNonzeroB x = false := by
        unfold Format.isFiniteNonzeroB
        simp [h]
      rw [hfalse] at hB
      cases hB
    · exact Bool.eq_false_iff.mpr h
  have hi : f.isInf x = false := by
    by_cases h : f.isInf x = true
    · have hfalse : f.isFiniteNonzeroB x = false := by
        unfold Format.isFiniteNonzeroB
        simp [h]
      rw [hfalse] at hB
      cases hB
    · exact Bool.eq_false_iff.mpr h
  have hn : f.isNaN x = false := by
    by_cases h : f.isNaN x = true
    · have hfalse : f.isFiniteNonzeroB x = false := by
        unfold Format.isFiniteNonzeroB
        simp [h]
      rw [hfalse] at hB
      cases hB
    · exact Bool.eq_false_iff.mpr h
  have hs : f.isSNaN x = false := by
    unfold Format.isSNaN
    simp [hn]
  exact ⟨hz, hi, hn, hs⟩

private theorem both_subnormal_finiteOf_expAfterPlus (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    (FMulV6.finiteOf f a b rm).expAfterPlus =
      BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
  let M := FMulV3.specM f a b
  let S := FMulV3.specS f a b
  let sign := FMulV3.specSign f a b
  let incBool := FAddV3.roundIncrementBool rm sign 0 M S
  let incNat := FAddV3.roundIncrement rm sign 0 M S
  have hcore := both_subnormal_spec_core f hf hmb hm2 a b ha hb hA hB
  rcases hcore with ⟨hKle, hKlt, hSspec, hQ0, hR, hSpos, hMpos, hMltHalf⟩
  have hm1 : 1 ≤ f.mBits := hf.2
  have hOut := both_subnormal_outputSubnormal f hf hmb hm2 a b ha hb hA hB
  have hstep4 := both_subnormal_step4_simple f hf hmb hm2 a b ha hb hA hB
  rcases hstep4 with ⟨hResMan4, hRound4, hSticky4⟩
  have hIncBool : FAddV2.roundingLogic rm sign false true false = incBool :=
    roundingLogic_zero_sticky_eq rm sign M S hSpos hMpos hMltHalf
  have hInc : FAddV2.roundingLogic rm sign
      (FMulV6.roundBitAfterShiftOf f a b) (FMulV6.stickyBitAfterShiftOf f a b)
      ((FMulV6.resManAfterShiftOf f a b).getLsbD 0) = incBool := by
    rw [hResMan4, hRound4, hSticky4]
    simpa using hIncBool
  let after0 := FMulV2.mantAfterPlus f (0 : BitVec f.mBits) incBool
  have hAfterToNat : after0.toNat = incNat := by
    dsimp [after0, incNat]
    rw [mantAfterPlus_toNat_local f (0#f.mBits) incBool]
    unfold FAddV3.roundIncrement
    simp [incBool]
  have hIncLt : incNat < 2 ^ f.mBits := by
    have hle := roundIncrement_le_one rm sign M S
    have hpow : 1 < 2 ^ f.mBits :=
      Nat.one_lt_two_pow (n := f.mBits) (by omega)
    dsimp [incNat]
    omega
  have hCarryFalse0 : after0.getLsbD f.mBits = false := by
    by_cases hc : after0.getLsbD f.mBits = true
    · exfalso
      have hlen : after0.toNat < 2 ^ (f.mBits + 1) := by
        have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have h2 := hIncLt
        rw [hAfterToNat]
        omega
      have hle := (getLsbD_eq_true_iff_two_pow_le after0 f.mBits hlen).mp hc
      rw [hAfterToNat] at hle
      omega
    · exact Bool.eq_false_iff.mpr hc
  have hExpShiftEq : FMulV6.expMulAdjAfterShiftOf f a b =
      FMulV3.expMulAdjAfterShiftOf f true (FMulV6.step3Of f a b).expMulAdj := by
    unfold FMulV6.expMulAdjAfterShiftOf
    dsimp only
    rw [hOut]
  have hIncE : FAddV2.roundingLogic rm (FMulV3.specSign f a b) false true false =
      incBool := by
    simpa [sign] using hIncBool
  have hlsbZero : (BitVec.getLsbD (0 : BitVec f.mBits) 0) = false := by simp
  unfold FMulV6.finiteOf
  dsimp only
  rw [hResMan4, hRound4, hSticky4, hlsbZero, hIncE, hExpShiftEq]
  rw [show FMulV2.mantAfterPlus f (0 : BitVec f.mBits) incBool = after0 from rfl,
    hCarryFalse0]
  unfold FMulV3.expMulAdjAfterPlusOf
  simp only [Bool.false_eq_true, ite_false]
  unfold FMulV3.expMulAdjAfterShiftOf
  simp only [ite_true]

private theorem both_subnormal_overflowOf_false (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    FMulV6.overflowOf f a b rm = false := by
  have hExp := both_subnormal_finiteOf_expAfterPlus f hf hmb hm2 a b rm ha hb hA hB
  unfold FMulV6.overflowOf
  rw [hExp]
  have he2 : 2 ≤ f.eBits := hf.1
  have hw : 1 ≤ f.eBits + 1 := by omega
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpowE
  have htoInt : (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt =
      -(f.bias : Int) := by
    apply toInt_ofInt_of_range_local (w := f.eBits + 1) hw
    · rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
      omega
    · rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI]
      omega
  rw [htoInt]
  have hnot : ¬ f.eMax < -(f.bias : Int) := by
    have heMax : f.eMax = (f.bias : Int) := rfl
    have hb0 : (0 : Int) ≤ (f.bias : Int) := by exact_mod_cast Nat.zero_le f.bias
    rw [heMax]
    omega
  simp [hnot]

private theorem flags_both_subnormal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    FMulV6.flags f a b rm tm =
      ({ invalid := false, divideByZero := false, overflow := false,
         underflow := true, inexact := true } : Flags) := by
  have hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true := by
    have haB : f.isFiniteNonzeroB a = true :=
      (Format.isFiniteNonzeroB_eq_true_iff f a).mpr ha
    have hbB : f.isFiniteNonzeroB b = true :=
      (Format.isFiniteNonzeroB_eq_true_iff f b).mpr hb
    simp [haB, hbB]
  have hov := both_subnormal_overflowOf_false f hf hmb hm2 a b rm ha hb hA hB
  have hOut := both_subnormal_outputSubnormal f hf hmb hm2 a b ha hb hA hB
  have hTinyA := both_subnormal_tinyAfterRound f hf hmb hm2 a b rm ha hb hA hB
  have hstep4 := both_subnormal_step4_simple f hf hmb hm2 a b ha hb hA hB
  rcases hstep4 with ⟨hResMan4, hRound4, hSticky4⟩
  have hspA := special_false_of_finiteNonzero f a ha
  have hspB := special_false_of_finiteNonzero f b hb
  rcases hspA with ⟨hzA, hiA, hnA, hsnA⟩
  rcases hspB with ⟨hzB, hiB, hnB, hsnB⟩
  cases tm with
  | before =>
      unfold FMulV6.flags FMulV6.tinyAfterShiftOf
      simp [hfin, hov, hRound4, hSticky4, hOut,
        hzA, hzB, hiA, hiB, hsnA, hsnB]
  | after =>
      unfold FMulV6.flags
      simp [hfin, hov, hRound4, hSticky4, hTinyA,
        hzA, hzB, hiA, hiB, hsnA, hsnB]

private theorem specResult_both_subnormal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    FMulV4.spec f a b rm =
      f.pack (BitVec.ofBool (FMulV3.specSign f a b))
        (BitVec.ofNat f.eBits 0)
        (BitVec.ofNat f.mBits
          (FAddV3.roundIncrement rm (FMulV3.specSign f a b) 0
            (FMulV3.specM f a b) (FMulV3.specS f a b))) := by
  let M := FMulV3.specM f a b
  let S := FMulV3.specS f a b
  let sign := FMulV3.specSign f a b
  let incNat := FAddV3.roundIncrement rm sign 0 M S
  have hm1 : 1 ≤ f.mBits := hf.2
  have hcore := both_subnormal_spec_core f hf hmb hm2 a b ha hb hA hB
  rcases hcore with ⟨hKle, hKlt, hSspec, hQ0, hR, hSpos, hMpos, hMltHalf⟩
  have hIncLt : incNat < 2 ^ f.mBits := by
    have hle := roundIncrement_le_one rm sign M S
    have hpow : 1 < 2 ^ f.mBits :=
      Nat.one_lt_two_pow (n := f.mBits) (by omega)
    dsimp [incNat]
    omega
  have hQAfter : FMulV3.specQAfter f a b rm = incNat := by
    unfold FMulV3.specQAfter
    rw [hQ0, hR]
    dsimp [incNat, sign, M, S]
    simp
  have hQNe : incNat ≠ 2 ^ f.mBits := by
    intro h
    rw [h] at hIncLt
    omega
  have hNotNormal : ¬ f.eMin ≤ FMulV3.specK f a b := by omega
  have hExpInt0 : FMulV3.specExpInt f a b rm = 0 := by
    unfold FMulV3.specExpInt
    rw [ite_eq_right hNotNormal]
    rw [hQAfter]
    simp [hQNe]
  have hMant : FMulV3.specMant f a b rm = incNat := by
    unfold FMulV3.specMant
    rw [ite_eq_right hNotNormal]
    rw [hQAfter]
    simp [hQNe]
  have hExp0 : FMulV3.specExp f a b rm = 0 := by
    unfold FMulV3.specExp
    rw [hExpInt0]
    simp
  have hSpec3 : FMulV3.spec f a b rm =
      f.pack (BitVec.ofBool (FMulV3.specSign f a b))
        (BitVec.ofNat f.eBits 0) (BitVec.ofNat f.mBits incNat) := by
    unfold FMulV3.spec
    rw [hExp0, hMant]
  have he2 : 2 ≤ f.eBits := hf.1
  have hmaxNonneg : (0 : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
    have hge : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits he2
    have hgeNat : 0 ≤ 2 ^ f.eBits - 2 := by omega
    exact_mod_cast hgeNat
  have hFiniteSpec : FMulV4.finiteSpec f a b rm =
      FMulV3.spec f a b rm := by
    unfold FMulV4.finiteSpec
    rw [hExpInt0]
    have hnot : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < 0 := by omega
    rw [ite_eq_right hnot]
  have hspA := special_false_of_finiteNonzero f a ha
  have hspB := special_false_of_finiteNonzero f b hb
  rcases hspA with ⟨hzA, hiA, hnA, hsnA⟩
  rcases hspB with ⟨hzB, hiB, hnB, hsnB⟩
  have hSelect : FMulV4.selectSpec f a b rm (FMulV4.finiteSpec f a b rm) =
      FMulV4.finiteSpec f a b rm := by
    unfold FMulV4.selectSpec
    simp [hzA, hzB, hiA, hiB, hnA, hnB]
  unfold FMulV4.spec
  rw [hSelect, hFiniteSpec, hSpec3]

private theorem specFlags_both_subnormal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hA : FMulV6.isSubnormalA f a = true)
    (hB : FMulV6.isSubnormalB f b = true) :
    FMulV5.specFlags f a b rm tm =
      ({ invalid := false, divideByZero := false, overflow := false,
         underflow := true, inexact := true } : Flags) := by
  have hcore := both_subnormal_spec_core f hf hmb hm2 a b ha hb hA hB
  rcases hcore with ⟨hKle, hKlt, hSspec, hQ0, hR, hSpos, hMpos, hMltHalf⟩
  have hm1 : 1 ≤ f.mBits := hf.2
  have he2 : 2 ≤ f.eBits := hf.1
  have hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true := by
    have haB : f.isFiniteNonzeroB a = true :=
      (Format.isFiniteNonzeroB_eq_true_iff f a).mpr ha
    have hbB : f.isFiniteNonzeroB b = true :=
      (Format.isFiniteNonzeroB_eq_true_iff f b).mpr hb
    simp [haB, hbB]
  have hNotNormal : ¬ f.eMin ≤ FMulV3.specK f a b := by omega
  have hExpLe1 : FMulV3.specExpInt f a b rm ≤ 1 := by
    unfold FMulV3.specExpInt
    rw [ite_eq_right hNotNormal]
    split <;> omega
  have hmaxgeNat : 1 ≤ 2 ^ f.eBits - 2 := by
    have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
    have hm1I : (1 : Int) ≤ (f.mBits : Int) := by exact_mod_cast hm1
    have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
    have hb2 : 2 ≤ f.bias := by omega
    omega
  have hmaxgeI : (1 : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
    exact_mod_cast hmaxgeNat
  have hOvCondFalse : decide (((2 ^ f.eBits - 2 : Nat) : Int) <
      FMulV3.specExpInt f a b rm) = false := by
    have hnot : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) <
        FMulV3.specExpInt f a b rm := by omega
    simp [hnot]
  have hRne : decide (FMulV3.specR f a b ≠ 0) = true := by
    rw [hR]
    simp [hMpos]
  have heMinNeg : f.eMin < 0 := by
    have hm2I : (f.mBits : Int) + 2 ≤ (f.bias : Int) := by exact_mod_cast hm2
    rw [eMin_eq_local]
    omega
  have hKltOne : FMulV3.specK f a b < f.eMin - 1 := by
    omega
  have hTinyAfter : FMulV5.specTinyAfterRound f a b rm = true := by
    unfold FMulV5.specTinyAfterRound
    have hdec : decide (FMulV3.specK f a b < f.eMin - 1) = true := by
      simp [hKltOne]
    simp [hdec]
  have hspA := special_false_of_finiteNonzero f a ha
  have hspB := special_false_of_finiteNonzero f b hb
  rcases hspA with ⟨hzA, hiA, hnA, hsnA⟩
  rcases hspB with ⟨hzB, hiB, hnB, hsnB⟩
  have hInvalid : (f.isSNaN a || f.isSNaN b) ||
      (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b) = false := by
    have h1 : (f.isSNaN a || f.isSNaN b) = false := by
      simp [hsnA, hsnB]
    have h2 : (f.isZero a && f.isInf b) = false := by
      simp [hzA]
    have h3 : (f.isInf a && f.isZero b) = false := by
      simp [hiA]
    simp [h1, h2, h3]
  cases tm with
  | before =>
      unfold FMulV5.specFlags
      simp [hfin, hOvCondFalse, hRne, hKlt, hsnA, hsnB, hzA, hzB, hiA, hiB]
  | after =>
      unfold FMulV5.specFlags
      simp [hfin, hOvCondFalse, hRne, hTinyAfter, hsnA, hsnB, hzA, hzB, hiA, hiB]

private theorem special_or_of_finiteB_false (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzeroB x = false) :
    (f.isNaN x || f.isInf x || f.isZero x) = true := by
  unfold Format.isFiniteNonzeroB at hx
  by_cases hz : f.isZero x = true
  · simp [hz]
  · by_cases hi : f.isInf x = true
    · simp [hi]
    · by_cases hn : f.isNaN x = true
      · simp [hn]
      · have htrue : (!(f.isZero x) && !(f.isInf x) && !(f.isNaN x)) = true := by
          simp [hz, hi, hn]
        rw [htrue] at hx
        cases hx

private theorem special_or_of_not_both_finite (f : Format)
    (a b : BitVec f.width)
    (hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false) :
    ((f.isNaN a || f.isNaN b) || (f.isInf a || f.isInf b) ||
      (f.isZero a || f.isZero b)) = true := by
  have hcases := Bool.and_eq_false_iff.mp hfin
  rcases hcases with ha | hb
  · have hsa := special_or_of_finiteB_false f a ha
    have hsa' : (f.isNaN a = true ∨ f.isInf a = true) ∨ f.isZero a = true := by
      simpa [Bool.or_eq_true] using hsa
    rcases hsa' with (h1 | h2) | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  · have hsb := special_or_of_finiteB_false f b hb
    have hsb' : (f.isNaN b = true ∨ f.isInf b = true) ∨ f.isZero b = true := by
      simpa [Bool.or_eq_true] using hsb
    rcases hsb' with (h1 | h2) | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]

private theorem select_irrelevant_of_not_both_finite (f : Format)
    (a b : BitVec f.width) (sign : Bool) (rm : RoundingMode)
    (x y : BitVec f.width)
    (hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false) :
    FMulV4.select f a b sign rm x = FMulV4.select f a b sign rm y := by
  have hAorB := special_or_of_not_both_finite f a b hfin
  unfold FMulV4.select
  by_cases c1 : (f.isNaN a || f.isNaN b) = true
  · simp [c1]
  · have c1f : (f.isNaN a || f.isNaN b) = false := Bool.eq_false_iff.mpr c1
    by_cases c2 : ((f.isZero a && f.isInf b) ||
        (f.isInf a && f.isZero b)) = true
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
          have hfalse : ((f.isNaN a || f.isNaN b) ||
              (f.isInf a || f.isInf b) || (f.isZero a || f.isZero b)) = false := by
            simp [c1f, c3f, c4f]
          rw [hfalse] at hAorB
          cases hAorB

private theorem flags_eq_v5_nonfinite (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode)
    (hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false) :
    FMulV6.flags f a b rm tm = FMulV5.flags f a b rm tm := by
  unfold FMulV6.flags FMulV5.flags FMulV6.tinyAfterShiftOf
  simp [hfin]

private theorem model_eq_v5_of_notboth (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (hm2 : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnotboth : ¬(FMulV6.isSubnormalA f a = true ∧
      FMulV6.isSubnormalB f b = true)) :
    FMulV6 f a b rm tm = FMulV5 f a b rm tm := by
  have hmul := mulAdjusted_eq_v3 f hf hmb hm2 a b ha hb hnotboth
  have hexp := expAdjusted_eq_v3 f hf hmb hm2 a b ha hb hnotboth
  have hres := finiteResult_eq_v4 f a b rm hmul hexp
  have hflags := flags_eq_v5 f a b rm tm hmul hexp
  unfold FMulV6 FMulV5 FMulV4
  rw [show ((f.signField a).getLsbD 0 != (f.signField b).getLsbD 0) =
      FMulV3.specSign f a b from rfl]
  rw [hres, hflags]

theorem FMulV6_correct : FMulV6_correct_statement := by
  unfold FMulV6_correct_statement
  intro f hf hm2 a b rm tm
  have hmb : f.mBits < f.bias := by
    have hm1 : 1 ≤ f.mBits := hf.2
    omega
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · have haB : f.isFiniteNonzeroB a = true :=
      (Bool.and_eq_true_iff.mp hfin).1
    have hbB : f.isFiniteNonzeroB b = true :=
      (Bool.and_eq_true_iff.mp hfin).2
    have ha : f.isFiniteNonzero a :=
      (Format.isFiniteNonzeroB_eq_true_iff f a).mp haB
    have hb : f.isFiniteNonzero b :=
      (Format.isFiniteNonzeroB_eq_true_iff f b).mp hbB
    by_cases hA : FMulV6.isSubnormalA f a = true
    · by_cases hB : FMulV6.isSubnormalB f b = true
      · have hspA := special_false_of_finiteNonzero f a ha
        have hspB := special_false_of_finiteNonzero f b hb
        rcases hspA with ⟨hzA, hiA, hnA, hsnA⟩
        rcases hspB with ⟨hzB, hiB, hnB, hsnB⟩
        have hsel : FMulV4.select f a b (FMulV3.specSign f a b) rm
            (FMulV6.finiteResult f a b rm) = FMulV6.finiteResult f a b rm := by
          unfold FMulV4.select
          simp [hzA, hzB, hiA, hiB, hnA, hnB]
        have hmodel : FMulV6 f a b rm tm =
            (f.pack (BitVec.ofBool (FMulV3.specSign f a b))
                (BitVec.ofNat f.eBits 0)
                (BitVec.ofNat f.mBits
                  (FAddV3.roundIncrement rm (FMulV3.specSign f a b) 0
                    (FMulV3.specM f a b) (FMulV3.specS f a b))),
              ({ invalid := false, divideByZero := false, overflow := false,
                 underflow := true, inexact := true } : Flags)) := by
          unfold FMulV6
          rw [hsel, finiteResult_both_subnormal f hf hmb hm2 a b rm ha hb hA hB,
            flags_both_subnormal f hf hmb hm2 a b rm tm ha hb hA hB]
        have hspec : FMulV6.spec f a b rm tm =
            (f.pack (BitVec.ofBool (FMulV3.specSign f a b))
                (BitVec.ofNat f.eBits 0)
                (BitVec.ofNat f.mBits
                  (FAddV3.roundIncrement rm (FMulV3.specSign f a b) 0
                    (FMulV3.specM f a b) (FMulV3.specS f a b))),
              ({ invalid := false, divideByZero := false, overflow := false,
                 underflow := true, inexact := true } : Flags)) := by
          unfold FMulV6.spec FMulV5.spec
          rw [specResult_both_subnormal f hf hmb hm2 a b rm ha hb hA hB,
            specFlags_both_subnormal f hf hmb hm2 a b rm tm ha hb hA hB]
        rw [hmodel, hspec]
      · have hnotboth : ¬(FMulV6.isSubnormalA f a = true ∧
            FMulV6.isSubnormalB f b = true) := by
          intro h; exact hB h.2
        rw [model_eq_v5_of_notboth f hf hmb hm2 a b rm tm ha hb hnotboth]
        exact FMulV5_correct f hf hmb a b rm tm
    · have hnotboth : ¬(FMulV6.isSubnormalA f a = true ∧
          FMulV6.isSubnormalB f b = true) := by
        intro h; exact hA h.1
      rw [model_eq_v5_of_notboth f hf hmb hm2 a b rm tm ha hb hnotboth]
      exact FMulV5_correct f hf hmb a b rm tm
  · have hfinFalse : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfin
    have hmodel : FMulV6 f a b rm tm = FMulV5 f a b rm tm := by
      unfold FMulV6 FMulV5 FMulV4
      rw [show ((f.signField a).getLsbD 0 != (f.signField b).getLsbD 0) =
          FMulV3.specSign f a b from rfl]
      rw [select_irrelevant_of_not_both_finite f a b (FMulV3.specSign f a b)
          rm (FMulV6.finiteResult f a b rm)
          (FMulV4.finiteResult f (FMulV3.specSign f a b)
            (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm)
          hfinFalse]
      rw [flags_eq_v5_nonfinite f a b rm tm hfinFalse]
    rw [hmodel]
    exact FMulV5_correct f hf hmb a b rm tm

end Fpu
