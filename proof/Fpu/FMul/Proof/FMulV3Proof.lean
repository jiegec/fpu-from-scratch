import Fpu.FMul.Impl.FMulV3
import Fpu.FMul.Spec.FMulV3Spec
import Fpu.FMul.Proof.FMulV2Proof
import Fpu.FAdd.Proof.FAddV3Proof
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 2000000

/-!
# Correctness of FMulV3

The proof first shows that step 1 produces the mathematical normalized
significand and exponent of each finite nonzero operand.  The product
normalization lemmas are then applied to those normalized significands;
the subnormal-result path is related to rounding the significand product
directly at the smallest-subnormal quantum.
-/

namespace Fpu

/-! ## Small arithmetic helpers -/

private theorem pow_two_intCast_mul_nat (w : Nat) (hw : 1 ≤ w) :
    ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
  have h := pow_two_eq_two_mul_pred w hw
  rw [h]
  simp [Int.natCast_mul]

private theorem toInt_ofNat_small {w d : Nat} (hw : 2 ≤ w)
    (hd : d < 2 ^ (w - 1)) :
    (BitVec.ofNat w d).toInt = (d : Int) := by
  rw [BitVec.toInt_ofNat']
  have hpow := pow_two_intCast_mul_nat w (by omega : 1 ≤ w)
  have hd' : (d : Int) < ((2 ^ (w - 1) : Nat) : Int) := by
    exact_mod_cast hd
  have hd0 : (0 : Int) ≤ d := by exact_mod_cast Nat.zero_le d
  apply Int.bmod_eq_of_le_mul_two
  · rw [hpow]
    omega
  · rw [hpow]
    omega

private theorem toInt_ofInt_of_range {w : Nat} (hw : 1 ≤ w) (x : Int)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x)
    (hhi : x < ((2 ^ (w - 1) : Nat) : Int)) :
    (BitVec.ofInt w x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat w hw
    rw [hpow]
    omega

private theorem toInt_add_of_range {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat w hw
    rw [hpow]
    omega

private theorem toInt_sub_of_range {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt - y.toInt)
    (hhi : x.toInt - y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat w hw
    rw [hpow]
    omega

private theorem zeroExtend_toNat_eq {w v : Nat} (h : w ≤ v) (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  calc
    x.toNat < 2 ^ w := x.isLt
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h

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
      simp [hq0, hR0, hne]
    · have hqpos : 0 < qlow := Nat.pos_of_ne_zero hq0
      have hmulpos : 0 < qlow * 2 ^ u :=
        Nat.mul_pos hqpos (Nat.two_pow_pos u)
      have hne2 : qlow * 2 ^ u ≠ 0 := Nat.ne_of_gt hmulpos
      simp [hq0, hR0, hne2]
    · have hRpos : 0 < R := Nat.pos_of_ne_zero hR0
      have hpos : 0 < qlow * 2 ^ u + R := by omega
      have hne : qlow * 2 ^ u + R ≠ 0 := Nat.ne_of_gt hpos
      simp [hq0, hR0, hne]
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

private theorem toNat_of_toInt_nonneg_lt {w : Nat} (x : BitVec w)
    (h0 : 0 ≤ x.toInt) (hlt : x.toInt < ((2 ^ w : Nat) : Int)) :
    x.toNat = x.toInt.toNat := by
  rw [bitvec_toNat_eq_mod_toInt x]
  have hmod : x.toInt % ((2 ^ w : Nat) : Int) = x.toInt :=
    Int.emod_eq_of_lt h0 hlt
  rw [hmod]

private theorem mantAfterPlus_toNat (f : Format) (r : BitVec f.mBits)
    (inc : Bool) :
    (FMulV2.mantAfterPlus f r inc).toNat =
      r.toNat + (if inc then 1 else 0) := by
  unfold FMulV2.mantAfterPlus
  let x := BitVec.zeroExtend (f.mBits + 1) r
  let y := BitVec.ofNat (f.mBits + 1) (if inc then 1 else 0)
  have hze : x.toNat = r.toNat := by
    dsimp [x]
    apply zeroExtend_toNat_eq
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

private theorem log2_mul_pow2 (a k : Nat) (ha : a ≠ 0) :
    Nat.log2 (a * 2 ^ k) = Nat.log2 a + k := by
  have hpowpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hne : a * 2 ^ k ≠ 0 := by
    intro hzero
    have : a = 0 ∨ 2 ^ k = 0 := Nat.mul_eq_zero.mp hzero
    omega
  have hlog := (Nat.log2_eq_iff ha).mp rfl
  rw [Nat.log2_eq_iff hne]
  constructor
  · calc
      2 ^ (Nat.log2 a + k) = 2 ^ Nat.log2 a * 2 ^ k := Nat.pow_add _ _ _
      _ ≤ a * 2 ^ k := Nat.mul_le_mul hlog.1 (Nat.le_refl _)
  · calc
      a * 2 ^ k < 2 ^ (Nat.log2 a + 1) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right hlog.2 hpowpos
      _ = 2 ^ (Nat.log2 a + k + 1) := by
        rw [← Nat.pow_add]
        congr 1
        omega

private theorem pow_eBits_eq_two_bias_add_two (f : Format) (hf : f.Valid) :
    2 ^ f.eBits = 2 * f.bias + 2 := by
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have h := pow_two_eq_two_mul_pred f.eBits he1
  have hb := Nat.one_le_two_pow (n := f.eBits - 1)
  unfold Format.bias
  omega

private theorem pow_eBits_add_one_eq (f : Format) (hf : f.Valid) :
    2 ^ (f.eBits + 1) = 4 * f.bias + 4 := by
  have h := pow_eBits_eq_two_bias_add_two f hf
  rw [show f.eBits + 1 = (f.eBits + 1) from rfl, Nat.pow_succ, h]
  omega

private theorem eMin_eq (f : Format) : f.eMin = 1 - (f.bias : Int) := rfl

/-! ## Step 1: operand normalization -/

theorem FMulV3.manActualOf_toNat (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits) :
    (FMulV3.manActualOf f e m).toNat = FMulV3.normMan f e m := by
  have hm1 : 1 ≤ f.mBits := hf.2
  by_cases hsub : FMulV3.isSubnormalField f e m = true
  · -- subnormal: shift the mantissa so its highest set bit reaches bit mBits
    have hmne : m.toNat ≠ 0 := by
      simp [FMulV3.isSubnormalField, decide_eq_true_eq] at hsub
      exact hsub.2
    have hspec : FMulV3.specIsSubnormal f e m = true := by
      simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hsub
    let i := Nat.log2 m.toNat
    let sh := f.mBits - i
    have hmlo : 2 ^ i ≤ m.toNat := (Nat.log2_self_le hmne)
    have hmhi : m.toNat < 2 ^ (i + 1) := (Nat.log2_eq_iff hmne).mp rfl |>.2
    have hi_lt : i < f.mBits := by
      have h := Nat.log2_lt hmne (k := f.mBits)
      exact h.mpr m.isLt
    have hsh_eq : sh = f.mBits - i := rfl
    have hnorm_lt : m.toNat * 2 ^ sh < 2 ^ (f.mBits + 1) := by
      calc
        m.toNat * 2 ^ sh < 2 ^ (i + 1) * 2 ^ sh :=
          Nat.mul_lt_mul_of_pos_right hmhi (Nat.two_pow_pos sh)
        _ = 2 ^ (i + 1 + sh) := (Nat.pow_add _ _ _).symm
        _ = 2 ^ (f.mBits + 1) := by
          congr 1
          dsimp [sh]
          omega
    have hsh_def : FMulV3.manLeftShiftOf f m = sh := by
      unfold FMulV3.manLeftShiftOf
      simp [hmne, sh, i]
    unfold FMulV3.manActualOf
    simp only [hsub, if_true]
    unfold FMulV3.manNormalizedOf
    rw [hsh_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnorm_lt]
    unfold FMulV3.normMan
    simp only [hspec, if_true]
    rfl
  · have hsubf : FMulV3.isSubnormalField f e m = false :=
      Bool.eq_false_iff.mpr hsub
    have hspecf : FMulV3.specIsSubnormal f e m = false := by
      simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hsubf
    unfold FMulV3.manActualOf
    simp only [hsubf, Bool.false_eq_true, if_false]
    have hman : m.toNat < 2 ^ f.mBits := m.isLt
    have hsum : m.toNat + 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
      have hpow : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      omega
    have hlt1 : m.toNat % 2 ^ (f.mBits + 1) = m.toNat := by
      apply Nat.mod_eq_of_lt
      omega
    have hlt2 : 2 ^ f.mBits % 2 ^ (f.mBits + 1) = 2 ^ f.mBits := by
      apply Nat.mod_eq_of_lt
      have hpow : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      have hp := Nat.two_pow_pos f.mBits
      omega
    have hsumlt : (BitVec.zeroExtend (f.mBits + 1) m).toNat
        + (BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)).toNat <
        2 ^ (f.mBits + 1) := by
      rw [zeroExtend_toNat_eq (by omega) m, BitVec.toNat_ofNat, hlt2]
      simpa [hlt1] using hsum
    rw [BitVec.toNat_add_of_lt hsumlt]
    rw [zeroExtend_toNat_eq (by omega) m, BitVec.toNat_ofNat, hlt2]
    unfold FMulV3.normMan
    simp [hspecf]
    omega

theorem FMulV3.expActualOf_toInt_subnormal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hsub : FMulV3.isSubnormalField f e m = true) :
    (FMulV3.expActualOf f e m).toInt =
      FMulV3.normExp f e m := by
  let w := f.eBits + 1
  let sh := FMulV3.manLeftShiftOf f m
  have hm1 : 1 ≤ f.mBits := hf.2
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have hw : 1 ≤ w := by omega
  have hw2 : 2 ≤ w := by omega
  have hw_eq : w - 1 = f.eBits := by dsimp [w]
  have hpow2 : 2 ^ f.eBits = 2 * f.bias + 2 :=
    pow_eBits_eq_two_bias_add_two f hf
  have hmne : m.toNat ≠ 0 := by
    simp [FMulV3.isSubnormalField, decide_eq_true_eq] at hsub
    exact hsub.2
  have hshle : sh ≤ f.mBits := by
    dsimp [sh, FMulV3.manLeftShiftOf]
    simp [hmne]
  have hshlt : sh < 2 ^ f.eBits := by
    have hbpos : 0 < f.bias := by omega
    omega
  have hpart1 : (FMulV3.expUnbiasedOf f e m).toInt = f.eMin := by
    unfold FMulV3.expUnbiasedOf
    simp only [hsub, if_true]
    have hfits := pow_eBits_eq_two_bias_add_two f hf
    have hlo : -((2 ^ (f.eBits - 1) : Nat) : Int) ≤ f.eMin := by
      rw [eMin_eq]
      have hb : (2 ^ (f.eBits - 1) : Nat) = f.bias + 1 := by
        unfold Format.bias
        have hbpos := Nat.one_le_two_pow (n := f.eBits - 1)
        omega
      rw [hb]
      omega
    have hhi : f.eMin < ((2 ^ (f.eBits - 1) : Nat) : Int) := by
      rw [eMin_eq]
      have hb : (2 ^ (f.eBits - 1) : Nat) = f.bias + 1 := by
        unfold Format.bias
        have hbpos := Nat.one_le_two_pow (n := f.eBits - 1)
        omega
      rw [hb]
      omega
    exact toInt_ofInt_of_range (w := f.eBits) he1 f.eMin hlo hhi
  have hpart1' : (BitVec.signExtend w (FMulV3.expUnbiasedOf f e m)).toInt =
      f.eMin := by
    rw [toInt_signExtend_of_le he1 (by omega)]
    exact hpart1
  have hpart2 : (BitVec.ofNat w sh).toInt = (sh : Int) := by
    apply toInt_ofNat_small hw2
    rw [hw_eq]
    exact hshlt
  have hsubspec : FMulV3.specIsSubnormal f e m = true := by
    simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hsub
  have hnormEq : f.eMin - (sh : Int) = FMulV3.normExp f e m := by
    unfold FMulV3.normExp
    simp [hsubspec, sh, FMulV3.manLeftShiftOf, hmne, hsub]
  unfold FMulV3.expActualOf
  rw [show (if FMulV3.isSubnormalField f e m then
      BitVec.signExtend w (FMulV3.expUnbiasedOf f e m)
        - BitVec.ofNat w (FMulV3.manLeftShiftOf f m)
    else BitVec.signExtend w (FMulV3.expUnbiasedOf f e m)) =
      BitVec.signExtend w (FMulV3.expUnbiasedOf f e m)
        - BitVec.ofNat w sh from by simp [hsub, sh]]
  have hlo : -((2 ^ (w - 1) : Nat) : Int) ≤
      (BitVec.signExtend w (FMulV3.expUnbiasedOf f e m)).toInt
        - (BitVec.ofNat w sh).toInt := by
    rw [hpart1', hpart2, hw_eq]
    rw [eMin_eq]
    have hpow3 : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
      exact_mod_cast hpow2
    have hshleI : (sh : Int) ≤ (f.mBits : Int) := by exact_mod_cast hshle
    have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
    rw [hpow3]
    omega
  have hhi : (BitVec.signExtend w (FMulV3.expUnbiasedOf f e m)).toInt
        - (BitVec.ofNat w sh).toInt < ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hpart1', hpart2, hw_eq]
    have hpow3 : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
      exact_mod_cast hpow2
    rw [eMin_eq, hpow3]
    have hshleI : (sh : Int) ≥ 0 := by exact_mod_cast Nat.zero_le sh
    have hbias_pos : (0 : Int) ≤ (f.bias : Int) := by exact_mod_cast (show 0 ≤ f.bias by omega)
    omega
  rw [toInt_sub_of_range hw _ _ hlo hhi, hpart1', hpart2]
  exact hnormEq

theorem FMulV3.expActualOf_toInt_normal (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hsub : FMulV3.isSubnormalField f e m = false)
    (he1 : 1 ≤ e.toNat) (he2 : e.toNat ≤ 2 ^ f.eBits - 2) :
    (FMulV3.expActualOf f e m).toInt =
      FMulV3.normExp f e m := by
  have he_ge2 : 2 ≤ f.eBits := hf.1
  have he : 1 ≤ f.eBits := by omega
  have hspecf : FMulV3.specIsSubnormal f e m = false := by
    simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hsub
  unfold FMulV3.expActualOf
  simp only [hsub, Bool.false_eq_true, if_false]
  rw [toInt_signExtend_of_le he (by omega)]
  unfold FMulV3.expUnbiasedOf
  simp only [hsub, Bool.false_eq_true, if_false]
  rw [expActual_toInt f hf e he1 he2]
  unfold FMulV3.normExp
  simp [hspecf]

theorem FMulV3.expActualOf_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    (FMulV3.expActualOf f (f.expField x) (f.manField x)).toInt =
      FMulV3.normExp f (f.expField x) (f.manField x) := by
  let e := f.expField x
  let m := f.manField x
  change (FMulV3.expActualOf f e m).toInt = FMulV3.normExp f e m
  by_cases he0 : e.toNat = 0
  · have hx2 := hx.2
    change e.toNat ≠ 0 ∨ m.toNat ≠ 0 at hx2
    have hmne : m.toNat ≠ 0 := by
      cases hx2 with
      | inl hne => exact absurd he0 hne
      | inr hm => exact hm
    have hsub : FMulV3.isSubnormalField f e m = true := by
      simp [FMulV3.isSubnormalField, decide_eq_true_eq, he0, hmne]
    exact FMulV3.expActualOf_toInt_subnormal f hf hmb e m hsub
  · have hsubf : FMulV3.isSubnormalField f e m = false := by
      simp [FMulV3.isSubnormalField, he0]
    have hepos : 1 ≤ e.toNat := by omega
    have hx1 := hx.1
    change e.toNat ≠ 2 ^ f.eBits - 1 at hx1
    have helt : e.toNat < 2 ^ f.eBits := by
      dsimp [e]
      exact expField_toNat_lt f x
    have heupper : e.toNat ≤ 2 ^ f.eBits - 2 := by omega
    exact FMulV3.expActualOf_toInt_normal f hf e m hsubf hepos heupper

private theorem round_or_sticky_eq (R u : Nat) (hu : 1 ≤ u) :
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

/-! ## Product normalization on arbitrary normalized significands -/

private def manBitsOfActual (f : Format) (a : BitVec (f.mBits + 1)) :
    BitVec f.mBits :=
  BitVec.ofNat f.mBits (a.toNat - 2 ^ f.mBits)

private theorem manBitsOfActual_toNat (f : Format)
    (a : BitVec (f.mBits + 1)) (hhi : a.toNat < 2 ^ (f.mBits + 1)) :
    (manBitsOfActual f a).toNat = a.toNat - 2 ^ f.mBits := by
  unfold manBitsOfActual
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

private theorem manWithOne_manBitsOfActual (f : Format) (hf : f.Valid)
    (a : BitVec (f.mBits + 1))
    (hlo : 2 ^ f.mBits ≤ a.toNat)
    (hhi : a.toNat < 2 ^ (f.mBits + 1)) :
    f.manWithOne (manBitsOfActual f a) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [manWithOne_toNat f hf, manBitsOfActual_toNat f a hhi]
  omega

private theorem mulOf_eq_mul (f : Format) (hf : f.Valid)
    (a b : BitVec (f.mBits + 1))
    (halo : 2 ^ f.mBits ≤ a.toNat)
    (hahi : a.toNat < 2 ^ (f.mBits + 1))
    (hblo : 2 ^ f.mBits ≤ b.toNat)
    (hbhi : b.toNat < 2 ^ (f.mBits + 1)) :
    FMulV3.mulOf f a b =
      FMulV1.mul f (manBitsOfActual f a) (manBitsOfActual f b) := by
  unfold FMulV3.mulOf FMulV1.mul
  rw [manWithOne_manBitsOfActual f hf a halo hahi,
    manWithOne_manBitsOfActual f hf b hblo hbhi]

private theorem exactProdXY_eq_of_actual (f : Format) (hf : f.Valid)
    (a b : BitVec (f.mBits + 1))
    (halo : 2 ^ f.mBits ≤ a.toNat)
    (hahi : a.toNat < 2 ^ (f.mBits + 1))
    (hblo : 2 ^ f.mBits ≤ b.toNat)
    (hbhi : b.toNat < 2 ^ (f.mBits + 1)) :
    FMulV1.exactProdXY f (manBitsOfActual f a) (manBitsOfActual f b) =
      a.toNat * b.toNat := by
  unfold FMulV1.exactProdXY
  rw [manBitsOfActual_toNat f a hahi, manBitsOfActual_toNat f b hbhi]
  have ha : 2 ^ f.mBits + (a.toNat - 2 ^ f.mBits) = a.toNat := by omega
  have hb : 2 ^ f.mBits + (b.toNat - 2 ^ f.mBits) = b.toNat := by omega
  rw [ha, hb]

theorem FMulV3.mulOf_toNat (f : Format) (a b : BitVec (f.mBits + 1)) :
    (FMulV3.mulOf f a b).toNat = a.toNat * b.toNat := by
  unfold FMulV3.mulOf
  rw [BitVec.toNat_mul, zeroExtend_toNat_eq (by omega) a,
    zeroExtend_toNat_eq (by omega) b]
  apply Nat.mod_eq_of_lt
  have ha := a.isLt
  have hb := b.isLt
  have hprod := Nat.mul_lt_mul'' ha hb
  have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) =
      2 ^ (2 * f.mBits + 2) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  omega

theorem FMulV3.mulOf_carry_iff (f : Format) (a b : BitVec (f.mBits + 1)) :
    (FMulV3.mulOf f a b).getLsbD (2 * f.mBits + 1) = true ↔
      2 ^ (2 * f.mBits + 1) ≤ a.toNat * b.toNat := by
  have hlt : (FMulV3.mulOf f a b).toNat <
      2 ^ ((2 * f.mBits + 1) + 1) := by
    rw [FMulV3.mulOf_toNat]
    have ha := a.isLt
    have hb := b.isLt
    have hprod := Nat.mul_lt_mul'' ha hb
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) =
        2 ^ ((2 * f.mBits + 1) + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    omega
  have h := getLsbD_eq_true_iff_two_pow_le (FMulV3.mulOf f a b)
    (2 * f.mBits + 1) hlt
  simpa [FMulV3.mulOf_toNat] using h

theorem FMulV3.mulOf_log2 (f : Format) (a b : BitVec (f.mBits + 1))
    (halo : 2 ^ f.mBits ≤ a.toNat)
    (hahi : a.toNat < 2 ^ (f.mBits + 1))
    (hblo : 2 ^ f.mBits ≤ b.toNat)
    (hbhi : b.toNat < 2 ^ (f.mBits + 1)) :
    Nat.log2 (a.toNat * b.toNat) =
      2 * f.mBits +
        (if (FMulV3.mulOf f a b).getLsbD (2 * f.mBits + 1)
          then 1 else 0) := by
  let M := a.toNat * b.toNat
  let c := (FMulV3.mulOf f a b).getLsbD (2 * f.mBits + 1)
  have hMlo : 2 ^ (2 * f.mBits) ≤ M := by
    calc
      2 ^ (2 * f.mBits) = 2 ^ f.mBits * 2 ^ f.mBits := by
        rw [show 2 * f.mBits = f.mBits + f.mBits by omega, Nat.pow_add]
      _ ≤ a.toNat * b.toNat := Nat.mul_le_mul halo hblo
  have hMhi : M < 2 ^ (2 * f.mBits + 2) := by
    have hprod := Nat.mul_lt_mul'' hahi hbhi
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) =
        2 ^ (2 * f.mBits + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    omega
  have hMne : M ≠ 0 := by
    have hpos : 0 < 2 ^ (2 * f.mBits) := Nat.two_pow_pos _
    omega
  have hcarry := FMulV3.mulOf_carry_iff f a b
  rw [Nat.log2_eq_iff hMne]
  change 2 ^ (2 * f.mBits + (if c then 1 else 0)) ≤ M ∧
    M < 2 ^ ((2 * f.mBits + (if c then 1 else 0)) + 1)
  constructor
  · by_cases hc : c = true
    · have hle : 2 ^ (2 * f.mBits + 1) ≤ M := hcarry.mp hc
      simpa [hc] using hle
    · have hcf : c = false := Bool.eq_false_iff.mpr hc
      simpa [hcf] using hMlo
  · by_cases hc : c = true
    · have hlt : M < 2 ^ (2 * f.mBits + 2) := hMhi
      simpa [hc] using hlt
    · have hcf : c = false := Bool.eq_false_iff.mpr hc
      have hnot : ¬ 2 ^ (2 * f.mBits + 1) ≤ M := by
        intro hle
        have htrue : c = true := hcarry.mpr hle
        rw [hcf] at htrue
        exact Bool.noConfusion htrue
      have hlt : M < 2 ^ (2 * f.mBits + 1) := by omega
      simpa [hcf] using hlt

theorem FMulV3.resMan3_toNat (f : Format) (hf : f.Valid)
    (a b : BitVec (f.mBits + 1))
    (halo : 2 ^ f.mBits ≤ a.toNat)
    (hahi : a.toNat < 2 ^ (f.mBits + 1))
    (hblo : 2 ^ f.mBits ≤ b.toNat)
    (hbhi : b.toNat < 2 ^ (f.mBits + 1)) :
    (FMulV2.resManOf f (FMulV3.mulOf f a b)).toNat =
      a.toNat * b.toNat /
          2 ^ (Nat.log2 (a.toNat * b.toNat) - f.mBits) - 2 ^ f.mBits := by
  let ma := manBitsOfActual f a
  let mb := manBitsOfActual f b
  have hmul := mulOf_eq_mul f hf a b halo hahi hblo hbhi
  have hexact := exactProdXY_eq_of_actual f hf a b halo hahi hblo hbhi
  have hres := FMulV1.resMan_toNat f hf ma mb
  unfold FMulV2.resManOf
  rw [hmul, hres]
  unfold FMulV1.specMantXY
  rw [hexact]

theorem FMulV3.roundBit3_eq (f : Format) (hf : f.Valid)
    (a b : BitVec (f.mBits + 1))
    (halo : 2 ^ f.mBits ≤ a.toNat)
    (hahi : a.toNat < 2 ^ (f.mBits + 1))
    (hblo : 2 ^ f.mBits ≤ b.toNat)
    (hbhi : b.toNat < 2 ^ (f.mBits + 1)) :
    FMulV2.roundBitOf f (FMulV3.mulOf f a b) =
      decide (2 ^ (Nat.log2 (a.toNat * b.toNat) - f.mBits - 1) ≤
        a.toNat * b.toNat % 2 ^ (Nat.log2 (a.toNat * b.toNat) - f.mBits)) := by
  let ma := manBitsOfActual f a
  let mb := manBitsOfActual f b
  have hmul := mulOf_eq_mul f hf a b halo hahi hblo hbhi
  have hexact := exactProdXY_eq_of_actual f hf a b halo hahi hblo hbhi
  have hrb := FMulV2.roundBitOf_eq f hf ma mb
  unfold FMulV2.specRXY at hrb
  have hspecU : FMulV2.specUXY f ma mb =
      Nat.log2 (a.toNat * b.toNat) - f.mBits := by
    unfold FMulV2.specUXY
    rw [hexact]
  rw [hspecU, hexact] at hrb
  rw [hmul]
  exact hrb

theorem FMulV3.stickyBit3_eq (f : Format) (hf : f.Valid)
    (a b : BitVec (f.mBits + 1))
    (halo : 2 ^ f.mBits ≤ a.toNat)
    (hahi : a.toNat < 2 ^ (f.mBits + 1))
    (hblo : 2 ^ f.mBits ≤ b.toNat)
    (hbhi : b.toNat < 2 ^ (f.mBits + 1)) :
    FMulV2.stickyBitOf f (FMulV3.mulOf f a b) =
      decide ((a.toNat * b.toNat %
          2 ^ (Nat.log2 (a.toNat * b.toNat) - f.mBits)) %
        2 ^ (Nat.log2 (a.toNat * b.toNat) - f.mBits - 1) ≠ 0) := by
  let ma := manBitsOfActual f a
  let mb := manBitsOfActual f b
  have hmul := mulOf_eq_mul f hf a b halo hahi hblo hbhi
  have hexact := exactProdXY_eq_of_actual f hf a b halo hahi hblo hbhi
  have hrb := FMulV2.stickyBitOf_eq f hf ma mb
  unfold FMulV2.specRXY at hrb
  have hspecU : FMulV2.specUXY f ma mb =
      Nat.log2 (a.toNat * b.toNat) - f.mBits := by
    unfold FMulV2.specUXY
    rw [hexact]
  rw [hspecU, hexact] at hrb
  rw [hmul]
  exact hrb

theorem FMulV3.resMan3_lsb_eq (f : Format) (hf : f.Valid)
    (a b : BitVec (f.mBits + 1))
    (halo : 2 ^ f.mBits ≤ a.toNat)
    (hahi : a.toNat < 2 ^ (f.mBits + 1))
    (hblo : 2 ^ f.mBits ≤ b.toNat)
    (hbhi : b.toNat < 2 ^ (f.mBits + 1)) :
    (FMulV2.resManOf f (FMulV3.mulOf f a b)).getLsbD 0 =
      decide ((a.toNat * b.toNat /
          2 ^ (Nat.log2 (a.toNat * b.toNat) - f.mBits)) % 2 = 1) := by
  let ma := manBitsOfActual f a
  let mb := manBitsOfActual f b
  have hmul := mulOf_eq_mul f hf a b halo hahi hblo hbhi
  have hexact := exactProdXY_eq_of_actual f hf a b halo hahi hblo hbhi
  have hrb := FMulV2.resMan_lsb_eq f hf ma mb
  unfold FMulV2.specQXY FMulV2.specUXY at hrb
  rw [hexact] at hrb
  rw [hmul]
  exact hrb

theorem FMulV3.normMan_bounds (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits) :
    2 ^ f.mBits ≤ FMulV3.normMan f e m ∧
      FMulV3.normMan f e m < 2 ^ (f.mBits + 1) := by
  by_cases hsub : FMulV3.isSubnormalField f e m = true
  · have hmne : m.toNat ≠ 0 := by
      simp [FMulV3.isSubnormalField, decide_eq_true_eq] at hsub
      exact hsub.2
    have hspec : FMulV3.specIsSubnormal f e m = true := by
      simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hsub
    let i := Nat.log2 m.toNat
    let sh := f.mBits - i
    have hmlo : 2 ^ i ≤ m.toNat := Nat.log2_self_le hmne
    have hmhi : m.toNat < 2 ^ (i + 1) := (Nat.log2_eq_iff hmne).mp rfl |>.2
    have hi_lt : i < f.mBits := (Nat.log2_lt hmne (k := f.mBits)).mpr m.isLt
    have hshle : sh ≤ f.mBits := by dsimp [sh]; omega
    have hlo : 2 ^ f.mBits ≤ m.toNat * 2 ^ sh := by
      calc
        2 ^ f.mBits = 2 ^ i * 2 ^ sh := by
          rw [← Nat.pow_add]
          congr 1
          dsimp [sh]
          omega
        _ ≤ m.toNat * 2 ^ sh := Nat.mul_le_mul_right _ hmlo
    have hhi : m.toNat * 2 ^ sh < 2 ^ (f.mBits + 1) := by
      calc
        m.toNat * 2 ^ sh < 2 ^ (i + 1) * 2 ^ sh :=
          Nat.mul_lt_mul_of_pos_right hmhi (Nat.two_pow_pos sh)
        _ = 2 ^ (i + 1 + sh) := (Nat.pow_add _ _ _).symm
        _ = 2 ^ (f.mBits + 1) := by
          congr 1
          dsimp [sh]
          omega
    unfold FMulV3.normMan
    simp only [hspec, ite_true]
    exact ⟨hlo, hhi⟩
  · have hspecf : FMulV3.specIsSubnormal f e m = false := by
      have hsubf : FMulV3.isSubnormalField f e m = false :=
        Bool.eq_false_iff.mpr hsub
      simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hsubf
    unfold FMulV3.normMan
    simp only [hspecf, Bool.false_eq_true, ite_false]
    have hman : m.toNat < 2 ^ f.mBits := m.isLt
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    constructor <;> omega

theorem FMulV3.normExp_bounds (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    f.eMin - (f.mBits : Int) ≤
        FMulV3.normExp f (f.expField x) (f.manField x) ∧
      FMulV3.normExp f (f.expField x) (f.manField x) ≤ (f.bias : Int) := by
  let e := f.expField x
  let m := f.manField x
  change f.eMin - (f.mBits : Int) ≤ FMulV3.normExp f e m ∧
    FMulV3.normExp f e m ≤ (f.bias : Int)
  have helt : e.toNat < 2 ^ f.eBits := by
    dsimp [e]
    exact expField_toNat_lt f x
  have hmlt : m.toNat < 2 ^ f.mBits := by
    dsimp [m]
    exact manField_toNat_lt f x
  have hpow := pow_eBits_eq_two_bias_add_two f hf
  have hbposNat : 1 ≤ f.bias := by
    have hm1 := hf.2
    omega
  have hbposI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hbposNat
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  by_cases he0 : e.toNat = 0
  · have hx2 := hx.2
    change e.toNat ≠ 0 ∨ m.toNat ≠ 0 at hx2
    have hmne : m.toNat ≠ 0 := by
      cases hx2 with
      | inl hne => exact absurd he0 hne
      | inr hm => exact hm
    have hsub : FMulV3.specIsSubnormal f e m = true := by
      simp [FMulV3.specIsSubnormal, decide_eq_true_eq, he0, hmne]
    have hlog_lt : Nat.log2 m.toNat < f.mBits :=
      (Nat.log2_lt hmne (k := f.mBits)).mpr hmlt
    have hsh : FMulV3.manLeftShiftOf f m =
        f.mBits - Nat.log2 m.toNat := by
      unfold FMulV3.manLeftShiftOf
      simp [hmne]
    have hshle : FMulV3.manLeftShiftOf f m ≤ f.mBits := by
      rw [hsh]
      omega
    have hshleI : (FMulV3.manLeftShiftOf f m : Int) ≤ (f.mBits : Int) := by
      exact_mod_cast hshle
    unfold FMulV3.normExp
    simp only [hsub, ite_true]
    rw [eMin_eq]
    constructor <;> omega
  · have hepos : 1 ≤ e.toNat := by omega
    have hx1 := hx.1
    change e.toNat ≠ 2 ^ f.eBits - 1 at hx1
    have heupper : e.toNat ≤ 2 ^ f.eBits - 2 := by omega
    have hnotsub : FMulV3.specIsSubnormal f e m = false := by
      simp [FMulV3.specIsSubnormal, he0]
    unfold FMulV3.normExp
    simp only [hnotsub, Bool.false_eq_true, ite_false]
    have hpowI : ((2 ^ f.eBits : Nat) : Int) =
        2 * (f.bias : Int) + 2 := by exact_mod_cast hpow
    have heposI : (1 : Int) ≤ (e.toNat : Int) := by exact_mod_cast hepos
    have heupperI : (e.toNat : Int) ≤ 2 * (f.bias : Int) := by
      have h : (e.toNat : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
        exact_mod_cast heupper
      have hsub : ((2 ^ f.eBits - 2 : Nat) : Int) =
          ((2 ^ f.eBits : Nat) : Int) - 2 := by
        exact Int.ofNat_sub (by
          have hge := pow_two_ge_two f.eBits hf.1
          omega)
      rw [hsub, hpowI] at h
      omega
    rw [eMin_eq]
    constructor <;> omega

theorem FMulV3.expMulOf_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (a b : BitVec (f.eBits + 1))
    (haloa : f.eMin - (f.mBits : Int) ≤ a.toInt)
    (hhia : a.toInt ≤ (f.bias : Int))
    (halob : f.eMin - (f.mBits : Int) ≤ b.toInt)
    (hhib : b.toInt ≤ (f.bias : Int)) :
    (FMulV3.expMulOf f a b).toInt = a.toInt + b.toInt := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hw : 1 ≤ f.eBits + 2 := by omega
  have hpowE1 := pow_eBits_add_one_eq f hf
  have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega]
    exact_mod_cast hpowE1
  have hbposNat : 1 ≤ f.bias := by
    have hm1 := hf.2
    omega
  have hbposI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hbposNat
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  have haloa' : 1 - (f.bias : Int) - (f.mBits : Int) ≤ a.toInt := by
    have h := haloa
    rw [eMin_eq] at h
    exact h
  have halob' : 1 - (f.bias : Int) - (f.mBits : Int) ≤ b.toInt := by
    have h := halob
    rw [eMin_eq] at h
    exact h
  have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
      a.toInt + b.toInt := by
    rw [hpowW]
    omega
  have hhi : a.toInt + b.toInt <
      ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
    rw [hpowW]
    omega
  have hae : (BitVec.signExtend (f.eBits + 2) a).toInt = a.toInt :=
    toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1) (by omega) a
  have hbe : (BitVec.signExtend (f.eBits + 2) b).toInt = b.toInt :=
    toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1) (by omega) b
  have hlo' : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
      (BitVec.signExtend (f.eBits + 2) a).toInt
        + (BitVec.signExtend (f.eBits + 2) b).toInt := by
    rw [hae, hbe]
    exact hlo
  have hhi' : (BitVec.signExtend (f.eBits + 2) a).toInt
        + (BitVec.signExtend (f.eBits + 2) b).toInt <
      ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
    rw [hae, hbe]
    exact hhi
  unfold FMulV3.expMulOf
  rw [toInt_add_of_range hw _ _ hlo' hhi', hae, hbe]

theorem FMulV3.expMulAdjOf_toInt (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (carry : Bool)
    (x : BitVec (f.eBits + 2))
    (hlo : 2 * (f.eMin - (f.mBits : Int)) ≤ x.toInt)
    (hhi : x.toInt ≤ 2 * (f.bias : Int)) :
    (FMulV3.expMulAdjOf f carry x).toInt =
      x.toInt + (if carry then (1 : Int) else 0) := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hw : 1 ≤ f.eBits + 2 := by omega
  have hpowE1 := pow_eBits_add_one_eq f hf
  have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega]
    exact_mod_cast hpowE1
  have hbposNat : 1 ≤ f.bias := by
    have hm1 := hf.2
    omega
  have hbposI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hbposNat
  have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
  unfold FMulV3.expMulAdjOf
  by_cases hc : carry = true
  · have hOne : (BitVec.ofNat (f.eBits + 2) 1).toInt = (1 : Int) := by
      apply toInt_ofNat_small (by omega)
      have hp : 1 < 2 ^ (f.eBits + 1) := by
        have h1 : 2 ^ 1 ≤ 2 ^ (f.eBits + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact hp
    have hloAdd : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
        x.toInt + (BitVec.ofNat (f.eBits + 2) 1).toInt := by
      rw [hpowW, hOne]
      have hlow := hlo
      rw [eMin_eq] at hlow
      omega
    have hhiAdd : x.toInt + (BitVec.ofNat (f.eBits + 2) 1).toInt <
        ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
      rw [hpowW, hOne]
      omega
    simp only [hc, ite_true]
    rw [toInt_add_of_range hw _ _ hloAdd hhiAdd, hOne]
  · have hcf : carry = false := Bool.eq_false_iff.mpr hc
    simp [hcf]

theorem FMulV3_core (f : Format) (hf : f.Valid) (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hno : FMulV3.specExp f a b rm ≤ 2 ^ f.eBits - 2) :
    FMulV3.finish f (FMulV3.specSign f a b)
      (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm =
    FMulV3.spec f a b rm := by
  let sign := FMulV3.specSign f a b
  let A := FMulV3.manActualOf f (f.expField a) (f.manField a)
  let B := FMulV3.manActualOf f (f.expField b) (f.manField b)
  let EA := FMulV3.expActualOf f (f.expField a) (f.manField a)
  let EB := FMulV3.expActualOf f (f.expField b) (f.manField b)
  let mul := FMulV3.mulOf f A B
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let expMul := FMulV3.expMulOf f EA EB
  let resMan3 := FMulV2.resManOf f mul
  let round3 := FMulV2.roundBitOf f mul
  let sticky3 := FMulV2.stickyBitOf f mul
  let expMulAdj := FMulV3.expMulAdjOf f carry expMul
  let M := FMulV3.specM f a b
  let Eexp := FMulV3.specE f a b
  let L := Nat.log2 M
  let u := L - f.mBits
  let Q := M / 2 ^ u
  let R := M % 2 ^ u
  let K := FMulV3.specK f a b
  have he2 : 2 ≤ f.eBits := hf.1
  have hm1 : 1 ≤ f.mBits := hf.2
  have hpowE := pow_eBits_eq_two_bias_add_two f hf
  have hpowE1 := pow_eBits_add_one_eq f hf
  -- normalized operands
  have hAnorm : A.toNat = FMulV3.normMan f (f.expField a) (f.manField a) :=
    FMulV3.manActualOf_toNat f hf (f.expField a) (f.manField a)
  have hBnorm : B.toNat = FMulV3.normMan f (f.expField b) (f.manField b) :=
    FMulV3.manActualOf_toNat f hf (f.expField b) (f.manField b)
  have hAb := FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)
  have hBb := FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)
  have hAlo : 2 ^ f.mBits ≤ A.toNat := by rw [hAnorm]; exact hAb.1
  have hAhi : A.toNat < 2 ^ (f.mBits + 1) := by rw [hAnorm]; exact hAb.2
  have hBlo : 2 ^ f.mBits ≤ B.toNat := by rw [hBnorm]; exact hBb.1
  have hBhi : B.toNat < 2 ^ (f.mBits + 1) := by rw [hBnorm]; exact hBb.2
  have hM_eq : M = A.toNat * B.toNat := by
    change FMulV3.specM f a b = A.toNat * B.toNat
    unfold FMulV3.specM
    rw [← hAnorm, ← hBnorm]
  have hMge : 2 ^ (2 * f.mBits) ≤ M := by
    rw [hM_eq]
    calc
      2 ^ (2 * f.mBits) = 2 ^ f.mBits * 2 ^ f.mBits := by
        rw [show 2 * f.mBits = f.mBits + f.mBits by omega, Nat.pow_add]
      _ ≤ A.toNat * B.toNat := Nat.mul_le_mul hAlo hBlo
  have hMlt : M < 2 ^ (2 * f.mBits + 2) := by
    rw [hM_eq]
    have hprod := Nat.mul_lt_mul'' hAhi hBhi
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) =
        2 ^ (2 * f.mBits + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    omega
  have hMne : M ≠ 0 := by
    have hpos : 0 < 2 ^ (2 * f.mBits) := Nat.two_pow_pos _
    omega
  have hLge : 2 * f.mBits ≤ L := by
    have h := (Nat.le_log2 hMne).mpr hMge
    simpa [L] using h
  have hLogM : 2 ^ L ≤ M ∧ M < 2 ^ (L + 1) :=
    (Nat.log2_eq_iff hMne).mp rfl
  have hQlo : 2 ^ f.mBits ≤ Q := by
    dsimp [Q]
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos u)]
    have hpow : 2 ^ f.mBits * 2 ^ u = 2 ^ L := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [u]
      omega
    rw [hpow]
    exact hLogM.1
  have hQhi : Q < 2 ^ (f.mBits + 1) := by
    dsimp [Q]
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ u * 2 ^ (f.mBits + 1) = 2 ^ (L + 1) := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [u]
      omega
    rw [hpow]
    exact hLogM.2
  have hRlt : R < 2 ^ u := Nat.mod_lt M (Nat.two_pow_pos u)
  have hLogSub : (L - 2 * f.mBits : Nat) = (if carry then 1 else 0) := by
    have hL' : L = 2 * f.mBits + (if carry then 1 else 0) := by
      dsimp [L]
      rw [hM_eq]
      exact FMulV3.mulOf_log2 f A B hAlo hAhi hBlo hBhi
    rw [hL']
    by_cases hc : carry = true <;> simp [hc]
  have hLogSubInt : ((L - 2 * f.mBits : Nat) : Int) =
      (if carry then (1 : Int) else 0) := by
    rw [hLogSub]
    by_cases hc : carry = true <;> simp [hc]
  have hLogSubInt' : (L : Int) - 2 * (f.mBits : Int) =
      (if carry then (1 : Int) else 0) := by
    have hcast : ((L - 2 * f.mBits : Nat) : Int) =
        (L : Int) - 2 * (f.mBits : Int) := by
      have hsub := Int.ofNat_sub (m := 2 * f.mBits) (n := L) hLge
      simpa [Int.natCast_mul] using hsub
    rw [← hcast]
    exact hLogSubInt
  have hu_eq : u = f.mBits + (if carry then 1 else 0) := by
    dsimp [u]
    omega
  have hu1 : 1 ≤ u := by
    rw [hu_eq]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  -- exponent arithmetic
  have hEA : EA.toInt = FMulV3.normExp f (f.expField a) (f.manField a) :=
    FMulV3.expActualOf_toInt f hf hmb a ha
  have hEB : EB.toInt = FMulV3.normExp f (f.expField b) (f.manField b) :=
    FMulV3.expActualOf_toInt f hf hmb b hb
  have hEAb := FMulV3.normExp_bounds f hf hmb a ha
  have hEBb := FMulV3.normExp_bounds f hf hmb b hb
  have hEmul_toInt : expMul.toInt = Eexp := by
    dsimp [expMul, Eexp, FMulV3.specE]
    rw [FMulV3.expMulOf_toInt f hf hmb EA EB
      (by rw [hEA]; exact hEAb.1)
      (by rw [hEA]; exact hEAb.2)
      (by rw [hEB]; exact hEBb.1)
      (by rw [hEB]; exact hEBb.2), hEA, hEB]
  have hElow : 2 * (f.eMin - (f.mBits : Int)) ≤ Eexp := by
    dsimp [Eexp, FMulV3.specE]
    omega
  have hEhi : Eexp ≤ 2 * (f.bias : Int) := by
    dsimp [Eexp, FMulV3.specE]
    omega
  have hAdj : expMulAdj.toInt =
      expMul.toInt + (if carry then (1 : Int) else 0) :=
    FMulV3.expMulAdjOf_toInt f hf hmb carry expMul
      (by rw [hEmul_toInt]; exact hElow)
      (by rw [hEmul_toInt]; exact hEhi)
  have hK : expMulAdj.toInt = K := by
    change expMulAdj.toInt = Eexp + ((L : Int) - 2 * (f.mBits : Int))
    rw [hAdj, hEmul_toInt, hLogSubInt']
  have hKlow : 2 * (f.eMin - (f.mBits : Int)) ≤ K := by
    rw [← hK, hAdj, hEmul_toInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  -- step-3 significand and round bits
  have hres3 : resMan3.toNat = Q - 2 ^ f.mBits := by
    have h := FMulV3.resMan3_toNat f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [resMan3, Q, u, L] using h
  have hround3 : round3 =
      decide (2 ^ (u - 1) ≤ R) := by
    have h := FMulV3.roundBit3_eq f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [round3, R, u, L] using h
  have hsticky3 : sticky3 =
      decide (R % 2 ^ (u - 1) ≠ 0) := by
    have h := FMulV3.stickyBit3_eq f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [sticky3, R, u, L] using h
  have hlsb3 : resMan3.getLsbD 0 = decide (Q % 2 = 1) := by
    have h := FMulV3.resMan3_lsb_eq f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [resMan3, Q, u, L] using h
  have hsubBool : FMulV3.outputSubnormalOf f expMulAdj =
      decide (K < f.eMin) := by
    unfold FMulV3.outputSubnormalOf
    rw [hK]
  by_cases hnormal : f.eMin ≤ K
  · -- ------------------------------------------------------------------
    -- Normal result path
    -- ------------------------------------------------------------------
    have hnormal' : f.eMin ≤ FMulV3.specK f a b := hnormal
    have hKnot : ¬ K < f.eMin := by omega
    have hsubfalse : FMulV3.outputSubnormalOf f expMulAdj = false := by
      rw [hsubBool]
      simp [hKnot]
    have hspecS : FMulV3.specS f a b = u := by
      unfold FMulV3.specS
      simp only [hnormal', ite_true]
      rfl
    have hspecQ : FMulV3.specQ f a b = Q := by
      unfold FMulV3.specQ
      rw [hspecS]
    have hspecR : FMulV3.specR f a b = R := by
      unfold FMulV3.specR
      rw [hspecS]
    let incBool := FAddV2.roundingLogic rm sign round3 sticky3
      (resMan3.getLsbD 0)
    let after := FMulV2.mantAfterPlus f resMan3 incBool
    let carryAfter := after.getLsbD f.mBits
    let q' := Q + FAddV3.roundIncrement rm sign Q R u
    have hincBool : incBool =
        FAddV3.roundIncrementBool rm sign Q R u := by
      dsimp [incBool]
      rw [hround3, hsticky3, hlsb3]
      exact FAddV2.roundingLogic_grs_signed rm sign Q R u hu1 hRlt
    have hincNat : (if incBool then 1 else 0) =
        FAddV3.roundIncrement rm sign Q R u := by
      unfold FAddV3.roundIncrement
      rw [hincBool]
    have hspecQAfter : FMulV3.specQAfter f a b rm = q' := by
      unfold FMulV3.specQAfter
      rw [hspecQ, hspecR, hspecS]
    have hQ'lo : 2 ^ f.mBits ≤ q' := by
      have hinc := FMulV2.roundIncrement_le_one rm sign Q R u
      dsimp [q']; omega
    have hQ'le : q' ≤ 2 ^ (f.mBits + 1) := by
      have hinc := FMulV2.roundIncrement_le_one rm sign Q R u
      dsimp [q']; omega
    have hafter : after.toNat = q' - 2 ^ f.mBits := by
      have hm := mantAfterPlus_toNat f resMan3 incBool
      dsimp [after]
      rw [hm, hincNat, hres3]
      dsimp [q']
      omega
    have hcarryAfter : carryAfter = decide (q' = 2 ^ (f.mBits + 1)) := by
      have hafterlt : after.toNat < 2 ^ (f.mBits + 1) := by
        rw [hafter]
        omega
      have hbit := getLsbD_eq_true_iff_two_pow_le after f.mBits hafterlt
      have hiff : carryAfter = true ↔ q' = 2 ^ (f.mBits + 1) := by
        dsimp [carryAfter]
        rw [hbit, hafter]
        constructor
        · intro hle
          omega
        · intro heq
          rw [heq]
          have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
            rw [Nat.pow_succ, Nat.mul_comm]
          omega
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact hiff
    have hspecMant : FMulV3.specMant f a b rm =
        if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits := by
      unfold FMulV3.specMant
      simp only [hnormal', ite_true]
      rw [hspecQAfter]
    let resManFinal :=
      if carryAfter then BitVec.ofNat f.mBits 0
      else after.extractLsb' 0 f.mBits
    have hmanFinal : resManFinal =
        BitVec.ofNat f.mBits (FMulV3.specMant f a b rm) := by
      apply BitVec.eq_of_toNat_eq
      rw [hspecMant]
      have hmlt : (if q' = 2 ^ (f.mBits + 1) then 0
          else q' - 2 ^ f.mBits) < 2 ^ f.mBits := by
        by_cases hq : q' = 2 ^ (f.mBits + 1)
        · simp [hq, Nat.two_pow_pos]
        · simp only [hq, ite_false]
          omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt]
      dsimp [resManFinal]
      by_cases hq : q' = 2 ^ (f.mBits + 1)
      · have hct : carryAfter = true := by
          rw [hcarryAfter]; simp [hq]
        rw [hct]
        simp [hq]
      · have hcf : carryAfter = false := by
          rw [hcarryAfter]; simp [hq]
        rw [hcf]
        simp only [Bool.false_eq_true, ite_false]
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
        have hlen : after.toNat < 2 ^ f.mBits := by
          rw [hafter]
          omega
        rw [Nat.mod_eq_of_lt hlen, hafter]
        simp [hq]
    -- exponent
    let expShift := FMulV3.expAfterShiftOf f false expMulAdj
    let expCarry := FMulV3.expAfterCarryOf f expShift carryAfter
    let resExp := expCarry + BitVec.ofNat (f.eBits + 1) f.bias
    let KcInt : Int := if carryAfter then (1 : Int) else 0
    let J : Int := K + (f.bias : Int) + KcInt
    have hspecK_eq : FMulV3.specK f a b = K := rfl
    have hcarryIntEq : (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0) =
        KcInt := by
      dsimp [KcInt]
      rw [hcarryAfter]
      by_cases hq : q' = 2 ^ (f.mBits + 1) <;> simp [hq]
    have hspecExpInt : FMulV3.specExpInt f a b rm = J := by
      unfold FMulV3.specExpInt
      simp only [hnormal', ite_true]
      rw [hspecQAfter, hspecK_eq, hcarryIntEq]
    have hJlo : 0 ≤ J := by
      dsimp [J, KcInt]
      rw [eMin_eq] at hnormal
      by_cases hc : carryAfter = true <;> simp [hc] <;> omega
    have hJleNat : J.toNat ≤ 2 ^ f.eBits - 2 := by
      have h := hno
      unfold FMulV3.specExp at h
      rw [hspecExpInt] at h
      exact h
    have hJhi : J ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
      have hcast : ((J.toNat : Nat) : Int) ≤
          ((2 ^ f.eBits - 2 : Nat) : Int) := by
        exact_mod_cast hJleNat
      have hJto : J.toNat = J := Int.toNat_of_nonneg hJlo
      simpa [hJto] using hcast
    have hpowMinus2 : ((2 ^ f.eBits - 2 : Nat) : Int) =
        2 * (f.bias : Int) := by
      have hge := pow_two_ge_two f.eBits he2
      have hsubI := Int.ofNat_sub (m := 2) (n := 2 ^ f.eBits)
        (by omega : 2 ≤ 2 ^ f.eBits)
      have hcast : ((2 ^ f.eBits : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by exact_mod_cast hpowE
      rw [hsubI, hcast]
      omega
    have hJhi2 : J ≤ 2 * (f.bias : Int) := by
      simpa [hpowMinus2] using hJhi
    have hKloI : 1 - (f.bias : Int) ≤ K := by
      rw [eMin_eq] at hnormal
      exact hnormal
    have hKhiI : K ≤ 2 * (f.bias : Int) := by
      dsimp [J, KcInt] at hJhi2 ⊢
      by_cases hc : carryAfter = true <;> simp [hc] at hJhi2 ⊢ <;> omega
    have hExpShiftInt : expShift.toInt = K := by
      dsimp [expShift]
      unfold FMulV3.expAfterShiftOf
      simp only [Bool.false_eq_true, ite_false]
      have hpowW : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        exact_mod_cast hpowE
      rw [← hK]
      apply toInt_setWidth_eq (x := expMulAdj)
        (by omega : 1 ≤ f.eBits + 1) (by omega)
      · rw [hpowW, hK]
        omega
      · rw [hpowW, hK]
        omega
    have hExpCarryInt : expCarry.toInt = J - (f.bias : Int) := by
      dsimp [expCarry, J]
      unfold FMulV3.expAfterCarryOf
      by_cases hc : carryAfter = true
      · simp only [hc, ite_true]
        have hpowW : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
            2 * (f.bias : Int) + 2 := by
          rw [show f.eBits + 1 - 1 = f.eBits by omega]
          exact_mod_cast hpowE
        have hOne : (BitVec.ofNat (f.eBits + 1) 1).toInt = (1 : Int) := by
          apply toInt_ofNat_small (by omega)
          have hpow : 1 < 2 ^ f.eBits := by
            have h1 : 2 ^ 1 ≤ 2 ^ f.eBits :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          exact hpow
        have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
            expShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt := by
          rw [hpowW, hExpShiftInt, hOne]
          omega
        have hhi : expShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt <
            ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
          rw [hpowW, hExpShiftInt, hOne]
          omega
        rw [toInt_add_of_range (by omega : 1 ≤ f.eBits + 1) _ _ hlo hhi,
          hExpShiftInt, hOne]
        dsimp [J, KcInt]
        simp [hc]
        omega
      · have hcf : carryAfter = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ite_false]
        rw [hExpShiftInt]
        dsimp [J, KcInt]
        simp [hcf]
    have hresExpInt : resExp.toInt = J := by
      have hpowW : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        exact_mod_cast hpowE
      have hBiasInt : (BitVec.ofNat (f.eBits + 1) f.bias).toInt =
          (f.bias : Int) := by
        apply toInt_ofNat_small (by omega)
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        unfold Format.bias
        have h := pow_two_eq_two_mul_pred f.eBits (by omega : 1 ≤ f.eBits)
        omega
      have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
          expCarry.toInt + (BitVec.ofNat (f.eBits + 1) f.bias).toInt := by
        rw [hpowW, hExpCarryInt, hBiasInt]
        dsimp [J]
        omega
      have hhi : expCarry.toInt + (BitVec.ofNat (f.eBits + 1) f.bias).toInt <
          ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
        rw [hpowW, hExpCarryInt, hBiasInt]
        dsimp [J]
        omega
      dsimp [resExp]
      rw [toInt_add_of_range (by omega : 1 ≤ f.eBits + 1) _ _ hlo hhi,
        hExpCarryInt, hBiasInt]
      dsimp [J]
      omega
    have hExpField :
        resExp.extractLsb' 0 f.eBits =
          BitVec.ofNat f.eBits (FMulV3.specExp f a b rm) := by
      unfold FMulV3.specExp
      rw [hspecExpInt]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
      have hJto : J.toNat = J := Int.toNat_of_nonneg hJlo
      have hresToNat : resExp.toNat = J.toNat := by
        rw [← hresExpInt]
        apply toNat_of_toInt_nonneg_lt resExp
        · rw [hresExpInt]; exact hJlo
        · rw [hresExpInt]
          have hle : ((2 ^ f.eBits - 2 : Nat) : Int) ≤
              ((2 ^ (f.eBits + 1) : Nat) : Int) := by
            exact_mod_cast Nat.le_trans (Nat.sub_le _ _)
              (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
          omega
      rw [hresToNat, Nat.shiftRight_zero]
    have hfinish : FMulV3.finish f sign
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm =
        f.pack (BitVec.ofBool sign)
          (resExp.extractLsb' 0 f.eBits) resManFinal := by
      unfold FMulV3.finish
      dsimp only
      have hsubfalse_raw := hsubfalse
      dsimp only [expMulAdj, expMul, carry, mul, A, B, EA, EB] at hsubfalse_raw
      simp only [hsubfalse_raw, Bool.false_eq_true, ite_false]
      rfl
    rw [hfinish, hExpField, hmanFinal]
    unfold FMulV3.spec
    rw [show sign = FMulV3.specSign f a b from rfl]
  · -- ------------------------------------------------------------------
    -- Subnormal / zero result path
    -- ------------------------------------------------------------------
    have hnotnormal' : ¬ f.eMin ≤ FMulV3.specK f a b := hnormal
    have hKlt : K < f.eMin := by omega
    have hsubtrue : FMulV3.outputSubnormalOf f expMulAdj = true := by
      rw [hsubBool]
      simp [hKlt]
    let dInt : Int := f.eMin - K
    let d : Nat := dInt.toNat
    have hdIntNonneg : 0 ≤ dInt := by dsimp [dInt]; omega
    have hdIntPos : 0 < dInt := by dsimp [dInt]; omega
    have hdPos : 1 ≤ d := by
      dsimp [d]
      have h : (dInt.toNat : Int) = dInt := Int.toNat_of_nonneg hdIntNonneg
      omega
    have hdIntEq : (d : Int) = dInt := by
      dsimp [d]
      exact Int.toNat_of_nonneg hdIntNonneg
    have hpowE1I : ((2 ^ (f.eBits + 1) : Nat) : Int) =
        4 * (f.bias : Int) + 4 := by exact_mod_cast hpowE1
    have hpowEI : ((2 ^ f.eBits : Nat) : Int) =
        2 * (f.bias : Int) + 2 := by exact_mod_cast hpowE
    have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
    have hKlow' : 2 * (1 - (f.bias : Int) - (f.mBits : Int)) ≤ K := by
      have h := hKlow
      rw [eMin_eq] at h
      exact h
    have hdIntLt : dInt < ((2 ^ (f.eBits + 1) : Nat) : Int) := by
      dsimp [dInt]
      rw [eMin_eq]
      calc
        1 - (f.bias : Int) - K < 4 * (f.bias : Int) + 4 := by omega
        _ = ((2 ^ (f.eBits + 1) : Nat) : Int) := hpowE1I.symm
    -- right shift amount
    have hOfIntEMin2 :
        (BitVec.ofInt (f.eBits + 2) f.eMin).toInt = f.eMin := by
      have hw : 1 ≤ f.eBits + 2 := by omega
      have hw_eq2 : f.eBits + 2 - 1 = f.eBits + 1 := by omega
      apply toInt_ofInt_of_range (w := f.eBits + 2) hw f.eMin
      · rw [hw_eq2, hpowE1I, eMin_eq]
        omega
      · rw [hw_eq2, hpowE1I, eMin_eq]
        omega
    have hRSInt : (FMulV3.rightShiftOf f expMulAdj).toInt = dInt := by
      have hw : 1 ≤ f.eBits + 2 := by omega
      have hw_eq2 : f.eBits + 2 - 1 = f.eBits + 1 := by omega
      have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
          (BitVec.ofInt (f.eBits + 2) f.eMin).toInt - expMulAdj.toInt := by
        rw [hOfIntEMin2, hK, hw_eq2, hpowE1I]
        rw [eMin_eq]
        omega
      have hhi : (BitVec.ofInt (f.eBits + 2) f.eMin).toInt
            - expMulAdj.toInt < ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
        rw [hOfIntEMin2, hK, hw_eq2, hpowE1I]
        rw [eMin_eq]
        omega
      unfold FMulV3.rightShiftOf
      rw [toInt_sub_of_range hw _ _ hlo hhi, hOfIntEMin2, hK]
    have hRStoNat : (FMulV3.rightShiftOf f expMulAdj).toNat = d := by
      have h0 : 0 ≤ (FMulV3.rightShiftOf f expMulAdj).toInt := by
        rw [hRSInt]
        exact hdIntNonneg
      have hlt : (FMulV3.rightShiftOf f expMulAdj).toInt <
          ((2 ^ (f.eBits + 2) : Nat) : Int) := by
        rw [hRSInt]
        have hle : ((2 ^ (f.eBits + 1) : Nat) : Int) ≤
            ((2 ^ (f.eBits + 2) : Nat) : Int) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        omega
      have h := toNat_of_toInt_nonneg_lt
        (FMulV3.rightShiftOf f expMulAdj) h0 hlt
      rw [hRSInt] at h
      exact h
    -- result rounding position S = u + d
    let S := u + d
    have hSspec : FMulV3.specS f a b = S := by
      unfold FMulV3.specS
      simp only [hnotnormal', ite_false]
      have huI : (u : Int) = (L : Int) - (f.mBits : Int) := by
        dsimp [u]
        exact Int.ofNat_sub (by omega : f.mBits ≤ L)
      have hKdefK : K = Eexp + ((L : Int) - 2 * (f.mBits : Int)) := rfl
      have hSint : (f.mBits : Int) + f.eMin - Eexp =
          ((u + d : Nat) : Int) := by
        rw [Int.natCast_add, huI]
        have hdI := hdIntEq
        dsimp [dInt] at hdI
        rw [hdI, hKdefK]
        omega
      change ((f.mBits : Int) + f.eMin - Eexp).toNat = u + d
      rw [hSint]
      exact Int.toNat_natCast (u + d)
    -- subnormal mantissa after the right shift
    have hW : (FMulV3.manWithLeadingOneOf f resMan3).toNat = Q := by
      unfold FMulV3.manWithLeadingOneOf
      let x := BitVec.zeroExtend (f.mBits + 1) resMan3
      let y := BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)
      have hx : x.toNat = resMan3.toNat := by
        dsimp [x]
        apply zeroExtend_toNat_eq
        omega
      have hy : y.toNat = 2 ^ f.mBits := by
        dsimp [y]
        rw [BitVec.toNat_ofNat]
        apply Nat.mod_eq_of_lt
        rw [Nat.pow_succ]
        have hp := Nat.two_pow_pos f.mBits
        omega
      have hsumlt : x.toNat + y.toNat < 2 ^ (f.mBits + 1) := by
        rw [hx, hy, hres3]
        omega
      change (x + y).toNat = Q
      rw [BitVec.toNat_add_of_lt hsumlt, hx, hy, hres3]
      omega
    have hdivLt : Q / 2 ^ d < 2 ^ f.mBits := by
      apply Nat.div_lt_of_lt_mul
      have hd1 : 1 ≤ d := hdPos
      calc
        Q < 2 ^ (f.mBits + 1) := hQhi
        _ ≤ 2 ^ (f.mBits + d) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        _ = 2 ^ d * 2 ^ f.mBits := by
          rw [show f.mBits + d = d + f.mBits by omega, Nat.pow_add]
    let resMan4 := FMulV3.resManAfterShiftOf f expMulAdj resMan3
    have hresMan4 : resMan4.toNat = Q / 2 ^ d := by
      dsimp [resMan4]
      unfold FMulV3.resManAfterShiftOf
      rw [BitVec.toNat_setWidth, toNat_shiftRight_bv, hW, hRStoNat]
      apply Nat.mod_eq_of_lt
      exact hdivLt
    have hresMan4_spec : resMan4.toNat = M / 2 ^ (u + d) := by
      rw [hresMan4]
      dsimp [Q]
      rw [Nat.div_div_eq_div_mul, Nat.pow_add]
    have hspecQ : FMulV3.specQ f a b = resMan4.toNat := by
      unfold FMulV3.specQ
      rw [hSspec, hresMan4_spec]
    have hspecR : FMulV3.specR f a b = M % 2 ^ (u + d) := by
      unfold FMulV3.specR
      rw [hSspec]
    -- shifted round and sticky bits
    let round4 := FMulV3.roundBitAfterShiftOf f expMulAdj resMan3
    have hround4 : round4 =
        decide (2 ^ (S - 1) ≤ M % 2 ^ S) := by
      have hS_eq : S = u + d := rfl
      rw [hS_eq]
      dsimp [round4]
      unfold FMulV3.roundBitAfterShiftOf
      rw [hRStoNat]
      have hdec : decide (2 ^ (u + d - 1) ≤ M % 2 ^ (u + d)) =
          decide (2 ^ (d - 1) ≤ M / 2 ^ u % 2 ^ d) :=
        decide_eq_decide.mpr (mod_pow_half_le_iff M u d (by omega : 1 ≤ d))
      rw [hdec]
      have hdne : d ≠ 0 := by omega
      change (if d = 0 then false
          else if d ≤ f.mBits + 1 then
            (FMulV3.manWithLeadingOneOf f resMan3).getLsbD (d - 1)
          else false) =
        decide (2 ^ (d - 1) ≤ M / 2 ^ u % 2 ^ d)
      by_cases hdle : d ≤ f.mBits + 1
      · simp only [hdne, if_false, hdle, ite_true]
        rw [getLsbD_eq_decide_mod, hW]
        have hpowd : (d - 1) + 1 = d := by omega
        rw [hpowd]
      · have hdgt : f.mBits + 1 < d := Nat.lt_of_not_le hdle
        simp only [hdne, if_false, hdle, ite_false]
        have hnot : ¬ 2 ^ (d - 1) ≤ M / 2 ^ u % 2 ^ d := by
          intro hle
          have hmodle : M / 2 ^ u % 2 ^ d ≤ M / 2 ^ u := Nat.mod_le _ _
          have hpowle : 2 ^ (f.mBits + 1) ≤ 2 ^ (d - 1) :=
            Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
          have hQhi' : M / 2 ^ u < 2 ^ (f.mBits + 1) := hQhi
          omega
        simp [hnot]
    let sticky4 := FMulV3.stickyBitAfterShiftOf f round3 sticky3 expMulAdj resMan3
    have hOld : (sticky3 || round3) = decide (R ≠ 0) := by
      rw [hsticky3, hround3, Bool.or_comm]
      exact round_or_sticky_eq R u hu1
    have hShiftCond :
        decide ((FMulV3.manWithLeadingOneOf f resMan3).toNat
            % 2 ^ Nat.min (f.mBits + 1) (d - 1) ≠ 0) =
          decide (Q % 2 ^ (d - 1) ≠ 0) := by
      rw [hW]
      apply decide_eq_decide.mpr
      by_cases hle : f.mBits + 1 ≤ d - 1
      · have hmin : Nat.min (f.mBits + 1) (d - 1) = f.mBits + 1 :=
          Nat.min_eq_left hle
        have hQlt2 : Q < 2 ^ (d - 1) := by
          calc
            Q < 2 ^ (f.mBits + 1) := hQhi
            _ ≤ 2 ^ (d - 1) :=
              Nat.pow_le_pow_right (by omega : 0 < 2) hle
        have hmod1 : Q % 2 ^ Nat.min (f.mBits + 1) (d - 1) = Q := by
          rw [hmin]
          exact Nat.mod_eq_of_lt hQhi
        have hmod2 : Q % 2 ^ (d - 1) = Q := Nat.mod_eq_of_lt hQlt2
        rw [hmod1, hmod2]
      · have hlt : d - 1 < f.mBits + 1 := by omega
        have hmin : Nat.min (f.mBits + 1) (d - 1) = d - 1 :=
          Nat.min_eq_right (Nat.le_of_lt hlt)
        rw [hmin]
    have hsticky4 : sticky4 =
        decide (M % 2 ^ S % 2 ^ (S - 1) ≠ 0) := by
      have hS_eq : S = u + d := rfl
      rw [hS_eq]
      dsimp [sticky4]
      unfold FMulV3.stickyBitAfterShiftOf
      dsimp only
      rw [hRStoNat]
      rw [hShiftCond, hOld]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      simpa [R, Q] using
        (mod_pow_sticky_iff M u d (by omega : 1 ≤ d)).symm
    -- rounding increment
    let incBool := FAddV2.roundingLogic rm sign round4 sticky4
      (resMan4.getLsbD 0)
    let q := resMan4.toNat
    let r := M % 2 ^ S
    let q' := q + FAddV3.roundIncrement rm sign q r S
    have hq_eq : q = M / 2 ^ S := hresMan4_spec
    have hr_eq : r = M % 2 ^ S := rfl
    have hlsb4 : resMan4.getLsbD 0 = decide (q % 2 = 1) := by
      rw [getLsbD_eq_decide_mod]
      dsimp [q]
      change decide (1 ≤ resMan4.toNat % 2) = decide (resMan4.toNat % 2 = 1)
      have hlt : resMan4.toNat % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases h : resMan4.toNat % 2 = 1
      · simp [h]
      · have h0 : resMan4.toNat % 2 = 0 := by omega
        simp [h, h0]
    have hSpos : 1 ≤ S := by dsimp [S]; omega
    have hRltS : r < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
    have hincBool : incBool =
        FAddV3.roundIncrementBool rm sign q r S := by
      dsimp [incBool]
      rw [hround4, hsticky4, hlsb4]
      exact FAddV2.roundingLogic_grs_signed rm sign q r S hSpos hRltS
    have hincNat : (if incBool then 1 else 0) =
        FAddV3.roundIncrement rm sign q r S := by
      unfold FAddV3.roundIncrement
      rw [hincBool]
    have hspecQAfter : FMulV3.specQAfter f a b rm = q' := by
      unfold FMulV3.specQAfter
      rw [hspecQ, hspecR, hSspec]
    let after := FMulV2.mantAfterPlus f resMan4 incBool
    let carryAfter := after.getLsbD f.mBits
    have hafter : after.toNat = q' := by
      have hm := mantAfterPlus_toNat f resMan4 incBool
      dsimp [after, q', q]
      rw [hm, hincNat]
    have hqLt : q < 2 ^ f.mBits := by
      dsimp [q]
      exact resMan4.isLt
    have hincLe : FAddV3.roundIncrement rm sign q r S ≤ 1 :=
      FMulV2.roundIncrement_le_one rm sign q r S
    have hq'le : q' ≤ 2 ^ f.mBits := by dsimp [q']; omega
    have hcarryAfter : carryAfter = decide (q' = 2 ^ f.mBits) := by
      have hafterlt : after.toNat < 2 ^ (f.mBits + 1) := by
        rw [hafter]
        have hp : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hbit := getLsbD_eq_true_iff_two_pow_le after f.mBits hafterlt
      have hiff : carryAfter = true ↔ q' = 2 ^ f.mBits := by
        dsimp [carryAfter]
        rw [hbit, hafter]
        constructor
        · intro hle
          omega
        · intro heq
          omega
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact hiff
    have hspecMant : FMulV3.specMant f a b rm =
        if q' = 2 ^ f.mBits then 0 else q' := by
      unfold FMulV3.specMant
      simp only [hnotnormal', ite_false]
      rw [hspecQAfter]
    let resManFinal :=
      if carryAfter then BitVec.ofNat f.mBits 0
      else after.extractLsb' 0 f.mBits
    have hmanFinal : resManFinal =
        BitVec.ofNat f.mBits (FMulV3.specMant f a b rm) := by
      apply BitVec.eq_of_toNat_eq
      rw [hspecMant]
      have hmlt : (if q' = 2 ^ f.mBits then 0 else q') < 2 ^ f.mBits := by
        by_cases hq : q' = 2 ^ f.mBits
        · simp [hq, Nat.two_pow_pos]
        · simp only [hq, ite_false]
          omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt]
      dsimp [resManFinal]
      by_cases hq : q' = 2 ^ f.mBits
      · have hct : carryAfter = true := by
          rw [hcarryAfter]; simp [hq]
        rw [hct]
        simp [hq]
      · have hcf : carryAfter = false := by
          rw [hcarryAfter]; simp [hq]
        rw [hcf]
        simp only [Bool.false_eq_true, ite_false]
        rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
        have hlen : after.toNat < 2 ^ f.mBits := by
          rw [hafter]; omega
        rw [Nat.mod_eq_of_lt hlen, hafter]
        simp [hq]
    -- exponent
    let expShift := FMulV3.expAfterShiftOf f true expMulAdj
    let expCarry := FMulV3.expAfterCarryOf f expShift carryAfter
    let resExp := expCarry + BitVec.ofNat (f.eBits + 1) f.bias
    let J : Int := if q' = 2 ^ f.mBits then (1 : Int) else 0
    have hcarryIntEq : (if carryAfter then (1 : Int) else 0) = J := by
      dsimp [J]
      rw [hcarryAfter]
      by_cases hq : q' = 2 ^ f.mBits <;> simp [hq]
    have hspecExpInt : FMulV3.specExpInt f a b rm = J := by
      unfold FMulV3.specExpInt
      simp only [hnotnormal', ite_false]
      rw [hspecQAfter]
    have hExpShiftInt : expShift.toInt = -(f.bias : Int) := by
      dsimp [expShift]
      change (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt =
        -(f.bias : Int)
      have hw : 1 ≤ f.eBits + 1 := by omega
      have hw_eq : f.eBits + 1 - 1 = f.eBits := by omega
      apply toInt_ofInt_of_range (w := f.eBits + 1) hw _ _ _
      · rw [hw_eq, hpowEI]
        omega
      · rw [hw_eq, hpowEI]
        omega
    have hExpCarryInt : expCarry.toInt = J - (f.bias : Int) := by
      dsimp [expCarry]
      unfold FMulV3.expAfterCarryOf
      have hpowW : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        exact hpowEI
      by_cases hc : carryAfter = true
      · simp only [hc, ite_true]
        have hOne : (BitVec.ofNat (f.eBits + 1) 1).toInt = (1 : Int) := by
          apply toInt_ofNat_small (by omega)
          have hpow : 1 < 2 ^ f.eBits := by
            have h1 : 2 ^ 1 ≤ 2 ^ f.eBits :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          exact hpow
        have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
            expShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt := by
          rw [hpowW, hExpShiftInt, hOne]
          omega
        have hhi : expShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt <
            ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
          rw [hpowW, hExpShiftInt, hOne]
          omega
        rw [toInt_add_of_range (by omega : 1 ≤ f.eBits + 1) _ _ hlo hhi,
          hExpShiftInt, hOne]
        have hJ1 : J = 1 := by
          rw [← hcarryIntEq]
          simp [hc]
        rw [hJ1]
        omega
      · have hcf : carryAfter = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ite_false]
        rw [hExpShiftInt]
        have hJ0 : J = 0 := by
          rw [← hcarryIntEq]
          simp [hcf]
        rw [hJ0]
        omega
    have hresExpInt : resExp.toInt = J := by
      have hpowW : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        exact hpowEI
      have hBiasInt : (BitVec.ofNat (f.eBits + 1) f.bias).toInt =
          (f.bias : Int) := by
        apply toInt_ofNat_small (by omega)
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        unfold Format.bias
        have h := pow_two_eq_two_mul_pred f.eBits (by omega : 1 ≤ f.eBits)
        omega
      have hJ0 : 0 ≤ J := by dsimp [J]; split <;> omega
      have hJ1 : J ≤ 1 := by dsimp [J]; split <;> omega
      have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
          expCarry.toInt + (BitVec.ofNat (f.eBits + 1) f.bias).toInt := by
        rw [hpowW, hExpCarryInt, hBiasInt]
        omega
      have hhi : expCarry.toInt + (BitVec.ofNat (f.eBits + 1) f.bias).toInt <
          ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
        rw [hpowW, hExpCarryInt, hBiasInt]
        omega
      dsimp [resExp]
      rw [toInt_add_of_range (by omega : 1 ≤ f.eBits + 1) _ _ hlo hhi,
        hExpCarryInt, hBiasInt]
      omega
    have hExpField :
        resExp.extractLsb' 0 f.eBits =
          BitVec.ofNat f.eBits (FMulV3.specExp f a b rm) := by
      unfold FMulV3.specExp
      rw [hspecExpInt]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
      have hJ0 : 0 ≤ J := by dsimp [J]; split <;> omega
      have hJ1 : J ≤ 1 := by dsimp [J]; split <;> omega
      have hresToNat : resExp.toNat = J.toNat := by
        rw [← hresExpInt]
        apply toNat_of_toInt_nonneg_lt resExp
        · rw [hresExpInt]; exact hJ0
        · rw [hresExpInt]
          have hpow : ((1 : Nat) : Int) < ((2 ^ (f.eBits + 1) : Nat) : Int) := by
            have h1 : (2 : Nat) ≤ 2 ^ (f.eBits + 1) :=
              pow_two_ge_two (f.eBits + 1) (by omega)
            omega
          omega
      rw [hresToNat, Nat.shiftRight_zero]
    have hfinish : FMulV3.finish f sign
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm =
        f.pack (BitVec.ofBool sign)
          (resExp.extractLsb' 0 f.eBits) resManFinal := by
      have hsubtrue_raw := hsubtrue
      dsimp only [expMulAdj, expMul, carry, mul, A, B, EA, EB] at hsubtrue_raw
      unfold FMulV3.finish
      dsimp only
      simp only [hsubtrue_raw, ite_true]
      rfl
    rw [hfinish, hExpField, hmanFinal]
    unfold FMulV3.spec
    rw [show sign = FMulV3.specSign f a b from rfl]

theorem FMulV3_correct : FMulV3_correct_statement := by
  unfold FMulV3_correct_statement
  intro f hf hmb a b rm tm ha hb hno
  have hcore := FMulV3_core f hf hmb a b rm ha hb hno
  have hmodel : FMulV3 f a b rm tm =
      (FMulV3.finish f (FMulV3.specSign f a b)
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm,
        Flags.zero) := by
    simp [FMulV3, FMulV3.specSign]
  rw [hmodel, hcore]

end Fpu
