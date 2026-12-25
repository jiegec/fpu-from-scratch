import Fpu.FMul.Impl.FMulV5
import Fpu.FMul.Spec.FMulV5Spec
import Fpu.FMul.Proof.FMulV4Proof
import Fpu.FMul.Proof.FMulV3Proof
import Lean.Elab.Tactic.Omega

/-!
FMulV5 keeps the FMulV4 result path and adds IEEE-754 exception flags.  The
proof verifies the rounding, tininess, overflow, and flag logic against the
V5 specification and concludes correctness.
-/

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

theorem FMulV5.step3_facts (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV5.step3ResManOf f a b).toNat =
        FMulV5.specNormalQ f a b - 2 ^ f.mBits ∧
    FMulV5.step3RoundBitOf f a b =
        decide (2 ^ (Nat.log2 (FMulV3.specM f a b) - f.mBits - 1) ≤
          FMulV5.specNormalR f a b) ∧
    FMulV5.step3StickyBitOf f a b =
        decide (FMulV5.specNormalR f a b %
            2 ^ (Nat.log2 (FMulV3.specM f a b) - f.mBits - 1) ≠ 0) ∧
    (FMulV5.step3ExpMulAdjOf f a b).toInt = FMulV3.specK f a b ∧
    (FMulV5.step3ResManOf f a b).getLsbD 0 =
        decide (FMulV5.specNormalQ f a b % 2 = 1) ∧
    1 ≤ Nat.log2 (FMulV3.specM f a b) - f.mBits ∧
    2 ^ f.mBits ≤ FMulV5.specNormalQ f a b ∧
      FMulV5.specNormalQ f a b < 2 ^ (f.mBits + 1) ∧
    2 * (f.eMin - (f.mBits : Int)) ≤ FMulV3.specK f a b ∧
    FMulV3.specK f a b ≤ 2 * (f.bias : Int) + 1 := by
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
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowE1 := pow_eBits_add_one_eq_local f hf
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
  have hQdef : Q = FMulV5.specNormalQ f a b := rfl
  have hRdef : R = FMulV5.specNormalR f a b := rfl
  have hman : (FMulV5.step3ResManOf f a b).toNat =
      FMulV5.specNormalQ f a b - 2 ^ f.mBits := by
    dsimp [FMulV5.step3ResManOf]
    change resMan3.toNat = FMulV5.specNormalQ f a b - 2 ^ f.mBits
    rw [hres3, hQdef]
  have hround : FMulV5.step3RoundBitOf f a b =
      decide (2 ^ (Nat.log2 (FMulV3.specM f a b) - f.mBits - 1) ≤
        FMulV5.specNormalR f a b) := by
    dsimp [FMulV5.step3RoundBitOf]
    change round3 = decide (2 ^ (Nat.log2 (FMulV3.specM f a b) - f.mBits - 1) ≤
        FMulV5.specNormalR f a b)
    rw [hround3, hRdef]
  have hsticky : FMulV5.step3StickyBitOf f a b =
      decide (FMulV5.specNormalR f a b %
          2 ^ (Nat.log2 (FMulV3.specM f a b) - f.mBits - 1) ≠ 0) := by
    dsimp [FMulV5.step3StickyBitOf]
    change sticky3 = decide (FMulV5.specNormalR f a b %
        2 ^ (Nat.log2 (FMulV3.specM f a b) - f.mBits - 1) ≠ 0)
    rw [hsticky3, hRdef]
  have hKstep : (FMulV5.step3ExpMulAdjOf f a b).toInt =
      FMulV3.specK f a b := by
    dsimp [FMulV5.step3ExpMulAdjOf]
    change expMulAdj.toInt = FMulV3.specK f a b
    rw [hK]
  have hmanEq : FMulV5.step3ResManOf f a b = resMan3 := by
    apply BitVec.eq_of_toNat_eq
    rw [hman, hres3, hQdef]
  have hlsb : (FMulV5.step3ResManOf f a b).getLsbD 0 =
      decide (FMulV5.specNormalQ f a b % 2 = 1) := by
    rw [hmanEq, hlsb3, hQdef]
  have hu1' : 1 ≤ Nat.log2 (FMulV3.specM f a b) - f.mBits := hu1
  have hQlo' : 2 ^ f.mBits ≤ FMulV5.specNormalQ f a b := by
    simpa [hQdef] using hQlo
  have hQhi' : FMulV5.specNormalQ f a b < 2 ^ (f.mBits + 1) := by
    simpa [hQdef] using hQhi
  have hKlow' : 2 * (f.eMin - (f.mBits : Int)) ≤ FMulV3.specK f a b :=
    hKlow
  have hKhi' : FMulV3.specK f a b ≤ 2 * (f.bias : Int) + 1 := by
    rw [show FMulV3.specK f a b = K from rfl, ← hK, hAdj, hEmul_toInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  exact ⟨hman, hround, hsticky, hKstep, hlsb, hu1', hQlo', hQhi',
    hKlow', hKhi'⟩

theorem FMulV5.overflowOf_eq (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FMulV5.overflowOf f a b rm =
      decide (((2 ^ f.eBits - 2 : Nat) : Int) <
        FMulV3.specExpInt f a b rm) := by
  unfold FMulV5.overflowOf
  apply decide_eq_decide.mpr
  have hpm := pow_eBits_minus_two_eq_local f hf
  have heMax : f.eMax = (f.bias : Int) := rfl
  by_cases hnormal : f.eMin ≤ FMulV3.specK f a b
  · have hrel := FMulV4.expAfterPlus_toInt_normal f hf hmb a b rm ha hb
      hnormal
    constructor
    · intro h
      rw [hrel, heMax] at h
      rw [hpm]
      omega
    · intro h
      rw [hrel, heMax]
      rw [hpm] at h
      omega
  · have hsub : FMulV3.specK f a b < f.eMin := by omega
    have hbound := FMulV4.expAfterPlus_toInt_subnormal f hf hmb a b rm ha hb
      hsub
    have hExpNonneg : 0 ≤ FMulV3.specExpInt f a b rm := by
      unfold FMulV3.specExpInt
      rw [ite_eq_right hnormal]
      split <;> omega
    have hExpLe1 : FMulV3.specExpInt f a b rm ≤ 1 := by
      unfold FMulV3.specExpInt
      rw [ite_eq_right hnormal]
      split <;> omega
    have hmaxgeNat : 1 ≤ 2 ^ f.eBits - 2 := by
      have h2 := pow_two_ge_two f.eBits hf.1
      omega
    have hmaxgeI : (1 : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
      exact_mod_cast hmaxgeNat
    have hovspecFalse : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) <
        FMulV3.specExpInt f a b rm := by
      omega
    have hbiasNat : 1 ≤ f.bias := by
      have hm1 := hf.2
      omega
    have hbiasI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hbiasNat
    have hovFalse : ¬ f.eMax <
        (FMulV4.finiteOf f (FMulV3.specSign f a b)
          (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt := by
      rw [heMax]
      omega
    constructor
    · intro h
      exact (hovFalse h).elim
    · intro h
      exact (hovspecFalse h).elim

theorem FMulV5.tinyAfterRound_eq_spec (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FMulV5.tinyAfterRoundOf f a b rm =
      FMulV5.specTinyAfterRound f a b rm := by
  have hfact := FMulV5.step3_facts f hf hmb a b ha hb
  rcases hfact with ⟨hman, hround, hsticky, hKstep, hlsb, hu1, hQlo,
    hQhi, hKlow, hKhi⟩
  let Q := FMulV5.specNormalQ f a b
  let R := FMulV5.specNormalR f a b
  let u := Nat.log2 (FMulV3.specM f a b) - f.mBits
  have hRdef : R = FMulV3.specM f a b % 2 ^ u := rfl
  have hRlt : R < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos u)
  have hincBool :
      FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          (FMulV5.step3RoundBitOf f a b) (FMulV5.step3StickyBitOf f a b)
          ((FMulV5.step3ResManOf f a b).getLsbD 0) =
        FAddV3.roundIncrementBool rm (FMulV3.specSign f a b) Q R u := by
    rw [hround, hsticky, hlsb]
    exact FAddV2.roundingLogic_grs_signed rm (FMulV3.specSign f a b) Q R u
      hu1 hRlt
  have hspecIncDef :
      FMulV5.specNormalIncrement f a b rm =
        if (FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          (FMulV5.step3RoundBitOf f a b) (FMulV5.step3StickyBitOf f a b)
          ((FMulV5.step3ResManOf f a b).getLsbD 0)) then 1 else 0 := by
    unfold FMulV5.specNormalIncrement FAddV3.roundIncrement
    rw [hincBool]
  have hinv :
      (! FAddV2.roundingLogic rm (FMulV3.specSign f a b)
          (FMulV5.step3RoundBitOf f a b) (FMulV5.step3StickyBitOf f a b)
          ((FMulV5.step3ResManOf f a b).getLsbD 0)) =
        decide (FMulV5.specNormalIncrement f a b rm = 0) := by
    rw [hspecIncDef]
    cases (FAddV2.roundingLogic rm (FMulV3.specSign f a b)
      (FMulV5.step3RoundBitOf f a b) (FMulV5.step3StickyBitOf f a b)
      ((FMulV5.step3ResManOf f a b).getLsbD 0)) <;> simp
  have hQiff :
      ((FMulV5.step3ResManOf f a b).toNat = 2 ^ f.mBits - 1) ↔
        (FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1) := by
    constructor
    · intro h
      have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · intro h
      omega
  unfold FMulV5.tinyAfterRoundOf FMulV5.specTinyAfterRound
  dsimp only
  rw [hKstep]
  by_cases hlt : decide (FMulV3.specK f a b < f.eMin - 1) = true
  · simp [hlt]
  · have hltf : decide (FMulV3.specK f a b < f.eMin - 1) = false :=
      Bool.eq_false_iff.mpr hlt
    by_cases hgt : decide (f.eMin - 1 < FMulV3.specK f a b) = true
    · simp [hltf, hgt]
    · have hgtf : decide (f.eMin - 1 < FMulV3.specK f a b) = false :=
        Bool.eq_false_iff.mpr hgt
      simp only [hltf, hgtf, Bool.false_eq_true, ite_false]
      by_cases hq : FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1
      · have hqHw : (FMulV5.step3ResManOf f a b).toNat = 2 ^ f.mBits - 1 :=
          hQiff.mpr hq
        simp only [hqHw, hq, ite_true]
        exact hinv
      · have hqHw : ¬((FMulV5.step3ResManOf f a b).toNat = 2 ^ f.mBits - 1) :=
          fun h => hq (hQiff.mp h)
        simp only [hqHw, hq, ite_false]

theorem FMulV5.discard_iff (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FMulV5.roundBitAfterShiftOf f a b || FMulV5.stickyBitAfterShiftOf f a b) =
      decide (FMulV3.specR f a b ≠ 0) := by
  have hfact := FMulV5.step3_facts f hf hmb a b ha hb
  rcases hfact with ⟨hman, hround3, hsticky3, hKstep, hlsb, hu1, hQlo,
    hQhi, hKlow, hKhi⟩
  have hsubEq : FMulV5.outputSubnormalOf f a b =
      decide (FMulV3.specK f a b < f.eMin) := by
    simpa [FMulV5.outputSubnormalOf, FMulV5.step3ExpMulAdjOf] using
      FMulV4.outputSubnormal_eq f hf hmb a b ha hb
  by_cases hsub : FMulV3.specK f a b < f.eMin
  · -- Subnormal/zero result: use the shifted rounding position.
    have hsubTrue : FMulV5.outputSubnormalOf f a b = true := by
      rw [hsubEq]; simp [hsub]
    let K := FMulV3.specK f a b
    let M := FMulV3.specM f a b
    let U := Nat.log2 M - f.mBits
    let dInt : Int := f.eMin - K
    let d : Nat := dInt.toNat
    let S := U + d
    have hK_eq : K = FMulV3.specK f a b := rfl
    have hM_eq : M = FMulV3.specM f a b := rfl
    have hdIntPos : 0 < dInt := by dsimp [dInt, K]; omega
    have hdIntNonneg : 0 ≤ dInt := by omega
    have hdPos : 1 ≤ d := by
      dsimp [d]
      have h : (dInt.toNat : Int) = dInt := Int.toNat_of_nonneg hdIntNonneg
      omega
    have hdIntEq : (d : Int) = dInt := by
      dsimp [d]
      exact Int.toNat_of_nonneg hdIntNonneg
    have hKstep' : (FMulV5.step3ExpMulAdjOf f a b).toInt = K := hKstep
    have heMin_eq : f.eMin = 1 - (f.bias : Int) := eMin_eq_local f
    have hpowE1I : ((2 ^ (f.eBits + 1) : Nat) : Int) =
        4 * (f.bias : Int) + 4 := by
      exact_mod_cast pow_eBits_add_one_eq_local f hf
    have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
    have hKlow' : 2 * (1 - (f.bias : Int) - (f.mBits : Int)) ≤ K := by
      have h := hKlow
      rw [heMin_eq] at h
      exact h
    have hdIntLt : dInt < ((2 ^ (f.eBits + 1) : Nat) : Int) := by
      dsimp [dInt]
      rw [heMin_eq]
      calc
        1 - (f.bias : Int) - K < 4 * (f.bias : Int) + 4 := by omega
        _ = ((2 ^ (f.eBits + 1) : Nat) : Int) := hpowE1I.symm
    have hOfIntEMin2 :
        (BitVec.ofInt (f.eBits + 2) f.eMin).toInt = f.eMin := by
      have hw : 1 ≤ f.eBits + 2 := by omega
      have hw_eq2 : f.eBits + 2 - 1 = f.eBits + 1 := by omega
      apply toInt_ofInt_of_range_local (w := f.eBits + 2) hw f.eMin
      · rw [hw_eq2, hpowE1I, heMin_eq]
        omega
      · rw [hw_eq2, hpowE1I, heMin_eq]
        omega
    have hRSInt : (FMulV3.rightShiftOf f (FMulV5.step3ExpMulAdjOf f a b)).toInt =
        dInt := by
      have hw : 1 ≤ f.eBits + 2 := by omega
      have hw_eq2 : f.eBits + 2 - 1 = f.eBits + 1 := by omega
      have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
          (BitVec.ofInt (f.eBits + 2) f.eMin).toInt -
            (FMulV5.step3ExpMulAdjOf f a b).toInt := by
        rw [hOfIntEMin2, hKstep', hw_eq2, hpowE1I]
        rw [heMin_eq]
        omega
      have hhi : (BitVec.ofInt (f.eBits + 2) f.eMin).toInt -
            (FMulV5.step3ExpMulAdjOf f a b).toInt <
          ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
        rw [hOfIntEMin2, hKstep', hw_eq2, hpowE1I]
        rw [heMin_eq]
        omega
      unfold FMulV3.rightShiftOf
      rw [toInt_sub_of_range_local hw _ _ hlo hhi, hOfIntEMin2, hKstep']
    have hRStoNat : (FMulV3.rightShiftOf f (FMulV5.step3ExpMulAdjOf f a b)).toNat =
        d := by
      have h0 : 0 ≤ (FMulV3.rightShiftOf f (FMulV5.step3ExpMulAdjOf f a b)).toInt := by
        rw [hRSInt]
        exact hdIntNonneg
      have hlt : (FMulV3.rightShiftOf f (FMulV5.step3ExpMulAdjOf f a b)).toInt <
          ((2 ^ (f.eBits + 2) : Nat) : Int) := by
        rw [hRSInt]
        have hle : ((2 ^ (f.eBits + 1) : Nat) : Int) ≤
            ((2 ^ (f.eBits + 2) : Nat) : Int) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        omega
      have h := toNat_of_toInt_nonneg_lt_local
        (FMulV3.rightShiftOf f (FMulV5.step3ExpMulAdjOf f a b)) h0 hlt
      rw [hRSInt] at h
      exact h
    have hSspec : FMulV3.specS f a b = S := by
      unfold FMulV3.specS
      have hnot : ¬ f.eMin ≤ FMulV3.specK f a b := by omega
      simp only [hnot, ite_false]
      have hspecKdef : FMulV3.specK f a b = FMulV3.specE f a b +
          ((M.log2 : Int) - 2 * (f.mBits : Int)) := rfl
      have hMleLog : f.mBits ≤ Nat.log2 (FMulV3.specM f a b) := by omega
      have hUInt : (U : Int) = (M.log2 : Int) - (f.mBits : Int) := by
        dsimp [U, M]
        exact Int.ofNat_sub hMleLog
      have hSint : (f.mBits : Int) + f.eMin - FMulV3.specE f a b =
          ((U + d : Nat) : Int) := by
        rw [Int.natCast_add, hUInt, hdIntEq]
        dsimp [dInt, K]
        rw [hspecKdef]
        omega
      change ((f.mBits : Int) + f.eMin - FMulV3.specE f a b).toNat = S
      dsimp [S]
      rw [hSint]
      exact Int.toNat_natCast (U + d)
    have hspecR : FMulV3.specR f a b = M % 2 ^ S := by
      unfold FMulV3.specR
      rw [hSspec]
    let eAdj := FMulV5.step3ExpMulAdjOf f a b
    let w := FMulV3.manWithLeadingOneOf f (FMulV5.step3ResManOf f a b)
    have hW : w.toNat = FMulV5.specNormalQ f a b := by
      dsimp [w]
      unfold FMulV3.manWithLeadingOneOf
      let x := BitVec.zeroExtend (f.mBits + 1) (FMulV5.step3ResManOf f a b)
      let y := BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)
      have hx : x.toNat = (FMulV5.step3ResManOf f a b).toNat := by
        dsimp [x]
        apply zeroExtend_toNat_eq_local
        omega
      have hy : y.toNat = 2 ^ f.mBits := by
        dsimp [y]
        rw [BitVec.toNat_ofNat]
        apply Nat.mod_eq_of_lt
        rw [Nat.pow_succ]
        have hp := Nat.two_pow_pos f.mBits
        omega
      have hsumlt : x.toNat + y.toNat < 2 ^ (f.mBits + 1) := by
        rw [hx, hy, hman]
        omega
      change (x + y).toNat = FMulV5.specNormalQ f a b
      rw [BitVec.toNat_add_of_lt hsumlt, hx, hy, hman]
      omega
    let round4 := FMulV3.roundBitAfterShiftOf f eAdj (FMulV5.step3ResManOf f a b)
    have hround4 : round4 = decide (2 ^ (S - 1) ≤ M % 2 ^ S) := by
      have hSdef : S = U + d := rfl
      rw [hSdef]
      dsimp [round4]
      unfold FMulV3.roundBitAfterShiftOf
      rw [hRStoNat]
      have hdec : decide (2 ^ (U + d - 1) ≤ M % 2 ^ (U + d)) =
          decide (2 ^ (d - 1) ≤ M / 2 ^ U % 2 ^ d) :=
        decide_eq_decide.mpr (mod_pow_half_le_iff M U d hdPos)
      rw [hdec]
      have hdne : d ≠ 0 := by omega
      change (if d = 0 then false else if d ≤ f.mBits + 1 then
          w.getLsbD (d - 1) else false) =
        decide (2 ^ (d - 1) ≤ M / 2 ^ U % 2 ^ d)
      by_cases hdle : d ≤ f.mBits + 1
      · simp only [hdne, ite_false, hdle, ite_true]
        rw [getLsbD_eq_decide_mod, hW]
        have hpowd : (d - 1) + 1 = d := by omega
        rw [hpowd]
        rfl
      · have hdgt : f.mBits + 1 < d := Nat.lt_of_not_le hdle
        simp only [hdne, ite_false, hdle, ite_false]
        have hnot : ¬ 2 ^ (d - 1) ≤ M / 2 ^ U % 2 ^ d := by
          have hpowle : 2 ^ (f.mBits + 1) ≤ 2 ^ (d - 1) :=
            Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
          have hQdef : FMulV5.specNormalQ f a b = M / 2 ^ U := rfl
          have hQlt2 : FMulV5.specNormalQ f a b < 2 ^ (d - 1) := by omega
          have hmod : M / 2 ^ U % 2 ^ d = M / 2 ^ U := by
            apply Nat.mod_eq_of_lt
            have hpowlt : 2 ^ (f.mBits + 1) < 2 ^ d :=
              Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
            omega
          rw [hmod]
          rw [hQdef] at hQlt2
          omega
        simp [hnot]
    let sticky4 := FMulV3.stickyBitAfterShiftOf f
      (FMulV5.step3RoundBitOf f a b) (FMulV5.step3StickyBitOf f a b) eAdj
      (FMulV5.step3ResManOf f a b)
    have hOld : (FMulV5.step3StickyBitOf f a b ||
        FMulV5.step3RoundBitOf f a b) =
        decide (FMulV5.specNormalR f a b ≠ 0) := by
      rw [hsticky3, hround3, Bool.or_comm]
      exact round_or_sticky_eq (FMulV5.specNormalR f a b)
        (Nat.log2 (FMulV3.specM f a b) - f.mBits) hu1
    have hShiftCond :
        decide (w.toNat % 2 ^ Nat.min (f.mBits + 1) (d - 1) ≠ 0) =
          decide (FMulV5.specNormalQ f a b % 2 ^ (d - 1) ≠ 0) := by
      rw [hW]
      by_cases hle : f.mBits + 1 ≤ d - 1
      · have hmin : Nat.min (f.mBits + 1) (d - 1) = f.mBits + 1 :=
          Nat.min_eq_left hle
        have hQlt2 : FMulV5.specNormalQ f a b < 2 ^ (d - 1) := by
          have hpowle : 2 ^ (f.mBits + 1) ≤ 2 ^ (d - 1) :=
            Nat.pow_le_pow_right (by omega : 0 < 2) hle
          omega
        have hmod1 : FMulV5.specNormalQ f a b % 2 ^ (f.mBits + 1) =
            FMulV5.specNormalQ f a b := Nat.mod_eq_of_lt hQhi
        have hmod2 : FMulV5.specNormalQ f a b % 2 ^ (d - 1) =
            FMulV5.specNormalQ f a b := Nat.mod_eq_of_lt hQlt2
        rw [hmin, hmod1, hmod2]
      · have hlt : d - 1 < f.mBits + 1 := by omega
        have hmin : Nat.min (f.mBits + 1) (d - 1) = d - 1 :=
          Nat.min_eq_right (Nat.le_of_lt hlt)
        rw [hmin]
    have hsticky4 : sticky4 = decide (M % 2 ^ S % 2 ^ (S - 1) ≠ 0) := by
      have hSdef : S = U + d := rfl
      rw [hSdef]
      dsimp [sticky4]
      unfold FMulV3.stickyBitAfterShiftOf
      dsimp only
      rw [hRStoNat]
      rw [hShiftCond, hOld]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      simpa [FMulV5.specNormalR, FMulV5.specNormalQ, M, U] using
        (mod_pow_sticky_iff M U d hdPos).symm
    unfold FMulV5.roundBitAfterShiftOf FMulV5.stickyBitAfterShiftOf
    simp only [hsubTrue, ite_true]
    change (round4 || sticky4) = decide (FMulV3.specR f a b ≠ 0)
    rw [hround4, hsticky4, hspecR]
    have hSpos : 1 ≤ S := by dsimp [S]; omega
    exact round_or_sticky_eq (M % 2 ^ S) S hSpos
  · -- Normal result: the step-3 bits are already at the target quantum.
    have hnormal : f.eMin ≤ FMulV3.specK f a b := by omega
    have hsubFalse : FMulV5.outputSubnormalOf f a b = false := by
      rw [hsubEq]; simp [hsub]
    have hspecR : FMulV3.specR f a b = FMulV5.specNormalR f a b := by
      unfold FMulV3.specR FMulV3.specS
      rw [ite_eq_left hnormal]
      rfl
    unfold FMulV5.roundBitAfterShiftOf FMulV5.stickyBitAfterShiftOf
    simp only [hsubFalse, Bool.false_eq_true, ite_false]
    rw [hround3, hsticky3]
    have hru := round_or_sticky_eq (FMulV5.specNormalR f a b)
      (Nat.log2 (FMulV3.specM f a b) - f.mBits) hu1
    rw [hru, hspecR]

theorem FMulV5.flags_eq_specFlags (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FMulV5.flags f a b rm tm = FMulV5.specFlags f a b rm tm := by
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · have hfinA : f.isFiniteNonzeroB a = true :=
      (Bool.and_eq_true_iff.mp hfin).1
    have hfinB : f.isFiniteNonzeroB b = true :=
      (Bool.and_eq_true_iff.mp hfin).2
    have ha : f.isFiniteNonzero a :=
      (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
    have hb : f.isFiniteNonzero b :=
      (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
    have hover := FMulV5.overflowOf_eq f hf hmb a b ha hb rm
    have hdisc := FMulV5.discard_iff f hf hmb a b ha hb
    have htb : FMulV5.outputSubnormalOf f a b =
        decide (FMulV3.specK f a b < f.eMin) := by
      simpa [FMulV5.outputSubnormalOf, FMulV5.step3ExpMulAdjOf] using
        FMulV4.outputSubnormal_eq f hf hmb a b ha hb
    have hta := FMulV5.tinyAfterRound_eq_spec f hf hmb a b ha hb rm
    unfold FMulV5.flags FMulV5.specFlags
    simp only [hfin, Bool.true_and, hover, hdisc]
    cases tm with
    | before =>
        simp [htb]
    | after =>
        simp [hta]
  · have hfinFalse : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfin
    unfold FMulV5.flags FMulV5.specFlags
    simp [hfinFalse]

theorem FMulV5_correct : FMulV5_correct_statement := by
  unfold FMulV5_correct_statement
  intro f hf hmb a b rm tm
  have h4 := FMulV4_correct f hf hmb a b rm tm
  have hflags := FMulV5.flags_eq_specFlags f hf hmb a b rm tm
  unfold FMulV5 FMulV5.spec
  rw [h4, hflags]

end Fpu
