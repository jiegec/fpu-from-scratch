import Fpu.FMul.Impl.FMulV2
import Fpu.FMul.Spec.FMulV2Spec
import Fpu.FMul.Proof.FMulV1Proof
import Fpu.FAdd.Proof.FAddV3Proof
import Lean.Elab.Tactic.Omega

/-!
# Correctness of FMulV2

FMulV2 extends the normal-operand correctness of FMulV1 with the round and
sticky bits, the five rounding modes, and the possible carry from rounding
into the exponent.  The proof reuses the FMulV1 product/normalization
theorems and the signed rounding-logic agreement from FAddV3.
-/

namespace Fpu

/-! ## Small helpers -/

private theorem toNat_of_toInt_nonneg_lt {w : Nat} (x : BitVec w)
    (h0 : 0 ≤ x.toInt) (hlt : x.toInt < ((2 ^ w : Nat) : Int)) :
    x.toNat = x.toInt.toNat := by
  rw [bitvec_toNat_eq_mod_toInt x]
  have hmod : x.toInt % ((2 ^ w : Nat) : Int) = x.toInt :=
    Int.emod_eq_of_lt h0 hlt
  rw [hmod]

private theorem toNat_of_toInt_eq {w : Nat} (x : BitVec w) {J : Int}
    (h : x.toInt = J) (h0 : 0 ≤ J) (hlt : J < ((2 ^ w : Nat) : Int)) :
    x.toNat = J.toNat := by
  rw [toNat_of_toInt_nonneg_lt x (by rw [h]; exact h0) (by rw [h]; exact hlt), h]

private theorem zeroExtend_toNat_eq {w v : Nat} (h : w ≤ v) (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  calc
    x.toNat < 2 ^ w := x.isLt
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h

private theorem pow_two_intCast_mul_nat (w : Nat) (hw : 1 ≤ w) :
    ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
  have h := pow_two_eq_two_mul_pred w hw
  rw [h]
  simp [Int.natCast_mul]

private theorem toInt_add_of_range {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow : ((2 ^ w : Nat) : Int) =
        2 * ((2 ^ (w - 1) : Nat) : Int) := pow_two_intCast_mul_nat w hw
    rw [hpow]
    omega
  · have hpow : ((2 ^ w : Nat) : Int) =
        2 * ((2 ^ (w - 1) : Nat) : Int) := pow_two_intCast_mul_nat w hw
    rw [hpow]
    omega

private theorem toInt_ofNat_of_lt_half {w d : Nat} (hw : 2 ≤ w)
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

/-! ## Leading-bit position and pre-rounding significand -/

/-- The normalized product significand is located by the carry bit from
the significand multiplication. -/
theorem FMulV2.specUXY_eq (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    FMulV2.specUXY f ma mb =
      f.mBits +
        (if (FMulV1.mul f ma mb).getLsbD (2 * f.mBits + 1) then 1 else 0) := by
  unfold FMulV2.specUXY
  rw [FMulV1.log2_prod f hf ma mb]
  by_cases hc : (FMulV1.mul f ma mb).getLsbD (2 * f.mBits + 1) = true
  · simp [hc]
    omega
  · have hcf : (FMulV1.mul f ma mb).getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    omega

theorem FMulV2.specUXY_ge_one (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    1 ≤ FMulV2.specUXY f ma mb := by
  have hm : 1 ≤ f.mBits := hf.2
  have h := FMulV2.specUXY_eq f hf ma mb
  by_cases hc : (FMulV1.mul f ma mb).getLsbD (2 * f.mBits + 1) = true
  · have h' := h
    simp [hc] at h'
    omega
  · have hcf : (FMulV1.mul f ma mb).getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    have h' := h
    rw [hcf] at h'
    simp at h'
    omega

/-- The normalized pre-rounding significand lies in `[2^mBits, 2^(mBits+1))`. -/
theorem FMulV2.specQXY_bounds (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    2 ^ f.mBits ≤ FMulV2.specQXY f ma mb ∧
      FMulV2.specQXY f ma mb < 2 ^ (f.mBits + 1) := by
  let M := FMulV1.exactProdXY f ma mb
  let L := Nat.log2 M
  let u := L - f.mBits
  have hbounds := FMulV1.exactProdXY_bounds f hf ma mb
  have hMne : M ≠ 0 := by
    have hpos : 0 < 2 ^ (2 * f.mBits) := Nat.two_pow_pos _
    have h := hbounds.1
    omega
  have hlog := (Nat.log2_eq_iff hMne).mp rfl
  have hLge : 2 * f.mBits ≤ L := by
    have h := (Nat.le_log2 hMne).mpr hbounds.1
    simpa [L] using h
  have hQlo : 2 ^ f.mBits ≤ M / 2 ^ u := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    have hpow : 2 ^ f.mBits * 2 ^ u = 2 ^ L := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [u]
      omega
    rw [hpow]
    exact hlog.1
  have hQhi : M / 2 ^ u < 2 ^ (f.mBits + 1) := by
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ u * 2 ^ (f.mBits + 1) = 2 ^ (L + 1) := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [u]
      omega
    rw [hpow]
    exact hlog.2
  have hspec : FMulV2.specQXY f ma mb = M / 2 ^ u := rfl
  rw [hspec]
  exact ⟨hQlo, hQhi⟩

theorem FMulV2.roundIncrement_le_one (rm : RoundingMode) (sign : Bool)
    (q r u : Nat) :
    FAddV3.roundIncrement rm sign q r u ≤ 1 := by
  unfold FAddV3.roundIncrement
  by_cases h : FAddV3.roundIncrementBool rm sign q r u <;> simp [h]

/-- After rounding, the significand stays at least `2^mBits` and can carry
out at most to exactly `2^(mBits + 1)`. -/
theorem FMulV2.specQAfterXY_bounds (f : Format) (hf : f.Valid)
    (sign : Bool) (ma mb : BitVec f.mBits) (rm : RoundingMode) :
    2 ^ f.mBits ≤ FMulV2.specQAfterXY f sign ma mb rm ∧
      FMulV2.specQAfterXY f sign ma mb rm ≤ 2 ^ (f.mBits + 1) := by
  have hQ := FMulV2.specQXY_bounds f hf ma mb
  have hinc := FMulV2.roundIncrement_le_one rm sign
    (FMulV2.specQXY f ma mb) (FMulV2.specRXY f ma mb)
    (FMulV2.specUXY f ma mb)
  dsimp [FMulV2.specQAfterXY]
  constructor <;> omega

/-! ## Round and sticky bits -/

theorem FMulV2.roundBitOf_eq (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    FMulV2.roundBitOf f (FMulV1.mul f ma mb) =
      decide (2 ^ (FMulV2.specUXY f ma mb - 1) ≤
        FMulV2.specRXY f ma mb) := by
  let mul := FMulV1.mul f ma mb
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let M := FMulV1.exactProdXY f ma mb
  let u := FMulV2.specUXY f ma mb
  have hM : mul.toNat = M := FMulV1.mul_toNat f hf ma mb
  have hu : u = f.mBits + (if carry then 1 else 0) :=
    FMulV2.specUXY_eq f hf ma mb
  have hu1 : 1 ≤ u := FMulV2.specUXY_ge_one f hf ma mb
  unfold FMulV2.roundBitOf
  change mul.getLsbD (if carry then f.mBits else f.mBits - 1) =
    decide (2 ^ (u - 1) ≤ FMulV2.specRXY f ma mb)
  have hbit : (if carry then f.mBits else f.mBits - 1) = u - 1 := by
    by_cases hc : carry = true
    · have h1 : f.mBits = u - 1 := by
        simp [hc] at hu
        omega
      simp [hc, h1]
    · have hcf : carry = false := Bool.eq_false_iff.mpr hc
      have h1 : f.mBits - 1 = u - 1 := by
        simp [hcf] at hu
        omega
      simp [hcf, h1]
  rw [hbit, getLsbD_eq_decide_mod, hM]
  have hpow : (u - 1) + 1 = u := by omega
  rw [hpow]
  rfl

theorem FMulV2.stickyBitOf_eq (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    FMulV2.stickyBitOf f (FMulV1.mul f ma mb) =
      decide (FMulV2.specRXY f ma mb % 2 ^ (FMulV2.specUXY f ma mb - 1) ≠ 0) := by
  let mul := FMulV1.mul f ma mb
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let M := FMulV1.exactProdXY f ma mb
  let u := FMulV2.specUXY f ma mb
  have hM : mul.toNat = M := FMulV1.mul_toNat f hf ma mb
  have hu : u = f.mBits + (if carry then 1 else 0) :=
    FMulV2.specUXY_eq f hf ma mb
  have hu1 : 1 ≤ u := FMulV2.specUXY_ge_one f hf ma mb
  unfold FMulV2.stickyBitOf
  change decide (mul.toNat % 2 ^ (if carry then f.mBits else f.mBits - 1) ≠ 0) =
    decide (FMulV2.specRXY f ma mb % 2 ^ (u - 1) ≠ 0)
  have hbit : (if carry then f.mBits else f.mBits - 1) = u - 1 := by
    by_cases hc : carry = true
    · have h1 : f.mBits = u - 1 := by
        simp [hc] at hu
        omega
      simp [hc, h1]
    · have hcf : carry = false := Bool.eq_false_iff.mpr hc
      have h1 : f.mBits - 1 = u - 1 := by
        simp [hcf] at hu
        omega
      simp [hcf, h1]
  rw [hbit, hM]
  have hspecR : FMulV2.specRXY f ma mb = M % 2 ^ u := rfl
  rw [hspecR]
  have hdvd : 2 ^ (u - 1) ∣ 2 ^ u := by
    rw [show u = (u - 1) + 1 by omega, Nat.pow_succ]
    exact Nat.dvd_mul_right _ _
  rw [Nat.mod_mod_of_dvd M hdvd]

/-! ## Rounding increment -/

theorem FMulV2.resMan_lsb_eq (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    (FMulV2.resManOf f (FMulV1.mul f ma mb)).getLsbD 0 =
      decide (FMulV2.specQXY f ma mb % 2 = 1) := by
  let Q := FMulV2.specQXY f ma mb
  have hQ := FMulV2.specQXY_bounds f hf ma mb
  have hm1 : 1 ≤ f.mBits := hf.2
  have hman : FMulV2.resManOf f (FMulV1.mul f ma mb) =
      FMulV1.resMan f (FMulV1.mul f ma mb) := rfl
  rw [hman, getLsbD_eq_decide_mod, FMulV1.resMan_toNat f hf ma mb]
  have hspec : FMulV1.specMantXY f ma mb = Q - 2 ^ f.mBits := rfl
  rw [hspec]
  change decide (1 ≤ (Q - 2 ^ f.mBits) % 2) = decide (Q % 2 = 1)
  have hpow2 : 2 ^ f.mBits % 2 = 0 := by
    rw [show f.mBits = (f.mBits - 1) + 1 by omega, Nat.pow_succ,
      Nat.mul_comm, Nat.mul_mod_right]
  have hpar : (Q - 2 ^ f.mBits) % 2 = Q % 2 := by
    have hsub : Q - 2 ^ f.mBits + 2 ^ f.mBits = Q :=
      Nat.sub_add_cancel hQ.1
    have h1 : (Q - 2 ^ f.mBits + 2 ^ f.mBits) % 2 =
        (Q - 2 ^ f.mBits) % 2 := by
      rw [Nat.add_mod, hpow2]
      simp
    rw [hsub] at h1
    exact h1.symm
  rw [hpar]
  have hlt : Q % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : Q % 2 = 1
  · simp [h]
  · have h0 : Q % 2 = 0 := by omega
    simp [h0]

/-- The hardware round/sticky/lsb decision agrees with exact-remainder
rounding for both signs and all five rounding modes. -/
theorem FMulV2.incrementOf_eq (f : Format) (hf : f.Valid)
    (sign : Bool) (ma mb : BitVec f.mBits) (rm : RoundingMode) :
    FMulV2.incrementOf f sign (FMulV1.mul f ma mb) rm =
      FAddV3.roundIncrementBool rm sign
        (FMulV2.specQXY f ma mb) (FMulV2.specRXY f ma mb)
        (FMulV2.specUXY f ma mb) := by
  unfold FMulV2.incrementOf
  rw [FMulV2.roundBitOf_eq f hf ma mb,
    FMulV2.stickyBitOf_eq f hf ma mb,
    FMulV2.resMan_lsb_eq f hf ma mb]
  have hu : 1 ≤ FMulV2.specUXY f ma mb :=
    FMulV2.specUXY_ge_one f hf ma mb
  have hR : FMulV2.specRXY f ma mb < 2 ^ FMulV2.specUXY f ma mb :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  exact FAddV2.roundingLogic_grs_signed rm sign
    (FMulV2.specQXY f ma mb) (FMulV2.specRXY f ma mb)
    (FMulV2.specUXY f ma mb) hu hR

theorem FMulV2.roundIncrement_eq (f : Format) (hf : f.Valid)
    (sign : Bool) (ma mb : BitVec f.mBits) (rm : RoundingMode) :
    (if FMulV2.incrementOf f sign (FMulV1.mul f ma mb) rm then 1 else 0) =
      FAddV3.roundIncrement rm sign
        (FMulV2.specQXY f ma mb) (FMulV2.specRXY f ma mb)
        (FMulV2.specUXY f ma mb) := by
  unfold FAddV3.roundIncrement
  rw [FMulV2.incrementOf_eq f hf sign ma mb rm]

/-! ## Mantissa rounding and its carry -/

theorem FMulV2.mantAfterPlus_toNat (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) (increment : Bool) :
    (FMulV2.mantAfterPlus f (FMulV2.resManOf f (FMulV1.mul f ma mb))
        increment).toNat =
      FMulV1.specMantXY f ma mb + (if increment then 1 else 0) := by
  let resMan := FMulV2.resManOf f (FMulV1.mul f ma mb)
  let Q := FMulV2.specQXY f ma mb
  let K := 2 ^ f.mBits
  have hQ := FMulV2.specQXY_bounds f hf ma mb
  have hres : resMan.toNat = FMulV1.specMantXY f ma mb :=
    FMulV1.resMan_toNat f hf ma mb
  have hspec : FMulV1.specMantXY f ma mb = Q - K := rfl
  let x := BitVec.zeroExtend (f.mBits + 1) resMan
  let y := BitVec.ofNat (f.mBits + 1) (if increment then 1 else 0)
  have hze : x.toNat = resMan.toNat := by
    dsimp [x]
    apply zeroExtend_toNat_eq
    omega
  have hy : y.toNat = (if increment then 1 else 0) := by
    dsimp [y]
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    cases increment <;> simp [Nat.two_pow_pos]
  have hsumlt : x.toNat + y.toNat < 2 ^ (f.mBits + 1) := by
    rw [hze, hy, hres, hspec]
    have hpow : 2 ^ (f.mBits + 1) = 2 * K := by
      dsimp [K]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hinc : (if increment then 1 else 0) ≤ 1 := by
      cases increment <;> simp
    have hQhi := hQ.2
    omega
  unfold FMulV2.mantAfterPlus
  change (x + y).toNat = _
  rw [BitVec.toNat_add_of_lt hsumlt, hze, hy, hres]

theorem FMulV2.mantAfterPlus_spec (f : Format) (hf : f.Valid)
    (sign : Bool) (ma mb : BitVec f.mBits) (rm : RoundingMode) :
    (FMulV2.mantAfterPlus f (FMulV2.resManOf f (FMulV1.mul f ma mb))
        (FMulV2.incrementOf f sign (FMulV1.mul f ma mb) rm)).toNat =
      FMulV2.specQAfterXY f sign ma mb rm - 2 ^ f.mBits := by
  have h1 := FMulV2.mantAfterPlus_toNat f hf ma mb
    (FMulV2.incrementOf f sign (FMulV1.mul f ma mb) rm)
  have h2 := FMulV2.roundIncrement_eq f hf sign ma mb rm
  have hQ := FMulV2.specQXY_bounds f hf ma mb
  have hspec : FMulV1.specMantXY f ma mb = FMulV2.specQXY f ma mb - 2 ^ f.mBits := rfl
  dsimp [FMulV2.specQAfterXY]
  rw [h1, h2, hspec]
  omega

theorem FMulV2.carryAfterPlusOf_eq (f : Format) (hf : f.Valid)
    (sign : Bool) (ma mb : BitVec f.mBits) (rm : RoundingMode) :
    FMulV2.carryAfterPlusOf f (FMulV1.mul f ma mb)
        (FMulV2.incrementOf f sign (FMulV1.mul f ma mb) rm) =
      decide (FMulV2.specQAfterXY f sign ma mb rm = 2 ^ (f.mBits + 1)) := by
  let after := FMulV2.mantAfterPlus f (FMulV2.resManOf f (FMulV1.mul f ma mb))
    (FMulV2.incrementOf f sign (FMulV1.mul f ma mb) rm)
  let Q' := FMulV2.specQAfterXY f sign ma mb rm
  have hafter : after.toNat = Q' - 2 ^ f.mBits :=
    FMulV2.mantAfterPlus_spec f hf sign ma mb rm
  have hQ := FMulV2.specQAfterXY_bounds f hf sign ma mb rm
  have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hlt : after.toNat < 2 ^ (f.mBits + 1) := by
    rw [hafter]
    omega
  have hbit := getLsbD_eq_true_iff_two_pow_le after f.mBits hlt
  have hiff : FMulV2.carryAfterPlusOf f (FMulV1.mul f ma mb)
      (FMulV2.incrementOf f sign (FMulV1.mul f ma mb) rm) = true ↔
      Q' = 2 ^ (f.mBits + 1) := by
    change after.getLsbD f.mBits = true ↔ Q' = 2 ^ (f.mBits + 1)
    rw [hbit, hafter]
    constructor
    · intro hle
      omega
    · intro heq
      rw [heq]
      omega
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact hiff

theorem FMulV2.specMantXY_lt (f : Format) (hf : f.Valid)
    (sign : Bool) (ma mb : BitVec f.mBits) (rm : RoundingMode) :
    FMulV2.specMantXY f sign ma mb rm < 2 ^ f.mBits := by
  have hQ := FMulV2.specQAfterXY_bounds f hf sign ma mb rm
  have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
    rw [Nat.pow_succ, Nat.mul_comm]
  unfold FMulV2.specMantXY
  by_cases h : FMulV2.specQAfterXY f sign ma mb rm = 2 ^ (f.mBits + 1)
  · simp [h, Nat.two_pow_pos]
  · simp only [h, ite_false]
    omega

theorem FMulV2.resManFinal_eq (f : Format) (hf : f.Valid)
    (sign : Bool) (ma mb : BitVec f.mBits) (rm : RoundingMode) :
    FMulV2.resManFinalOf f (FMulV1.mul f ma mb)
        (FMulV2.incrementOf f sign (FMulV1.mul f ma mb) rm) =
      BitVec.ofNat f.mBits (FMulV2.specMantXY f sign ma mb rm) := by
  let after := FMulV2.mantAfterPlus f (FMulV2.resManOf f (FMulV1.mul f ma mb))
    (FMulV2.incrementOf f sign (FMulV1.mul f ma mb) rm)
  let Q' := FMulV2.specQAfterXY f sign ma mb rm
  have hafter : after.toNat = Q' - 2 ^ f.mBits :=
    FMulV2.mantAfterPlus_spec f hf sign ma mb rm
  have hcarry : after.getLsbD f.mBits =
      decide (Q' = 2 ^ (f.mBits + 1)) :=
    FMulV2.carryAfterPlusOf_eq f hf sign ma mb rm
  have hQ := FMulV2.specQAfterXY_bounds f hf sign ma mb rm
  have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hmlt := FMulV2.specMantXY_lt f hf sign ma mb rm
  apply BitVec.eq_of_toNat_eq
  unfold FMulV2.resManFinalOf
  change (if after.getLsbD f.mBits then BitVec.ofNat f.mBits 0
    else after.extractLsb' 0 f.mBits).toNat =
      (BitVec.ofNat f.mBits (FMulV2.specMantXY f sign ma mb rm)).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmlt]
  by_cases hp : FMulV2.specQAfterXY f sign ma mb rm = 2 ^ (f.mBits + 1)
  · have hp' : Q' = 2 ^ (f.mBits + 1) := hp
    have hctrue : after.getLsbD f.mBits = true := by
      rw [hcarry]
      simp [hp']
    simp [hctrue, FMulV2.specMantXY, hp]
  · have hp' : ¬ Q' = 2 ^ (f.mBits + 1) := hp
    have hcfalse : after.getLsbD f.mBits = false := by
      rw [hcarry]
      simp [hp']
    simp only [hcfalse, Bool.false_eq_true, ite_false]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    have hlen : after.toNat < 2 ^ f.mBits := by
      rw [hafter]
      omega
    rw [Nat.mod_eq_of_lt hlen, hafter]
    dsimp [Q']
    simp [FMulV2.specMantXY, hp]

/-! ## Exponent arithmetic and packing -/

/-- The final exponent field expressed as an integer: the sum of the
unbiased exponents plus the bias, the normalization carry, and the
rounding carry. -/
private def FMulV2.expInt (f : Format) (ea eb : BitVec f.eBits)
    (carry carryAfter : Bool) : Int :=
  (ea.toNat : Int) + (eb.toNat : Int) - (f.bias : Int)
    + (if carry then (1 : Int) else 0)
    + (if carryAfter then (1 : Int) else 0)

theorem FMulV2.resExp_toInt (f : Format) (hf : f.Valid)
    (ea eb : BitVec f.eBits)
    (ha1 : 1 ≤ ea.toNat) (ha2 : ea.toNat ≤ 2 ^ f.eBits - 2)
    (hb1 : 1 ≤ eb.toNat) (hb2 : eb.toNat ≤ 2 ^ f.eBits - 2)
    (carry carryAfter : Bool)
    (hlo : 1 ≤ FMulV2.expInt f ea eb carry carryAfter)
    (hhi : FMulV2.expInt f ea eb carry carryAfter ≤
      ((2 ^ f.eBits - 2 : Nat) : Int)) :
    (FMulV2.resExpOf f ea eb carry carryAfter).toInt =
      FMulV2.expInt f ea eb carry carryAfter := by
  let w := f.eBits + 1
  let P : Int := (2 : Int) ^ (f.eBits - 1)
  let cI : Int := if carry then (1 : Int) else 0
  let rI : Int := if carryAfter then (1 : Int) else 0
  let base : Int := (ea.toNat : Int) + (eb.toNat : Int)
    - 2 * (f.bias : Int) + cI
  let T : Int := base + rI
  let J := FMulV2.expInt f ea eb carry carryAfter
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have hw : 1 ≤ w := by omega
  have hw2 : 2 ≤ w := by omega
  have hw_eq : w - 1 = f.eBits := by dsimp [w]
  have hBase : (FMulV2.expMulAdjOf f ea eb carry).toInt = base := by
    dsimp [FMulV2.expMulAdjOf, base, cI]
    exact FMulV1.expMulAdj_toInt f hf ea eb ha1 ha2 hb1 hb2 carry
  have hbI : (f.bias : Int) = P - 1 := by
    dsimp [P]
    exact bias_intCast f
  have hpow : ((2 ^ f.eBits : Nat) : Int) = 2 * P := by
    dsimp [P]
    exact two_pow_intCast_eq_mul f.eBits he1
  have hsub : ((2 ^ f.eBits - 2 : Nat) : Int) =
      ((2 ^ f.eBits : Nat) : Int) - 2 := by
    exact Int.ofNat_sub (by
      have h := pow_two_ge_two f.eBits he2
      omega)
  have hP : (1 : Int) ≤ P := by
    dsimp [P]
    exact one_le_two_pow_int (f.eBits - 1)
  have hTJ : T = J - (f.bias : Int) := by
    dsimp [T, J, base, FMulV2.expInt, cI, rI]
    omega
  have hJhi' : J ≤ 2 * P - 2 := by
    have h := hhi
    rw [hsub, hpow] at h
    exact h
  have hTlo : -((2 ^ (w - 1) : Nat) : Int) ≤ T := by
    rw [hw_eq, hTJ, hbI, hpow]
    omega
  have hThi : T < ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hw_eq, hTJ, hbI, hpow]
    omega
  have hExpAfter :
      (FMulV2.expMulAdjAfterPlusOf f (FMulV2.expMulAdjOf f ea eb carry)
        carryAfter).toInt = T := by
    unfold FMulV2.expMulAdjAfterPlusOf
    by_cases hc : carryAfter = true
    · have hOne : (BitVec.ofNat w 1).toInt = (1 : Int) := by
        apply toInt_ofNat_of_lt_half (by omega)
        change 1 < 2 ^ f.eBits
        have hp := pow_two_ge_two f.eBits he2
        omega
      have hT1 : base + (1 : Int) = T := by
        dsimp [T, rI]
        simp [hc]
      have hlo1 : -((2 ^ (w - 1) : Nat) : Int) ≤
          (FMulV2.expMulAdjOf f ea eb carry).toInt
            + (BitVec.ofNat w 1).toInt := by
        rw [hBase, hOne, hT1]
        exact hTlo
      have hhi1 : (FMulV2.expMulAdjOf f ea eb carry).toInt
          + (BitVec.ofNat w 1).toInt < ((2 ^ (w - 1) : Nat) : Int) := by
        rw [hBase, hOne, hT1]
        exact hThi
      simp only [hc, ite_true]
      rw [toInt_add_of_range hw _ _ hlo1 hhi1, hBase, hOne, hT1]
    · have hcf : carryAfter = false := Bool.eq_false_iff.mpr hc
      have hT0 : base = T := by
        dsimp [T, rI]
        simp [hcf]
      simp only [hcf, Bool.false_eq_true, ite_false]
      rw [hBase, hT0]
  have hBiasToInt :
      (BitVec.ofNat (f.eBits + 1) f.bias).toInt = (f.bias : Int) := by
    apply toInt_ofNat_of_lt_half (by omega)
    change f.bias < 2 ^ f.eBits
    unfold Format.bias
    have h := pow_two_eq_two_mul_pred f.eBits he1
    omega
  have hJltHalf : J < ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hw_eq]
    have hle : ((2 ^ f.eBits - 2 : Nat) : Int) ≤
        ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast Nat.sub_le (2 ^ f.eBits) 2
    have h := hhi
    omega
  have hTJ' : T + (f.bias : Int) = J := by
    dsimp [T, J, base, FMulV2.expInt, cI, rI]
    omega
  have hloAdd : -((2 ^ (w - 1) : Nat) : Int) ≤
      (FMulV2.expMulAdjAfterPlusOf f (FMulV2.expMulAdjOf f ea eb carry)
        carryAfter).toInt
        + (BitVec.ofNat (f.eBits + 1) f.bias).toInt := by
    rw [hExpAfter, hBiasToInt, hTJ]
    have hpos : (1 : Int) ≤ ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast Nat.one_le_two_pow (n := f.eBits)
    rw [hw_eq]
    omega
  have hhiAdd : (FMulV2.expMulAdjAfterPlusOf f (FMulV2.expMulAdjOf f ea eb carry)
        carryAfter).toInt
        + (BitVec.ofNat (f.eBits + 1) f.bias).toInt
      < ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hExpAfter, hBiasToInt, hTJ']
    exact hJltHalf
  unfold FMulV2.resExpOf
  rw [toInt_add_of_range hw _ _ hloAdd hhiAdd, hExpAfter, hBiasToInt]
  exact hTJ'

/-! ## Core correctness and main theorem -/

theorem FMulV2_core (f : Format) (hf : f.Valid) (sign : Bool)
    (ea eb : BitVec f.eBits) (ma mb : BitVec f.mBits)
    (rm : RoundingMode)
    (ha1 : 1 ≤ ea.toNat) (ha2 : ea.toNat ≤ 2 ^ f.eBits - 2)
    (hb1 : 1 ≤ eb.toNat) (hb2 : eb.toNat ≤ 2 ^ f.eBits - 2)
    (hno1 : 1 ≤ FMulV2.specExpXY f sign ea eb ma mb rm)
    (hno2 : FMulV2.specExpXY f sign ea eb ma mb rm ≤
      ((2 ^ f.eBits - 2 : Nat) : Int)) :
    FMulV2.finish f sign ea eb ma mb rm =
      f.pack (BitVec.ofBool sign)
        (BitVec.ofNat f.eBits
          (FMulV2.specExpXY f sign ea eb ma mb rm).toNat)
        (BitVec.ofNat f.mBits (FMulV2.specMantXY f sign ma mb rm)) := by
  let mul := FMulV1.mul f ma mb
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let increment := FMulV2.incrementOf f sign mul rm
  let carryAfterPlus :=
    (FMulV2.mantAfterPlus f (FMulV2.resManOf f mul) increment).getLsbD f.mBits
  have hcarryAfter : carryAfterPlus =
      decide (FMulV2.specQAfterXY f sign ma mb rm = 2 ^ (f.mBits + 1)) := by
    change FMulV2.carryAfterPlusOf f mul (FMulV2.incrementOf f sign mul rm) = _
    exact FMulV2.carryAfterPlusOf_eq f hf sign ma mb rm
  have hlogSub : (Nat.log2 (FMulV1.exactProdXY f ma mb) - 2 * f.mBits : Nat) =
      (if carry then 1 else 0) := by
    have hlog := FMulV1.log2_prod f hf ma mb
    rw [hlog]
    change (2 * f.mBits + (if carry then 1 else 0)) - 2 * f.mBits =
      (if carry then 1 else 0)
    by_cases hc : carry = true <;> simp [hc]
  have hroundEq :
      (if FMulV2.specQAfterXY f sign ma mb rm = 2 ^ (f.mBits + 1)
          then (1 : Int) else 0)
        = (if carryAfterPlus then (1 : Int) else 0) := by
    rw [hcarryAfter]
    by_cases hp : FMulV2.specQAfterXY f sign ma mb rm = 2 ^ (f.mBits + 1)
    · simp [hp]
    · simp [hp]
  have hSpecExpInt : FMulV2.specExpXY f sign ea eb ma mb rm =
      FMulV2.expInt f ea eb carry carryAfterPlus := by
    unfold FMulV2.specExpXY FMulV2.expInt
    dsimp only
    have hcastIf : ((if carry then (1 : Nat) else 0 : Nat) : Int) =
        (if carry then (1 : Int) else 0) := by
      by_cases hc : carry = true <;> simp [hc]
    rw [hlogSub, hroundEq, hcastIf]
  have hno1' : 1 ≤ FMulV2.expInt f ea eb carry carryAfterPlus := by
    rw [← hSpecExpInt]
    exact hno1
  have hno2' : FMulV2.expInt f ea eb carry carryAfterPlus ≤
      ((2 ^ f.eBits - 2 : Nat) : Int) := by
    rw [← hSpecExpInt]
    exact hno2
  have hresToInt :
      (FMulV2.resExpOf f ea eb carry carryAfterPlus).toInt =
        FMulV2.expInt f ea eb carry carryAfterPlus :=
    FMulV2.resExp_toInt f hf ea eb ha1 ha2 hb1 hb2 carry carryAfterPlus
      hno1' hno2'
  have hJlo : 0 ≤ FMulV2.expInt f ea eb carry carryAfterPlus := by omega
  have hJlt : FMulV2.expInt f ea eb carry carryAfterPlus <
      ((2 ^ (f.eBits + 1) : Nat) : Int) := by
    have hle : ((2 ^ f.eBits - 2 : Nat) : Int) ≤
        ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast Nat.sub_le (2 ^ f.eBits) 2
    have hpowle : ((2 ^ f.eBits : Nat) : Int) ≤
        ((2 ^ (f.eBits + 1) : Nat) : Int) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    omega
  have hresToNat :
      (FMulV2.resExpOf f ea eb carry carryAfterPlus).toNat =
        (FMulV2.expInt f ea eb carry carryAfterPlus).toNat :=
    toNat_of_toInt_eq _ hresToInt hJlo hJlt
  have hExpField :
      (FMulV2.resExpOf f ea eb carry carryAfterPlus).extractLsb' 0 f.eBits =
        BitVec.ofNat f.eBits
          (FMulV2.specExpXY f sign ea eb ma mb rm).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, hresToNat, BitVec.toNat_ofNat, hSpecExpInt]
    simp only [Nat.shiftRight_zero]
  have hManFinal : FMulV2.resManFinalOf f mul increment =
      BitVec.ofNat f.mBits (FMulV2.specMantXY f sign ma mb rm) :=
    FMulV2.resManFinal_eq f hf sign ma mb rm
  have hfinish : FMulV2.finish f sign ea eb ma mb rm =
      f.pack (BitVec.ofBool sign)
        ((FMulV2.resExpOf f ea eb carry carryAfterPlus).extractLsb' 0 f.eBits)
        (FMulV2.resManFinalOf f mul increment) := rfl
  rw [hfinish, hExpField, hManFinal]

theorem FMulV2_correct : FMulV2_correct_statement := by
  unfold FMulV2_correct_statement
  intro f hf a b rm tm ha hb hno1 hno2
  let sign := FMulV2.specSign f a b
  let ea := f.expField a
  let eb := f.expField b
  let ma := f.manField a
  let mb := f.manField b
  have hno1' : 1 ≤ FMulV2.specExpXY f sign ea eb ma mb rm := by
    simpa [FMulV2.specExp, FMulV2.specSign, sign, ea, eb, ma, mb] using hno1
  have hno2' : FMulV2.specExpXY f sign ea eb ma mb rm ≤
      ((2 ^ f.eBits - 2 : Nat) : Int) := by
    simpa [FMulV2.specExp, FMulV2.specSign, sign, ea, eb, ma, mb] using hno2
  have hcore := FMulV2_core f hf sign ea eb ma mb rm ha.1 ha.2 hb.1 hb.2
    hno1' hno2'
  have hmodel : FMulV2 f a b rm tm =
      (FMulV2.finish f sign ea eb ma mb rm, Flags.zero) := by
    simp [FMulV2, FMulV2.specSign, FMulV1.specSign, sign, ea, eb, ma, mb]
  rw [hmodel, hcore]
  simp [FMulV2.spec, FMulV2.specExp, FMulV2.specMant, FMulV2.specSign,
    sign, ea, eb, ma, mb]

end Fpu
