import Fpu.FMulV4
import Fpu.FMulV5Proof
import Fpu.FMulV6Proof
import Fpu.FMulV7Proof
import Fpu.FMulV8Proof
import Fpu.FMulV9Proof

/-!
# RTL-literal alignment for FMulV4–V9

The executable models in the version modules use a few Boolean
simplifications (notably the special-value selector and flag formulas).  This
file defines the literal branch shapes used by the Chisel selector and flag
logic and proves the model-level equivalences.  It also records slice-level
equivalences for the shared round/sticky helpers and for the V5/V6/V7 overflow
flag assignment placement.
-/

namespace Fpu

private theorem isZero_false_of_isNaN (f : Format) (x : BitVec f.width)
    (h : f.isNaN x = true) : f.isZero x = false := by
  by_cases hz : f.isZero x = true
  · exfalso
    unfold Format.isZero at hz
    unfold Format.isNaN at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz h
    exact h.2 hz.2
  · exact Bool.eq_false_iff.mpr hz

private theorem isInf_false_of_isNaN (f : Format) (x : BitVec f.width)
    (h : f.isNaN x = true) : f.isInf x = false := by
  by_cases hi : f.isInf x = true
  · exfalso
    unfold Format.isInf at hi
    unfold Format.isNaN at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi h
    exact h.2 hi.2
  · exact Bool.eq_false_iff.mpr hi

private theorem isNaN_false_of_isZero (f : Format) (x : BitVec f.width)
    (h : f.isZero x = true) : f.isNaN x = false := by
  by_cases hn : f.isNaN x = true
  · exfalso
    unfold Format.isZero at h
    unfold Format.isNaN at hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h hn
    exact hn.2 h.2
  · exact Bool.eq_false_iff.mpr hn

private theorem isInf_false_of_isZero (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (h : f.isZero x = true) : f.isInf x = false := by
  by_cases hi : f.isInf x = true
  · exfalso
    unfold Format.isZero at h
    unfold Format.isInf at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h hi
    have he2 : 2 ≤ f.eBits := hf.1
    have hge : 2 ^ 2 ≤ 2 ^ f.eBits :=
      Nat.pow_le_pow_right (by omega : 0 < 2) he2
    have hall : 0 < 2 ^ f.eBits - 1 := by
      have h4 : 2 ^ 2 = 4 := by rfl
      omega
    omega
  · exact Bool.eq_false_iff.mpr hi

private theorem isNaN_false_of_isInf (f : Format) (x : BitVec f.width)
    (h : f.isInf x = true) : f.isNaN x = false := by
  by_cases hn : f.isNaN x = true
  · exfalso
    unfold Format.isInf at h
    unfold Format.isNaN at hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h hn
    exact hn.2 h.2
  · exact Bool.eq_false_iff.mpr hn

private theorem isZero_false_of_isInf (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (h : f.isInf x = true) : f.isZero x = false := by
  by_cases hz : f.isZero x = true
  · exfalso
    unfold Format.isZero at hz
    unfold Format.isInf at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz h
    have he2 : 2 ≤ f.eBits := hf.1
    have hge : 2 ^ 2 ≤ 2 ^ f.eBits :=
      Nat.pow_le_pow_right (by omega : 0 < 2) he2
    have hall : 0 < 2 ^ f.eBits - 1 := by
      have h4 : 2 ^ 2 = 4 := by rfl
      omega
    omega
  · exact Bool.eq_false_iff.mpr hz

private theorem pow_two_intCast_mul_nat_al (w : Nat) (hw : 1 ≤ w) :
    ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
  have h := pow_two_eq_two_mul_pred w hw
  rw [h]
  simp [Int.natCast_mul]

private theorem zeroExtend_toNat_eq_al {w v : Nat} (h : w ≤ v) (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  calc
    x.toNat < 2 ^ w := x.isLt
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h

private theorem toInt_ofNat_small_al {w d : Nat} (hw : 2 ≤ w)
    (hd : d < 2 ^ (w - 1)) :
    (BitVec.ofNat w d).toInt = (d : Int) := by
  rw [BitVec.toInt_ofNat']
  have hpow := pow_two_intCast_mul_nat_al w (by omega : 1 ≤ w)
  have hd' : (d : Int) < ((2 ^ (w - 1) : Nat) : Int) := by
    exact_mod_cast hd
  have hd0 : (0 : Int) ≤ d := by exact_mod_cast Nat.zero_le d
  apply Int.bmod_eq_of_le_mul_two
  · rw [hpow]
    omega
  · rw [hpow]
    omega

private theorem toInt_add_of_range_al {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat_al w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat_al w hw
    rw [hpow]
    omega

private theorem toInt_ofInt_of_range_al {w : Nat} (hw : 1 ≤ w) (x : Int)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x)
    (hhi : x < ((2 ^ (w - 1) : Nat) : Int)) :
    (BitVec.ofInt w x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat_al w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat_al w hw
    rw [hpow]
    omega

private theorem toInt_sub_of_range_al {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt - y.toInt)
    (hhi : x.toInt - y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat_al w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat_al w hw
    rw [hpow]
    omega


/-- Literal branch order of the Chisel step-6 special-value selector. -/
def FMulV4.selectRTL (f : Format) (a b : BitVec f.width)
    (sign : Bool) (_rm : RoundingMode) (finite : BitVec f.width) :
    BitVec f.width :=
  if f.isZero a then
    if f.isInf b || f.isNaN b then FAddV4.qNaN f
    else FAddV4.zero f sign
  else if f.isInf a then
    if f.isZero b || f.isNaN b then FAddV4.qNaN f
    else FAddV4.inf f sign
  else if f.isNaN a then
    FAddV4.qNaN f
  else if f.isZero b then
    FAddV4.zero f sign
  else if f.isInf b then
    FAddV4.inf f sign
  else if f.isNaN b then
    FAddV4.qNaN f
  else finite

theorem FMulV4.select_eq_RTL (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (sign : Bool) (rm : RoundingMode)
    (finite : BitVec f.width) :
    FMulV4.select f a b sign rm finite =
      FMulV4.selectRTL f a b sign rm finite := by
  unfold FMulV4.select FMulV4.selectRTL
  by_cases hza : f.isZero a = true
  · have hia := isInf_false_of_isZero f hf a hza
    have hna := isNaN_false_of_isZero f a hza
    by_cases hnb : f.isNaN b = true
    · have hzb := isZero_false_of_isNaN f b hnb
      have hib := isInf_false_of_isNaN f b hnb
      simp [hza, hia, hna, hnb, hzb, hib]
    · have hnbf := Bool.eq_false_iff.mpr hnb
      by_cases hib : f.isInf b = true
      · have hzb := isZero_false_of_isInf f hf b hib
        simp [hza, hia, hna, hnbf, hib, hzb]
      · have hibf := Bool.eq_false_iff.mpr hib
        simp [hza, hia, hna, hnbf, hibf]
  · by_cases hia : f.isInf a = true
    · have hna := isNaN_false_of_isInf f a hia
      by_cases hzb : f.isZero b = true
      · have hnb := isNaN_false_of_isZero f b hzb
        have hib := isInf_false_of_isZero f hf b hzb
        simp [hza, hia, hna, hzb, hnb, hib]
      · have hzbf := Bool.eq_false_iff.mpr hzb
        by_cases hnb : f.isNaN b = true
        · have hib := isInf_false_of_isNaN f b hnb
          simp [hza, hia, hna, hzbf, hnb, hib]
        · have hnbf := Bool.eq_false_iff.mpr hnb
          simp [hza, hia, hna, hzbf, hnbf]
    · by_cases hna : f.isNaN a = true
      · simp [hza, hia, hna]
      · by_cases hnb : f.isNaN b = true
        · have hzb := isZero_false_of_isNaN f b hnb
          have hib := isInf_false_of_isNaN f b hnb
          simp [hza, hia, hna, hnb, hzb, hib]
        · have hnbf := Bool.eq_false_iff.mpr hnb
          by_cases hzb : f.isZero b = true
          · have hib := isInf_false_of_isZero f hf b hzb
            simp [hza, hia, hna, hnbf, hzb, hib]
          · have hzbf := Bool.eq_false_iff.mpr hzb
            by_cases hib : f.isInf b = true
            · simp [hza, hia, hna, hnbf, hzbf, hib]
            · have hibf := Bool.eq_false_iff.mpr hib
              simp [hza, hia, hna, hnbf, hzbf, hibf]

private theorem isSNaN_false_of_isNaN_false (f : Format) (x : BitVec f.width)
    (h : f.isNaN x = false) : f.isSNaN x = false := by
  unfold Format.isSNaN
  simp [h]

private theorem isSNaN_true_imp_isNaN (f : Format) (x : BitVec f.width)
    (h : f.isSNaN x = true) : f.isNaN x = true := by
  unfold Format.isSNaN at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- Literal branch assignment of `invalid` in FMulV4–V8 step 6. -/
def FMulV4.invalidRTL (f : Format) (a b : BitVec f.width) : Bool :=
  if f.isZero a then
    f.isInf b || f.isSNaN b
  else if f.isInf a then
    f.isZero b || f.isSNaN b
  else if f.isNaN a then
    f.isSNaN a || f.isSNaN b
  else if f.isZero b then
    false
  else if f.isInf b then
    false
  else if f.isNaN b then
    f.isSNaN b
  else false

/-- Boolean formula used by the executable V4–V8 flag models. -/
def FMulV4.invalidSimple (f : Format) (a b : BitVec f.width) : Bool :=
  (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)

theorem FMulV4.invalidRTL_eq_simple (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    FMulV4.invalidRTL f a b = FMulV4.invalidSimple f a b := by
  unfold FMulV4.invalidRTL FMulV4.invalidSimple
  by_cases hza : f.isZero a = true
  · have hia := isInf_false_of_isZero f hf a hza
    have hna := isNaN_false_of_isZero f a hza
    have hsna := isSNaN_false_of_isNaN_false f a hna
    simp [hza, hia, hna, hsna, Bool.or_comm]
  · by_cases hia : f.isInf a = true
    · have hna := isNaN_false_of_isInf f a hia
      have hzaf := Bool.eq_false_iff.mpr hza
      have hsna := isSNaN_false_of_isNaN_false f a hna
      simp [hzaf, hia, hna, hsna, Bool.or_comm]
    · have hzaf := Bool.eq_false_iff.mpr hza
      have hiaf := Bool.eq_false_iff.mpr hia
      by_cases hna : f.isNaN a = true
      · simp [hzaf, hiaf, hna]
      · have hnaf := Bool.eq_false_iff.mpr hna
        have hsna := isSNaN_false_of_isNaN_false f a hnaf
        by_cases hnb : f.isNaN b = true
        · have hzb := isZero_false_of_isNaN f b hnb
          have hib := isInf_false_of_isNaN f b hnb
          simp [hzaf, hiaf, hnaf, hsna, hnb, hzb, hib]
        · have hnbf := Bool.eq_false_iff.mpr hnb
          have hsnbf := isSNaN_false_of_isNaN_false f b hnbf
          by_cases hzb : f.isZero b = true
          · have hib := isInf_false_of_isZero f hf b hzb
            simp [hzaf, hiaf, hnaf, hsna, hnbf, hsnbf, hzb, hib]
          · have hzbf := Bool.eq_false_iff.mpr hzb
            by_cases hib : f.isInf b = true
            · simp [hzaf, hiaf, hnaf, hsna, hnbf, hsnbf, hzbf, hib]
            · have hibf := Bool.eq_false_iff.mpr hib
              simp [hzaf, hiaf, hnaf, hsna, hnbf, hsnbf, hzbf, hibf]

/-- The shared `resManOf` helper is exactly the explicit slice selection in
the FMulV3–V8 RTL step 3. -/
theorem FMulV2.resManOf_eq_RTL (f : Format)
    (mul : BitVec (2 * f.mBits + 2)) :
    FMulV2.resManOf f mul =
      if mul.getLsbD (2 * f.mBits + 1) then
        mul.extractLsb' (f.mBits + 1) f.mBits
      else
        mul.extractLsb' f.mBits f.mBits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hc : mul.getLsbD (2 * f.mBits + 1) = true
  · simp only [FMulV2.resManOf, FMulV1.resMan, FMulV1.mulAdj, hc,
      if_true, BitVec.getLsbD_extractLsb']
    have h1 : i < f.mBits := hi
    have h2 : f.mBits + i < 2 * f.mBits + 1 := by omega
    have h3 : 1 + (f.mBits + i) = f.mBits + 1 + i := by omega
    simp [h1, h2, h3]
  · have hcf : mul.getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [FMulV2.resManOf, FMulV1.resMan, FMulV1.mulAdj, hcf,
      Bool.false_eq_true, if_false, BitVec.getLsbD_extractLsb']
    have h1 : i < f.mBits := hi
    have h2 : f.mBits + i < 2 * f.mBits + 1 := by omega
    have h3 : 0 + (f.mBits + i) = f.mBits + i := by omega
    simp [h1, h2, h3]

/-- The shared sticky-bit helper is exactly the OR of the RTL slice below the
round bit (with the degenerate zero-bit slice for `mBits = 1`). -/
theorem FMulV2.stickyBitOf_eq_RTL (f : Format)
    (mul : BitVec (2 * f.mBits + 2)) :
    FMulV2.stickyBitOf f mul =
      decide ((if mul.getLsbD (2 * f.mBits + 1) then
          (mul.extractLsb' 0 f.mBits).toNat
        else (mul.extractLsb' 0 (f.mBits - 1)).toNat) ≠ 0) := by
  unfold FMulV2.stickyBitOf
  by_cases hc : mul.getLsbD (2 * f.mBits + 1) = true
  · simp only [hc, if_true, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  · have hcf : mul.getLsbD (2 * f.mBits + 1) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, if_false, BitVec.extractLsb'_toNat,
      Nat.shiftRight_zero]


private theorem bias_add_one_eq_pow_al (f : Format) :
    (2 ^ (f.eBits - 1) : Nat) = f.bias + 1 := by
  unfold Format.bias
  have h := Nat.one_le_two_pow (n := f.eBits - 1)
  omega

private theorem pow_eBits_eq_two_bias_add_two_al (f : Format) (hf : f.Valid) :
    2 ^ f.eBits = 2 * f.bias + 2 := by
  have he2 : 2 ≤ f.eBits := hf.1
  have h := pow_two_eq_two_mul_pred f.eBits (by omega : 1 ≤ f.eBits)
  rw [h]
  have hb := bias_add_one_eq_pow_al f
  omega

private theorem bias_ge_three_of_hmb (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) : 3 ≤ f.bias := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hm1 : 1 ≤ f.mBits := hf.2
  have hbpow := bias_add_one_eq_pow_al f
  by_cases heq : f.eBits = 2
  · have hpow2 : 2 ^ (f.eBits - 1) = 2 := by
      rw [heq]
    omega
  · have he3 : 3 ≤ f.eBits := by omega
    have hsub : 2 ≤ f.eBits - 1 := by omega
    have hge : 2 ^ 2 ≤ 2 ^ (f.eBits - 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hsub
    have h4 : 2 ^ 2 = 4 := by rfl
    omega

private theorem expActual_toInt_zero_al (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (he : e.toNat = 0) :
    (f.expActual e).toInt = -(f.bias : Int) := by
  have he0 : e = 0 := BitVec.eq_of_toNat_eq (by simpa using he)
  unfold Format.expActual
  rw [he0]
  have hw2 : 2 ≤ f.eBits := hf.1
  have hw1 : 1 ≤ f.eBits := by omega
  have hbpow := bias_add_one_eq_pow_al f
  have hhalf : ((2 ^ (f.eBits - 1) : Nat) : Int) =
      (f.bias : Int) + 1 := by exact_mod_cast hbpow
  have hy : (BitVec.ofNat f.eBits f.bias).toInt = (f.bias : Int) := by
    apply toInt_ofNat_small_al hw2
    omega
  have hx : (0 : BitVec f.eBits).toInt = 0 := BitVec.toInt_zero
  have hlo : -((2 ^ (f.eBits - 1) : Nat) : Int) ≤
      (0 : BitVec f.eBits).toInt - (BitVec.ofNat f.eBits f.bias).toInt := by
    rw [hx, hy, hhalf]
    omega
  have hhi : (0 : BitVec f.eBits).toInt - (BitVec.ofNat f.eBits f.bias).toInt <
      ((2 ^ (f.eBits - 1) : Nat) : Int) := by
    rw [hx, hy, hhalf]
    omega
  rw [toInt_sub_of_range_al hw1 _ _ hlo hhi, hx, hy]
  omega

private theorem expActual_toInt_allOnes_al (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (he : e.toNat = 2 ^ f.eBits - 1) :
    (f.expActual e).toInt = -(f.bias : Int) - 1 := by
  have heq : e = BitVec.allOnes f.eBits := by
    apply BitVec.eq_of_toNat_eq
    rw [he, BitVec.toNat_allOnes]
  unfold Format.expActual
  rw [heq]
  have hw2 : 2 ≤ f.eBits := hf.1
  have hw1 : 1 ≤ f.eBits := by omega
  have hbpow := bias_add_one_eq_pow_al f
  have hhalf : ((2 ^ (f.eBits - 1) : Nat) : Int) =
      (f.bias : Int) + 1 := by exact_mod_cast hbpow
  have hx : (BitVec.allOnes f.eBits).toInt = (-1 : Int) := by
    rw [BitVec.toInt_allOnes]
    simp [show 0 < f.eBits by omega]
  have hy : (BitVec.ofNat f.eBits f.bias).toInt = (f.bias : Int) := by
    apply toInt_ofNat_small_al hw2
    omega
  have hlo : -((2 ^ (f.eBits - 1) : Nat) : Int) ≤
      (BitVec.allOnes f.eBits).toInt -
        (BitVec.ofNat f.eBits f.bias).toInt := by
    rw [hx, hy, hhalf]
    omega
  have hhi : (BitVec.allOnes f.eBits).toInt -
        (BitVec.ofNat f.eBits f.bias).toInt <
      ((2 ^ (f.eBits - 1) : Nat) : Int) := by
    rw [hx, hy, hhalf]
    omega
  rw [toInt_sub_of_range_al hw1 _ _ hlo hhi, hx, hy]
  omega

private theorem expActual_toInt_bounds_al (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) :
    -(f.bias : Int) - 1 ≤ (f.expActual e).toInt ∧
      (f.expActual e).toInt ≤ (f.bias : Int) := by
  by_cases hz : e.toNat = 0
  · rw [expActual_toInt_zero_al f hf e hz]
    have hb0 : (0 : Int) ≤ (f.bias : Int) := by exact_mod_cast Nat.zero_le f.bias
    omega
  · by_cases hall : e.toNat = 2 ^ f.eBits - 1
    · rw [expActual_toInt_allOnes_al f hf e hall]
      have hb0 : (0 : Int) ≤ (f.bias : Int) := by
        exact_mod_cast Nat.zero_le f.bias
      omega
    · have hge : 1 ≤ e.toNat := by omega
      have hle : e.toNat ≤ 2 ^ f.eBits - 2 := by omega
      rw [expActual_toInt f hf e hge hle]
      have hpowE := pow_eBits_eq_two_bias_add_two_al f hf
      have hn : (e.toNat : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
        exact_mod_cast hle
      have hpowI : ((2 ^ f.eBits : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by exact_mod_cast hpowE
      have hsub : ((2 ^ f.eBits - 2 : Nat) : Int) =
          2 * (f.bias : Int) := by
        have hge2 : 2 ≤ 2 ^ f.eBits := by
          have := pow_two_ge_two f.eBits hf.1
          omega
        have h := Int.ofNat_sub (m := 2) (n := 2 ^ f.eBits)
          (by omega : 2 ≤ 2 ^ f.eBits)
        rw [h, hpowI]
        omega
      omega

private theorem expActualOf_toInt_bounds_any (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (e : BitVec f.eBits) (m : BitVec f.mBits) :
    2 - 2 * (f.bias : Int) ≤ (FMulV3.expActualOf f e m).toInt ∧
      (FMulV3.expActualOf f e m).toInt ≤ (f.bias : Int) := by
  have hb3 := bias_ge_three_of_hmb f hf hmb
  have hb3I : (3 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb3
  by_cases hsub : FMulV3.isSubnormalField f e m = true
  · rw [FMulV3.expActualOf_toInt_subnormal f hf hmb e m hsub]
    have hmne : m.toNat ≠ 0 := by
      simp [FMulV3.isSubnormalField, decide_eq_true_eq] at hsub
      exact hsub.2
    have hspec : FMulV3.specIsSubnormal f e m = true := by
      simpa [FMulV3.isSubnormalField, FMulV3.specIsSubnormal] using hsub
    unfold FMulV3.normExp
    simp only [hspec, if_true]
    have hshle : f.mBits - Nat.log2 m.toNat ≤ f.mBits := by omega
    have hshleI : ((f.mBits - Nat.log2 m.toNat : Nat) : Int) ≤ (f.mBits : Int) := by
      exact_mod_cast hshle
    have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
    have heMin : f.eMin = 1 - (f.bias : Int) := rfl
    rw [heMin]
    constructor <;> omega
  · have hnot : FMulV3.isSubnormalField f e m = false :=
      Bool.eq_false_iff.mpr hsub
    unfold FMulV3.expActualOf
    simp only [hnot, Bool.false_eq_true, if_false]
    have hsign : (BitVec.signExtend (f.eBits + 1)
        (FMulV3.expUnbiasedOf f e m)).toInt =
        (FMulV3.expUnbiasedOf f e m).toInt := by
      have he1 : 1 ≤ f.eBits := by have := hf.1; omega
      exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) (by omega)
        (FMulV3.expUnbiasedOf f e m)
    rw [hsign]
    unfold FMulV3.expUnbiasedOf
    simp only [hnot, Bool.false_eq_true, if_false]
    have hb := expActual_toInt_bounds_al f hf e
    constructor <;> omega

private theorem expMulOf_toInt_any (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (x y : BitVec (f.eBits + 1))
    (hxlo : 2 - 2 * (f.bias : Int) ≤ x.toInt)
    (hxhi : x.toInt ≤ (f.bias : Int))
    (hylo : 2 - 2 * (f.bias : Int) ≤ y.toInt)
    (hyhi : y.toInt ≤ (f.bias : Int)) :
    (FMulV3.expMulOf f x y).toInt = x.toInt + y.toInt := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hpowE := pow_eBits_eq_two_bias_add_two_al f hf
  have hpow1 : 2 ^ (f.eBits + 1) = 4 * f.bias + 4 := by
    rw [Nat.pow_succ, hpowE]
    omega
  have hpow1I : ((2 ^ (f.eBits + 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by exact_mod_cast hpow1
  let X := BitVec.signExtend (f.eBits + 2) x
  let Y := BitVec.signExtend (f.eBits + 2) y
  have hX : X.toInt = x.toInt := by
    dsimp [X]
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) x
  have hY : Y.toInt = y.toInt := by
    dsimp [Y]
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) y
  have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega]
    exact hpow1I
  have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤ X.toInt + Y.toInt := by
    rw [hX, hY, hpowW]
    have hb0 : (0 : Int) ≤ (f.bias : Int) := by exact_mod_cast Nat.zero_le f.bias
    omega
  have hhi : X.toInt + Y.toInt <
      ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
    rw [hX, hY, hpowW]
    have hb0 : (0 : Int) ≤ (f.bias : Int) := by exact_mod_cast Nat.zero_le f.bias
    omega
  unfold FMulV3.expMulOf
  change (X + Y).toInt = x.toInt + y.toInt
  rw [toInt_add_of_range_al (w := f.eBits + 2) (by omega) X Y hlo hhi, hX, hY]


private theorem ofNat_one_toInt_al (w : Nat) (hw : 2 ≤ w) :
    (BitVec.ofNat w 1).toInt = 1 := by
  apply toInt_ofNat_small_al hw
  have hne : w - 1 ≠ 0 := by omega
  exact Nat.one_lt_two_pow hne


private theorem expActualOf_toInt_le_neg_bias_of_not_finiteB
    (f : Format) (hf : f.Valid) (hmb : f.mBits < f.bias)
    (x : BitVec f.width) (hx : f.isFiniteNonzeroB x = false) :
    (FMulV3.expActualOf f (f.expField x) (f.manField x)).toInt ≤
      -(f.bias : Int) := by
  have hnotSub : ∀ (e : BitVec f.eBits) (m : BitVec f.mBits),
      (e.toNat = 0 ∧ m.toNat = 0) ∨
      (e.toNat = 2 ^ f.eBits - 1 ∧ (m.toNat = 0 ∨ m.toNat ≠ 0)) →
      FMulV3.isSubnormalField f e m = false := by
    intro e m h
    rcases h with hz | hi
    · unfold FMulV3.isSubnormalField
      simp [hz.2]
    · unfold FMulV3.isSubnormalField
      have hpos : 2 ^ f.eBits - 1 ≠ 0 := by
        have hge : 4 ≤ 2 ^ f.eBits := by
          have h := Nat.pow_le_pow_right (by omega : 0 < 2) hf.1
          have h4 : 2 ^ 2 = 4 := by rfl
          omega
        omega
      simp [hpos, hi.1]
  have hsign : ∀ (e : BitVec f.eBits) (m : BitVec f.mBits),
      (BitVec.signExtend (f.eBits + 1)
        (FMulV3.expUnbiasedOf f e m)).toInt =
        (FMulV3.expUnbiasedOf f e m).toInt := by
    intro e m
    have he1 : 1 ≤ f.eBits := by have := hf.1; omega
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) (by omega) _
  have hzero_case : f.isZero x = true →
      (FMulV3.expActualOf f (f.expField x) (f.manField x)).toInt ≤
        -(f.bias : Int) := by
    intro hz
    unfold Format.isZero at hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    have hsubfalse : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false := by
      unfold FMulV3.isSubnormalField
      simp [hz.2]
    unfold FMulV3.expActualOf
    simp only [hsubfalse, Bool.false_eq_true, if_false]
    rw [hsign (f.expField x) (f.manField x)]
    unfold FMulV3.expUnbiasedOf
    simp only [hsubfalse, Bool.false_eq_true, if_false]
    rw [expActual_toInt_zero_al f hf (f.expField x) hz.1]
    exact Int.le_refl _
  have hspecial_case : (f.isInf x = true ∨ f.isNaN x = true) →
      (FMulV3.expActualOf f (f.expField x) (f.manField x)).toInt ≤
        -(f.bias : Int) := by
    rintro (hi | hn)
    · unfold Format.isInf at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have hsubfalse : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false := by
        unfold FMulV3.isSubnormalField
        have hpos : 2 ^ f.eBits - 1 ≠ 0 := by
          have hge : 4 ≤ 2 ^ f.eBits := by
            have h := Nat.pow_le_pow_right (by omega : 0 < 2) hf.1
            have h4 : 2 ^ 2 = 4 := by rfl
            omega
          omega
        simp [hpos, hi.1]
      unfold FMulV3.expActualOf
      simp only [hsubfalse, Bool.false_eq_true, if_false]
      rw [hsign (f.expField x) (f.manField x)]
      unfold FMulV3.expUnbiasedOf
      simp only [hsubfalse, Bool.false_eq_true, if_false]
      rw [expActual_toInt_allOnes_al f hf (f.expField x) hi.1]
      omega
    · unfold Format.isNaN at hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
      have hsubfalse : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false := by
        unfold FMulV3.isSubnormalField
        have hpos : 2 ^ f.eBits - 1 ≠ 0 := by
          have hge : 4 ≤ 2 ^ f.eBits := by
            have h := Nat.pow_le_pow_right (by omega : 0 < 2) hf.1
            have h4 : 2 ^ 2 = 4 := by rfl
            omega
          omega
        simp [hpos, hn.1]
      unfold FMulV3.expActualOf
      simp only [hsubfalse, Bool.false_eq_true, if_false]
      rw [hsign (f.expField x) (f.manField x)]
      unfold FMulV3.expUnbiasedOf
      simp only [hsubfalse, Bool.false_eq_true, if_false]
      rw [expActual_toInt_allOnes_al f hf (f.expField x) hn.1]
      omega
  by_cases hz : f.isZero x = true
  · exact hzero_case hz
  · by_cases hi : f.isInf x = true
    · exact hspecial_case (Or.inl hi)
    · by_cases hn : f.isNaN x = true
      · exact hspecial_case (Or.inr hn)
      · exfalso
        have htrue : f.isFiniteNonzeroB x = true := by
          unfold Format.isFiniteNonzeroB
          simp [hz, hi, hn]
        rw [htrue] at hx
        cases hx

private theorem FMulV4.finiteOf_expAfterPlus_le_two
    (f : Format) (hf : f.Valid) (hmb : f.mBits < f.bias)
    (sign : Bool) (expA expB : BitVec f.eBits)
    (manA manB : BitVec f.mBits) (rm : RoundingMode)
    (hone : (FMulV3.expActualOf f expA manA).toInt ≤ -(f.bias : Int) ∨
      (FMulV3.expActualOf f expB manB).toInt ≤ -(f.bias : Int)) :
    (FMulV4.finiteOf f sign expA expB manA manB rm).expAfterPlus.toInt ≤ 2 := by
  let EA := FMulV3.expActualOf f expA manA
  let EB := FMulV3.expActualOf f expB manB
  let manAActual := FMulV3.manActualOf f expA manA
  let manBActual := FMulV3.manActualOf f expB manB
  let mul := FMulV3.mulOf f manAActual manBActual
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let resMan3 := FMulV2.resManOf f mul
  let roundBit3 := FMulV2.roundBitOf f mul
  let stickyBit3 := FMulV2.stickyBitOf f mul
  let expMul := FMulV3.expMulOf f EA EB
  let expMulAdj := FMulV3.expMulAdjOf f carry expMul
  let outputSubnormal := FMulV3.outputSubnormalOf f expMulAdj
  let resMan4 :=
    if outputSubnormal then FMulV3.resManAfterShiftOf f expMulAdj resMan3 else resMan3
  let roundBit4 :=
    if outputSubnormal then FMulV3.roundBitAfterShiftOf f expMulAdj resMan3 else roundBit3
  let stickyBit4 :=
    if outputSubnormal then
      FMulV3.stickyBitAfterShiftOf f roundBit3 stickyBit3 expMulAdj resMan3
    else stickyBit3
  let expAfterShift := FMulV3.expAfterShiftOf f outputSubnormal expMulAdj
  let increment := FAddV2.roundingLogic rm sign roundBit4 stickyBit4
    (resMan4.getLsbD 0)
  let resManAfterPlus := FMulV2.mantAfterPlus f resMan4 increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expAfterPlus := FMulV3.expAfterCarryOf f expAfterShift carryAfterPlus
  change expAfterPlus.toInt ≤ 2
  have he2 : 2 ≤ f.eBits := hf.1
  have hpowE := pow_eBits_eq_two_bias_add_two_al f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpowE
  have hEAb := expActualOf_toInt_bounds_any f hf hmb expA manA
  have hEBb := expActualOf_toInt_bounds_any f hf hmb expB manB
  have hEAlo : 2 - 2 * (f.bias : Int) ≤ EA.toInt := hEAb.1
  have hEAhi : EA.toInt ≤ (f.bias : Int) := hEAb.2
  have hEBlo : 2 - 2 * (f.bias : Int) ≤ EB.toInt := hEBb.1
  have hEBhi : EB.toInt ≤ (f.bias : Int) := hEBb.2
  have hone' : EA.toInt ≤ -(f.bias : Int) ∨ EB.toInt ≤ -(f.bias : Int) := hone
  have hExpMulEq : expMul.toInt = EA.toInt + EB.toInt :=
    expMulOf_toInt_any f hf hmb EA EB hEAlo hEAhi hEBlo hEBhi
  have hExpMulLe : expMul.toInt ≤ 0 := by
    rw [hExpMulEq]
    rcases hone' with h | h <;> omega
  have hExpMulLo : 4 - 4 * (f.bias : Int) ≤ expMul.toInt := by
    rw [hExpMulEq]
    omega
  have hExpMulHi : expMul.toInt ≤ 2 * (f.bias : Int) := by
    rw [hExpMulEq]
    omega
  have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
      4 * (f.bias : Int) + 4 := by
    rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, Nat.pow_succ, hpowE]
    omega
  have hOneW : (BitVec.ofNat (f.eBits + 2) 1).toInt = 1 :=
    ofNat_one_toInt_al (f.eBits + 2) (by omega)
  have hExpMulAdjInt : expMulAdj.toInt =
      expMul.toInt + (if carry then (1 : Int) else 0) := by
    dsimp [expMulAdj]
    unfold FMulV3.expMulAdjOf
    by_cases hc : carry = true
    · simp only [hc, if_true]
      have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
          expMul.toInt + (BitVec.ofNat (f.eBits + 2) 1).toInt := by
        rw [hOneW, hpowW]
        omega
      have hhi : expMul.toInt + (BitVec.ofNat (f.eBits + 2) 1).toInt <
          ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
        rw [hOneW, hpowW]
        omega
      rw [toInt_add_of_range_al (w := f.eBits + 2) (by omega) _ _ hlo hhi, hOneW]
    · have hcf : carry = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, if_false]
      simp [hcf]
  have hExpMulAdjLe : expMulAdj.toInt ≤ 1 := by
    rw [hExpMulAdjInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  have hExpMulAdjLo : 4 - 4 * (f.bias : Int) ≤ expMulAdj.toInt := by
    rw [hExpMulAdjInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  have hExpAfterBounds :
      -(f.bias : Int) ≤ expAfterShift.toInt ∧ expAfterShift.toInt ≤ 1 := by
    dsimp [expAfterShift, outputSubnormal]
    unfold FMulV3.expAfterShiftOf
    by_cases hos : FMulV3.outputSubnormalOf f expMulAdj = true
    · simp only [hos, if_true]
      have hw1 : 1 ≤ f.eBits + 1 := by omega
      have hhalf : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        exact hpowI
      have htoInt : (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt =
          -(f.bias : Int) := by
        apply toInt_ofInt_of_range_al (w := f.eBits + 1) hw1
        · rw [hhalf]; omega
        · rw [hhalf]; omega
      rw [htoInt]
      constructor <;> omega
    · have hosf : FMulV3.outputSubnormalOf f expMulAdj = false :=
        Bool.eq_false_iff.mpr hos
      simp only [hosf, Bool.false_eq_true, if_false]
      have hge : 1 - (f.bias : Int) ≤ expMulAdj.toInt := by
        have hfalse : FMulV3.outputSubnormalOf f expMulAdj = false := hosf
        unfold FMulV3.outputSubnormalOf at hfalse
        simp only [decide_eq_false_iff_not] at hfalse
        have hEmin : f.eMin = 1 - (f.bias : Int) := rfl
        rw [hEmin] at hfalse
        omega
      have hhalf : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        exact hpowI
      have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤ expMulAdj.toInt := by
        rw [hhalf]; omega
      have hhi : expMulAdj.toInt < ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
        rw [hhalf]; omega
      rw [toInt_setWidth_eq (by omega : 1 ≤ f.eBits + 1)
        (by omega : f.eBits + 1 ≤ f.eBits + 2) expMulAdj hlo hhi]
      constructor <;> omega
  have hOneSmall : (BitVec.ofNat (f.eBits + 1) 1).toInt = 1 :=
    ofNat_one_toInt_al (f.eBits + 1) (by omega)
  have hhalf1 : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
      2 * (f.bias : Int) + 2 := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega]
    exact hpowI
  change (FMulV3.expAfterCarryOf f expAfterShift carryAfterPlus).toInt ≤ 2
  unfold FMulV3.expAfterCarryOf
  by_cases hc : carryAfterPlus = true
  · simp only [hc, if_true]
    have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
        expAfterShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt := by
      rw [hOneSmall, hhalf1]
      omega
    have hhi : expAfterShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt <
        ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
      rw [hOneSmall, hhalf1]
      omega
    rw [toInt_add_of_range_al (w := f.eBits + 1) (by omega) _ _ hlo hhi, hOneSmall]
    omega
  · have hcf : carryAfterPlus = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, if_false]
    omega

private theorem FMulV5.overflowOf_false_of_not_finite
    (f : Format) (hf : f.Valid) (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (hnotfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false) :
    FMulV5.overflowOf f a b rm = false := by
  unfold FMulV5.overflowOf
  have hb3 := bias_ge_three_of_hmb f hf hmb
  have hcases := Bool.and_eq_false_iff.mp hnotfin
  have hone : (FMulV3.expActualOf f (f.expField a) (f.manField a)).toInt ≤
        -(f.bias : Int) ∨
      (FMulV3.expActualOf f (f.expField b) (f.manField b)).toInt ≤
        -(f.bias : Int) := by
    rcases hcases with ha | hb
    · exact Or.inl (expActualOf_toInt_le_neg_bias_of_not_finiteB f hf hmb a ha)
    · exact Or.inr (expActualOf_toInt_le_neg_bias_of_not_finiteB f hf hmb b hb)
  have hbound := FMulV4.finiteOf_expAfterPlus_le_two f hf hmb
    (FMulV3.specSign f a b) (f.expField a) (f.expField b)
    (f.manField a) (f.manField b) rm hone
  have hnot : ¬ f.eMax <
      (FMulV4.finiteOf f (FMulV3.specSign f a b)
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt := by
    have heMax : f.eMax = (f.bias : Int) := rfl
    rw [heMax]
    have hb3I : (3 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb3
    omega
  simp [hnot]

private theorem expUnbiasedOf_toInt_bounds_any (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias) (e : BitVec f.eBits) (m : BitVec f.mBits) :
    -(f.bias : Int) - 1 ≤ (FMulV3.expUnbiasedOf f e m).toInt ∧
      (FMulV3.expUnbiasedOf f e m).toInt ≤ (f.bias : Int) := by
  unfold FMulV3.expUnbiasedOf
  by_cases hsub : FMulV3.isSubnormalField f e m = true
  · simp only [hsub, if_true]
    rw [show f.eMin = 1 - (f.bias : Int) by rfl]
    have hw1 : 1 ≤ f.eBits := by have := hf.1; omega
    have hbpow := bias_add_one_eq_pow_al f
    have hhalf : ((2 ^ (f.eBits - 1) : Nat) : Int) =
        (f.bias : Int) + 1 := by exact_mod_cast hbpow
    have htoInt : (BitVec.ofInt f.eBits (1 - (f.bias : Int))).toInt =
        1 - (f.bias : Int) := by
      apply toInt_ofInt_of_range_al (w := f.eBits) hw1
      · rw [hhalf]; omega
      · rw [hhalf]; omega
    rw [htoInt]
    constructor <;> omega
  · have hnot : FMulV3.isSubnormalField f e m = false :=
      Bool.eq_false_iff.mpr hsub
    simp only [hnot, Bool.false_eq_true, if_false]
    exact expActual_toInt_bounds_al f hf e

private theorem isFiniteNonzeroB_true_of_isSubnormal (f : Format) (hf : f.Valid)
    (x : BitVec f.width)
    (h : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = true) :
    f.isFiniteNonzeroB x = true := by
  unfold FMulV3.isSubnormalField at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos : 2 ^ f.eBits - 1 ≠ 0 := by
    have hge : 4 ≤ 2 ^ f.eBits := by
      have hle := Nat.pow_le_pow_right (by omega : 0 < 2) hf.1
      have h4 : 2 ^ 2 = 4 := by rfl
      omega
    omega
  have hpos' : (0 : Nat) ≠ 2 ^ f.eBits - 1 := Ne.symm hpos
  unfold Format.isFiniteNonzeroB Format.isZero Format.isInf Format.isNaN
  simp [h.1, h.2, hpos, hpos']

private theorem expUnbiasedOf_toInt_le_neg_bias_of_not_finiteB
    (f : Format) (hf : f.Valid) (hmb : f.mBits < f.bias)
    (x : BitVec f.width) (hx : f.isFiniteNonzeroB x = false) :
    (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)).toInt ≤
      -(f.bias : Int) := by
  have hnotsub : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = false := by
    by_cases hsub : FMulV3.isSubnormalField f (f.expField x) (f.manField x) = true
    · have hfin := isFiniteNonzeroB_true_of_isSubnormal f hf x hsub
      rw [hfin] at hx
      cases hx
    · exact Bool.eq_false_iff.mpr hsub
  have h := expActualOf_toInt_le_neg_bias_of_not_finiteB f hf hmb x hx
  unfold FMulV3.expActualOf at h
  simp only [hnotsub, Bool.false_eq_true, if_false] at h
  have he1 : 1 ≤ f.eBits := by have := hf.1; omega
  have hsign : (BitVec.signExtend (f.eBits + 1)
      (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x))).toInt =
      (FMulV3.expUnbiasedOf f (f.expField x) (f.manField x)).toInt :=
    toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) (by omega) _
  rw [hsign] at h
  exact h

private theorem manLeftShiftOf_le_al (f : Format) (m : BitVec f.mBits) :
    FMulV3.manLeftShiftOf f m ≤ f.mBits := by
  unfold FMulV3.manLeftShiftOf
  by_cases hz : m.toNat = 0
  · simp [hz]
  · simp [hz]

private theorem FMulV6.finiteOf_expAfterPlus_le_two
    (f : Format) (hf : f.Valid) (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (hone : (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt ≤
        -(f.bias : Int) ∨
      (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt ≤
        -(f.bias : Int)) :
    (FMulV6.finiteOf f a b rm).expAfterPlus.toInt ≤ 2 := by
  let uA := FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)
  let uB := FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)
  let hasSub := FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b
  let shift := FMulV6.manLeftShiftOf f a b
  let expMul := FMulV6.expMulOf f a b
  let expAfter := FMulV6.expAdjustedOf f a b
  let mul := FMulV6.mulAdjustedOf f a b
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let expMulAdj :=
    if carry then expAfter + BitVec.ofNat (f.eBits + 2) 1 else expAfter
  let outputSubnormal := FMulV6.outputSubnormalOf f a b
  let expAfterShift := FMulV6.expAfterShiftOf f a b
  let sign := FMulV3.specSign f a b
  let resMan4 := FMulV6.resManAfterShiftOf f a b
  let round4 := FMulV6.roundAfterShiftOf f a b
  let sticky4 := FMulV6.stickyAfterShiftOf f a b
  let increment := FAddV2.roundingLogic rm sign round4 sticky4
    (resMan4.getLsbD 0)
  let resManAfterPlus := FMulV2.mantAfterPlus f resMan4 increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expAfterPlus := FMulV3.expAfterCarryOf f expAfterShift carryAfterPlus
  change expAfterPlus.toInt ≤ 2
  have he2 : 2 ≤ f.eBits := hf.1
  have hb3 := bias_ge_three_of_hmb f hf hmb
  have hb3I : (3 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb3
  have hpowE := pow_eBits_eq_two_bias_add_two_al f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpowE
  have hUb := expUnbiasedOf_toInt_bounds_any f hf hmb (f.expField a) (f.manField a)
  have hVb := expUnbiasedOf_toInt_bounds_any f hf hmb (f.expField b) (f.manField b)
  have hUlo : -(f.bias : Int) - 1 ≤ uA.toInt := hUb.1
  have hUhi : uA.toInt ≤ (f.bias : Int) := hUb.2
  have hVlo : -(f.bias : Int) - 1 ≤ uB.toInt := hVb.1
  have hVhi : uB.toInt ≤ (f.bias : Int) := hVb.2
  -- Step 2: width-eBits+1 exponent sum.
  let U1 := BitVec.signExtend (f.eBits + 1) uA
  let V1 := BitVec.signExtend (f.eBits + 1) uB
  have hU1 : U1.toInt = uA.toInt := by
    dsimp [U1]
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) (by omega) uA
  have hV1 : V1.toInt = uB.toInt := by
    dsimp [V1]
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) (by omega) uB
  have hExpMulDef : expMul = U1 + V1 := by
    dsimp [expMul]
    unfold FMulV6.expMulOf
    rfl
  have hsumLo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
      U1.toInt + V1.toInt := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI, hU1, hV1]
    omega
  have hsumHi : U1.toInt + V1.toInt <
      ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI, hU1, hV1]
    omega
  have hExpMulEq : expMul.toInt = uA.toInt + uB.toInt := by
    rw [hExpMulDef]
    rw [toInt_add_of_range_al (w := f.eBits + 1) (by omega) U1 V1 hsumLo hsumHi,
      hU1, hV1]
  have hone' : uA.toInt ≤ -(f.bias : Int) ∨ uB.toInt ≤ -(f.bias : Int) := hone
  have hExpMulLe : expMul.toInt ≤ 0 := by
    rw [hExpMulEq]
    rcases hone' with h | h <;> omega
  have hExpMulLo : -(f.bias : Int) * 2 - 2 ≤ expMul.toInt := by
    rw [hExpMulEq]
    omega
  -- Step 3: optional subnormal shift and normalization carry.
  have hExpAfterInfo :
      -(f.bias : Int) * 3 - 2 ≤ expAfter.toInt ∧ expAfter.toInt ≤ 0 := by
    dsimp [expAfter]
    unfold FMulV6.expAdjustedOf
    by_cases hs : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true
    · simp only [hs, if_true]
      let S := BitVec.ofNat (f.eBits + 2) shift
      let E := BitVec.signExtend (f.eBits + 2) expMul
      have hE : E.toInt = expMul.toInt := by
        dsimp [E]
        exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
          (by omega : f.eBits + 1 ≤ f.eBits + 2) expMul
      have hshiftLe : shift ≤ f.mBits := by
        dsimp [shift]
        unfold FMulV6.manLeftShiftOf
        split
        · exact manLeftShiftOf_le_al f (f.manField a)
        · exact manLeftShiftOf_le_al f (f.manField b)
      have hshiftLtPow : shift < 2 ^ (f.eBits + 1) := by
        have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
        have hpowW : ((2 ^ (f.eBits + 1) : Nat) : Int) =
            4 * (f.bias : Int) + 4 := by
          rw [Nat.pow_succ, hpowE]; omega
        have hshI : (shift : Int) ≤ (f.mBits : Int) := by exact_mod_cast hshiftLe
        omega
      have hS : S.toInt = (shift : Int) := by
        dsimp [S]
        apply toInt_ofNat_small_al (w := f.eBits + 2) (by omega)
        have hhalfNat : 2 ^ (f.eBits + 2 - 1) = 4 * f.bias + 4 := by
          rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, Nat.pow_succ, hpowE]
          omega
        rw [hhalfNat]
        have hshI' : (shift : Int) ≤ (f.mBits : Int) := by exact_mod_cast hshiftLe
        have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
        omega
      have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
          4 * (f.bias : Int) + 4 := by
        rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, Nat.pow_succ, hpowE]
        omega
      have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
          E.toInt - S.toInt := by
        rw [hE, hS, hpowW]; omega
      have hhi : E.toInt - S.toInt <
          ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
        rw [hE, hS, hpowW]; omega
      rw [toInt_sub_of_range_al (w := f.eBits + 2) (by omega) E S hlo hhi, hE, hS]
      constructor <;> omega
    · have hsf : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false :=
        Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, if_false]
      have hsign : (BitVec.signExtend (f.eBits + 2) expMul).toInt =
          expMul.toInt := by
        exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
          (by omega : f.eBits + 1 ≤ f.eBits + 2) expMul
      rw [hsign]
      constructor <;> omega
  have hExpMulAdjInt : expMulAdj.toInt =
      expAfter.toInt + (if carry then (1 : Int) else 0) := by
    dsimp [expMulAdj]
    by_cases hc : carry = true
    · simp only [hc, if_true]
      have hOneW : (BitVec.ofNat (f.eBits + 2) 1).toInt = 1 :=
        ofNat_one_toInt_al (f.eBits + 2) (by omega)
      have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
          4 * (f.bias : Int) + 4 := by
        rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, Nat.pow_succ, hpowE]
        omega
      have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
          expAfter.toInt + (BitVec.ofNat (f.eBits + 2) 1).toInt := by
        rw [hOneW, hpowW]; omega
      have hhi : expAfter.toInt + (BitVec.ofNat (f.eBits + 2) 1).toInt <
          ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
        rw [hOneW, hpowW]; omega
      rw [toInt_add_of_range_al (w := f.eBits + 2) (by omega) _ _ hlo hhi, hOneW]
    · have hcf : carry = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, if_false]
      simp [hcf]
  have hExpMulAdjLe : expMulAdj.toInt ≤ 1 := by
    rw [hExpMulAdjInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  have hExpMulAdjLo : -(f.bias : Int) * 3 - 2 ≤ expMulAdj.toInt := by
    rw [hExpMulAdjInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  -- Step 4: subnormal shift to width eBits+1.
  have hExpAfterBounds :
      -(f.bias : Int) ≤ expAfterShift.toInt ∧ expAfterShift.toInt ≤ 1 := by
    dsimp [expAfterShift]
    unfold FMulV6.expAfterShiftOf
    unfold FMulV3.expAfterShiftOf
    by_cases hos : FMulV6.outputSubnormalOf f a b = true
    · simp only [hos, if_true]
      have hw1 : 1 ≤ f.eBits + 1 := by omega
      have hpowS : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        exact hpowI
      have htoInt : (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt =
          -(f.bias : Int) := by
        apply toInt_ofInt_of_range_al (w := f.eBits + 1) hw1
        · rw [hpowS]; omega
        · rw [hpowS]; omega
      rw [htoInt]
      constructor <;> omega
    · have hosf : FMulV6.outputSubnormalOf f a b = false :=
        Bool.eq_false_iff.mpr hos
      simp only [hosf, Bool.false_eq_true, if_false]
      have hge : 1 - (f.bias : Int) ≤
          (FMulV6.step3Of f a b).expMulAdj.toInt := by
        have hfalse : FMulV6.outputSubnormalOf f a b = false := hosf
        unfold FMulV6.outputSubnormalOf at hfalse
        simp only [decide_eq_false_iff_not] at hfalse
        have hEmin : f.eMin = 1 - (f.bias : Int) := rfl
        rw [hEmin] at hfalse
        omega
      have hstep : (FMulV6.step3Of f a b).expMulAdj = expMulAdj := by
        dsimp [expMulAdj, carry, mul]
        unfold FMulV6.step3Of
        dsimp only
      rw [hstep]
      have hge' : 1 - (f.bias : Int) ≤ expMulAdj.toInt := by
        rw [← hstep]
        exact hge
      have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
          expMulAdj.toInt := by
        have hpowS : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
            2 * (f.bias : Int) + 2 := by
          rw [show f.eBits + 1 - 1 = f.eBits by omega]
          exact hpowI
        rw [hpowS]; omega
      have hhi : expMulAdj.toInt <
          ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
        have hpowS : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
            2 * (f.bias : Int) + 2 := by
          rw [show f.eBits + 1 - 1 = f.eBits by omega]
          exact hpowI
        rw [hpowS]; omega
      rw [toInt_setWidth_eq (by omega : 1 ≤ f.eBits + 1)
        (by omega : f.eBits + 1 ≤ f.eBits + 2) expMulAdj hlo hhi]
      constructor <;> omega
  -- Step 6: rounding carry.
  have hpowS1 : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
      2 * (f.bias : Int) + 2 := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega]
    exact hpowI
  have hOneS : (BitVec.ofNat (f.eBits + 1) 1).toInt = 1 :=
    ofNat_one_toInt_al (f.eBits + 1) (by omega)
  change (FMulV3.expAfterCarryOf f expAfterShift carryAfterPlus).toInt ≤ 2
  unfold FMulV3.expAfterCarryOf
  by_cases hc : carryAfterPlus = true
  · simp only [hc, if_true]
    have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
        expAfterShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt := by
      rw [hOneS, hpowS1]; omega
    have hhi : expAfterShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt <
        ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
      rw [hOneS, hpowS1]; omega
    rw [toInt_add_of_range_al (w := f.eBits + 1) (by omega) _ _ hlo hhi, hOneS]
    omega
  · have hcf : carryAfterPlus = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, if_false]
    omega

private theorem FMulV7.finiteOf_expAfterPlus_le_two
    (f : Format) (hf : f.Valid) (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (hone : (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt ≤
        -(f.bias : Int) ∨
      (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt ≤
        -(f.bias : Int)) :
    (FMulV7.finiteOf f a b rm).expAfterPlus.toInt ≤ 2 := by
  let uA := FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)
  let uB := FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)
  let hasSub := FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b
  let shift := FMulV6.manLeftShiftOf f a b
  let expMul := FMulV6.expMulOf f a b
  let expAfter := FMulV7.expAfterOf f a b
  let mul := FMulV7.mulLeftShiftedOf f a b
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let expMulAdj :=
    if carry then expAfter + BitVec.ofNat (f.eBits + 2) 1 else expAfter
  let expAfterShift := FMulV7.expAfterShiftOf f a b
  let sign := FMulV3.specSign f a b
  let resMan4 := FMulV7.resManAfterShiftOf f a b
  let round4 := FMulV7.roundAfterShiftOf f a b
  let sticky4 := FMulV7.stickyAfterShiftOf f a b
  let increment := FAddV2.roundingLogic rm sign round4 sticky4
    (resMan4.getLsbD 0)
  let resManAfterPlus := FMulV2.mantAfterPlus f resMan4 increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expAfterPlus := FMulV3.expAfterCarryOf f expAfterShift carryAfterPlus
  change expAfterPlus.toInt ≤ 2
  have he2 : 2 ≤ f.eBits := hf.1
  have hb3 := bias_ge_three_of_hmb f hf hmb
  have hb3I : (3 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb3
  have hpowE := pow_eBits_eq_two_bias_add_two_al f hf
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpowE
  have hUb := expUnbiasedOf_toInt_bounds_any f hf hmb (f.expField a) (f.manField a)
  have hVb := expUnbiasedOf_toInt_bounds_any f hf hmb (f.expField b) (f.manField b)
  have hUlo : -(f.bias : Int) - 1 ≤ uA.toInt := hUb.1
  have hUhi : uA.toInt ≤ (f.bias : Int) := hUb.2
  have hVlo : -(f.bias : Int) - 1 ≤ uB.toInt := hVb.1
  have hVhi : uB.toInt ≤ (f.bias : Int) := hVb.2
  -- Step 2: width-eBits+1 exponent sum.
  let U1 := BitVec.signExtend (f.eBits + 1) uA
  let V1 := BitVec.signExtend (f.eBits + 1) uB
  have hU1 : U1.toInt = uA.toInt := by
    dsimp [U1]
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) (by omega) uA
  have hV1 : V1.toInt = uB.toInt := by
    dsimp [V1]
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) (by omega) uB
  have hExpMulDef : expMul = U1 + V1 := by
    dsimp [expMul]
    unfold FMulV6.expMulOf
    rfl
  have hsumLo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
      U1.toInt + V1.toInt := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI, hU1, hV1]
    omega
  have hsumHi : U1.toInt + V1.toInt <
      ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega, hpowI, hU1, hV1]
    omega
  have hExpMulEq : expMul.toInt = uA.toInt + uB.toInt := by
    rw [hExpMulDef]
    rw [toInt_add_of_range_al (w := f.eBits + 1) (by omega) U1 V1 hsumLo hsumHi,
      hU1, hV1]
  have hone' : uA.toInt ≤ -(f.bias : Int) ∨ uB.toInt ≤ -(f.bias : Int) := hone
  have hExpMulLe : expMul.toInt ≤ 0 := by
    rw [hExpMulEq]
    rcases hone' with h | h <;> omega
  have hExpMulLo : -(f.bias : Int) * 2 - 2 ≤ expMul.toInt := by
    rw [hExpMulEq]
    omega
  -- Step 3: optional subnormal shift and normalization carry.
  have hExpAfterInfo :
      -(f.bias : Int) * 3 - 2 ≤ expAfter.toInt ∧ expAfter.toInt ≤ 0 := by
    dsimp [expAfter]
    unfold FMulV7.expAfterOf
    by_cases hs : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = true
    · simp only [hs, if_true]
      let S := BitVec.ofNat (f.eBits + 2) shift
      let E := BitVec.signExtend (f.eBits + 2) expMul
      have hE : E.toInt = expMul.toInt := by
        dsimp [E]
        exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
          (by omega : f.eBits + 1 ≤ f.eBits + 2) expMul
      have hshiftLe : shift ≤ f.mBits := by
        dsimp [shift]
        unfold FMulV6.manLeftShiftOf
        split
        · exact manLeftShiftOf_le_al f (f.manField a)
        · exact manLeftShiftOf_le_al f (f.manField b)
      have hshiftLtPow : shift < 2 ^ (f.eBits + 1) := by
        have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
        have hpowW : ((2 ^ (f.eBits + 1) : Nat) : Int) =
            4 * (f.bias : Int) + 4 := by
          rw [Nat.pow_succ, hpowE]; omega
        have hshI : (shift : Int) ≤ (f.mBits : Int) := by exact_mod_cast hshiftLe
        omega
      have hS : S.toInt = (shift : Int) := by
        dsimp [S]
        apply toInt_ofNat_small_al (w := f.eBits + 2) (by omega)
        have hhalfNat : 2 ^ (f.eBits + 2 - 1) = 4 * f.bias + 4 := by
          rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, Nat.pow_succ, hpowE]
          omega
        rw [hhalfNat]
        have hshI' : (shift : Int) ≤ (f.mBits : Int) := by exact_mod_cast hshiftLe
        have hmbI : (f.mBits : Int) < (f.bias : Int) := by exact_mod_cast hmb
        omega
      have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
          4 * (f.bias : Int) + 4 := by
        rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, Nat.pow_succ, hpowE]
        omega
      have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
          E.toInt - S.toInt := by
        rw [hE, hS, hpowW]; omega
      have hhi : E.toInt - S.toInt <
          ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
        rw [hE, hS, hpowW]; omega
      rw [toInt_sub_of_range_al (w := f.eBits + 2) (by omega) E S hlo hhi, hE, hS]
      constructor <;> omega
    · have hsf : (FMulV6.isSubnormalA f a || FMulV6.isSubnormalB f b) = false :=
        Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, if_false]
      have hsign : (BitVec.signExtend (f.eBits + 2) expMul).toInt =
          expMul.toInt := by
        exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
          (by omega : f.eBits + 1 ≤ f.eBits + 2) expMul
      rw [hsign]
      constructor <;> omega
  have hExpMulAdjInt : expMulAdj.toInt =
      expAfter.toInt + (if carry then (1 : Int) else 0) := by
    dsimp [expMulAdj]
    by_cases hc : carry = true
    · simp only [hc, if_true]
      have hOneW : (BitVec.ofNat (f.eBits + 2) 1).toInt = 1 :=
        ofNat_one_toInt_al (f.eBits + 2) (by omega)
      have hpowW : ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) =
          4 * (f.bias : Int) + 4 := by
        rw [show f.eBits + 2 - 1 = f.eBits + 1 by omega, Nat.pow_succ, hpowE]
        omega
      have hlo : -((2 ^ (f.eBits + 2 - 1) : Nat) : Int) ≤
          expAfter.toInt + (BitVec.ofNat (f.eBits + 2) 1).toInt := by
        rw [hOneW, hpowW]; omega
      have hhi : expAfter.toInt + (BitVec.ofNat (f.eBits + 2) 1).toInt <
          ((2 ^ (f.eBits + 2 - 1) : Nat) : Int) := by
        rw [hOneW, hpowW]; omega
      rw [toInt_add_of_range_al (w := f.eBits + 2) (by omega) _ _ hlo hhi, hOneW]
    · have hcf : carry = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, if_false]
      simp [hcf]
  have hExpMulAdjLe : expMulAdj.toInt ≤ 1 := by
    rw [hExpMulAdjInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  have hExpMulAdjLo : -(f.bias : Int) * 3 - 2 ≤ expMulAdj.toInt := by
    rw [hExpMulAdjInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  -- V7 computes the subnormal decision from the pre-carry exponent, but
  -- under the special-input bound it is equivalent to testing the normalized
  -- exponent against eMin.
  have hstepExp : (FMulV7.step3Of f a b).expMulAdj = expMulAdj := by
    dsimp [expMulAdj, carry, mul]
    unfold FMulV7.step3Of
    dsimp only
  have hOutEq : (FMulV7.step3Of f a b).outputSubnormal =
      decide ((FMulV7.step3Of f a b).expMulAdj.toInt < f.eMin) := by
    have houtDef : (FMulV7.step3Of f a b).outputSubnormal =
        if carry then decide (expAfter.toInt < -(f.bias : Int))
        else decide (expAfter.toInt < 1 - (f.bias : Int)) := by
      dsimp [carry, expAfter, mul]
      unfold FMulV7.step3Of
      dsimp only
    rw [houtDef, hstepExp, hExpMulAdjInt]
    rw [show f.eMin = 1 - (f.bias : Int) by rfl]
    by_cases hc : carry = true
    · simp only [hc, if_true]
      by_cases hlt : expAfter.toInt < -(f.bias : Int)
      · have hlt2 : expAfter.toInt + (1 : Int) < 1 - (f.bias : Int) := by omega
        simp [hlt, hlt2]
      · have hlt2 : ¬ expAfter.toInt + (1 : Int) < 1 - (f.bias : Int) := by omega
        simp [hlt, hlt2]
    · have hcf : carry = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, if_false]
      by_cases hlt : expAfter.toInt < 1 - (f.bias : Int)
      · have hlt2 : expAfter.toInt + (0 : Int) < 1 - (f.bias : Int) := by omega
        simp [hlt, hlt2]
      · have hlt2 : ¬ expAfter.toInt + (0 : Int) < 1 - (f.bias : Int) := by omega
        simp [hlt, hlt2]
  have hExpAfterBounds :
      -(f.bias : Int) ≤ expAfterShift.toInt ∧ expAfterShift.toInt ≤ 1 := by
    dsimp [expAfterShift]
    unfold FMulV7.expAfterShiftOf
    by_cases hos : (FMulV7.step3Of f a b).outputSubnormal = true
    · simp only [hos, if_true]
      have hw1 : 1 ≤ f.eBits + 1 := by omega
      have hpowS : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        exact hpowI
      have htoInt : (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt =
          -(f.bias : Int) := by
        apply toInt_ofInt_of_range_al (w := f.eBits + 1) hw1
        · rw [hpowS]; omega
        · rw [hpowS]; omega
      rw [htoInt]
      constructor <;> omega
    · have hosf : (FMulV7.step3Of f a b).outputSubnormal = false :=
        Bool.eq_false_iff.mpr hos
      simp only [hosf, Bool.false_eq_true, if_false]
      have hdecF : decide ((FMulV7.step3Of f a b).expMulAdj.toInt < f.eMin) = false := by
        rw [← hOutEq]
        exact hosf
      simp only [decide_eq_false_iff_not] at hdecF
      have hEmin : f.eMin = 1 - (f.bias : Int) := rfl
      rw [hEmin] at hdecF
      have hgeS : 1 - (f.bias : Int) ≤
          (FMulV7.step3Of f a b).expMulAdj.toInt := by omega
      have hge : 1 - (f.bias : Int) ≤ expMulAdj.toInt := by
        rw [← hstepExp]
        exact hgeS
      have hle : expMulAdj.toInt ≤ 1 := hExpMulAdjLe
      rw [hstepExp]
      have hpowS : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
          2 * (f.bias : Int) + 2 := by
        rw [show f.eBits + 1 - 1 = f.eBits by omega]
        exact hpowI
      have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤ expMulAdj.toInt := by
        rw [hpowS]; omega
      have hhi : expMulAdj.toInt < ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
        rw [hpowS]; omega
      rw [toInt_setWidth_eq (by omega : 1 ≤ f.eBits + 1)
        (by omega : f.eBits + 1 ≤ f.eBits + 2) expMulAdj hlo hhi]
      constructor <;> omega
  -- Step 6: rounding carry.
  have hpowS1 : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
      2 * (f.bias : Int) + 2 := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega]
    exact hpowI
  have hOneS : (BitVec.ofNat (f.eBits + 1) 1).toInt = 1 :=
    ofNat_one_toInt_al (f.eBits + 1) (by omega)
  change (FMulV3.expAfterCarryOf f expAfterShift carryAfterPlus).toInt ≤ 2
  unfold FMulV3.expAfterCarryOf
  by_cases hc : carryAfterPlus = true
  · simp only [hc, if_true]
    have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
        expAfterShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt := by
      rw [hOneS, hpowS1]; omega
    have hhi : expAfterShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt <
        ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
      rw [hOneS, hpowS1]; omega
    rw [toInt_add_of_range_al (w := f.eBits + 1) (by omega) _ _ hlo hhi, hOneS]
    omega
  · have hcf : carryAfterPlus = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, if_false]
    omega


private theorem FMulV6.overflowOf_false_of_not_finite
    (f : Format) (hf : f.Valid) (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (hnotfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false) :
    FMulV6.overflowOf f a b rm = false := by
  unfold FMulV6.overflowOf
  have hb3 := bias_ge_three_of_hmb f hf hmb
  have hcases := Bool.and_eq_false_iff.mp hnotfin
  have hone : (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt ≤
        -(f.bias : Int) ∨
      (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt ≤
        -(f.bias : Int) := by
    rcases hcases with ha | hb
    · exact Or.inl (expUnbiasedOf_toInt_le_neg_bias_of_not_finiteB f hf hmb a ha)
    · exact Or.inr (expUnbiasedOf_toInt_le_neg_bias_of_not_finiteB f hf hmb b hb)
  have hbound := FMulV6.finiteOf_expAfterPlus_le_two f hf hmb a b rm hone
  have hnot : ¬ f.eMax < (FMulV6.finiteOf f a b rm).expAfterPlus.toInt := by
    have heMax : f.eMax = (f.bias : Int) := rfl
    rw [heMax]
    have hb3I : (3 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb3
    omega
  simp [hnot]

/-- Literal V6 flag register: `overflow` is computed unconditionally in RTL. -/
def FMulV6.flagsRTL (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := FMulV6.overflowOf f a b rm
  let discard := FMulV6.roundAfterShiftOf f a b || FMulV6.stickyAfterShiftOf f a b
  let inexact := finite && (discard || FMulV6.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FMulV6.tinyAfterShiftOf f a b
    | .after => FMulV6.tinyAfterRoundOf f a b rm
  let underflow := finite && inexact && tiny
  let invalid := FMulV4.invalidRTL f a b
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := underflow
    inexact := inexact }

theorem FMulV6.flags_eq_RTL (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FMulV6.flags f a b rm tm = FMulV6.flagsRTL f a b rm tm := by
  unfold FMulV6.flags FMulV6.flagsRTL
  rw [FMulV4.invalidRTL_eq_simple f hf a b]
  unfold FMulV4.invalidSimple
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · simp [hfin]
    rfl
  · have hfinF : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfin
    have hov := FMulV6.overflowOf_false_of_not_finite f hf hmb a b rm hfinF
    simp [hfinF, hov]

/-- Literal V5 flag register: the RTL computes `overflow` unconditionally in
step 6, while `inexact`/`underflow` are assigned only in the finite branch. -/
def FMulV5.flagsRTL (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := FMulV5.overflowOf f a b rm
  let discard :=
    FMulV5.roundAfterShiftOf f a b || FMulV5.stickyAfterShiftOf f a b
  let inexact := finite && (discard || FMulV5.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FMulV5.outputSubnormalOf f a b
    | .after => FMulV5.tinyAfterRoundOf f a b rm
  let underflow := finite && inexact && tiny
  let invalid := FMulV4.invalidRTL f a b
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := underflow
    inexact := inexact }

theorem FMulV5.flags_eq_RTL (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FMulV5.flags f a b rm tm = FMulV5.flagsRTL f a b rm tm := by
  unfold FMulV5.flags FMulV5.flagsRTL
  rw [FMulV4.invalidRTL_eq_simple f hf a b]
  unfold FMulV4.invalidSimple
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · simp [hfin]
    rfl
  · have hfinF : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfin
    have hov := FMulV5.overflowOf_false_of_not_finite f hf hmb a b rm hfinF
    simp [hfinF, hov]

private theorem FMulV7.overflowOf_false_of_not_finite
    (f : Format) (hf : f.Valid) (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (hnotfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false) :
    FMulV7.overflowOf f a b rm = false := by
  unfold FMulV7.overflowOf
  have hb3 := bias_ge_three_of_hmb f hf hmb
  have hcases := Bool.and_eq_false_iff.mp hnotfin
  have hone : (FMulV3.expUnbiasedOf f (f.expField a) (f.manField a)).toInt ≤
        -(f.bias : Int) ∨
      (FMulV3.expUnbiasedOf f (f.expField b) (f.manField b)).toInt ≤
        -(f.bias : Int) := by
    rcases hcases with ha | hb
    · exact Or.inl (expUnbiasedOf_toInt_le_neg_bias_of_not_finiteB f hf hmb a ha)
    · exact Or.inr (expUnbiasedOf_toInt_le_neg_bias_of_not_finiteB f hf hmb b hb)
  have hbound := FMulV7.finiteOf_expAfterPlus_le_two f hf hmb a b rm hone
  have hnot : ¬ f.eMax < (FMulV7.finiteOf f a b rm).expAfterPlus.toInt := by
    have heMax : f.eMax = (f.bias : Int) := rfl
    rw [heMax]
    have hb3I : (3 : Int) ≤ (f.bias : Int) := by exact_mod_cast hb3
    omega
  simp [hnot]

/-- Literal V7 flag register: `overflow` is computed unconditionally in RTL. -/
def FMulV7.flagsRTL (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := FMulV7.overflowOf f a b rm
  let discard := FMulV7.roundAfterShiftOf f a b || FMulV7.stickyAfterShiftOf f a b
  let inexact := finite && (discard || FMulV7.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FMulV7.tinyAfterShiftOf f a b
    | .after => FMulV7.tinyAfterRoundOf f a b rm
  let underflow := finite && inexact && tiny
  let invalid := FMulV4.invalidRTL f a b
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := underflow
    inexact := inexact }

theorem FMulV7.flags_eq_RTL (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FMulV7.flags f a b rm tm = FMulV7.flagsRTL f a b rm tm := by
  unfold FMulV7.flags FMulV7.flagsRTL
  rw [FMulV4.invalidRTL_eq_simple f hf a b]
  unfold FMulV4.invalidSimple
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · simp [hfin]
    rfl
  · have hfinF : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfin
    have hov := FMulV7.overflowOf_false_of_not_finite f hf hmb a b rm hfinF
    simp [hfinF, hov]

theorem FMulV8.select_eq_RTL (f : Format)
    (a b : BitVec f.width) (sign : Bool) (rm : RoundingMode)
    (finite : BitVec f.width) :
    FMulV8.select f a b sign finite =
      FMulV4.selectRTL f a b sign rm finite := by
  unfold FMulV8.select FMulV4.selectRTL
  rfl

/-- Literal V8 flag register: V8's RTL already assigns `overflow` only in the
finite operand branch; only the special-value `invalid` assignment is written
branch-wise. -/
def FMulV8.flagsRTL (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FMulV8.overflowOf f a b rm
  let discard := FMulV8.roundAfterShiftOf f a b || FMulV8.stickyAfterShiftOf f a b
  let inexact := finite && (discard || FMulV8.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FMulV8.tinyAfterShiftOf f a b
    | .after => FMulV8.tinyAfterRoundOf f a b rm
  let underflow := finite && inexact && tiny
  let invalid := FMulV4.invalidRTL f a b
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := underflow
    inexact := inexact }

theorem FMulV8.flags_eq_RTL (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FMulV8.flags f a b rm tm = FMulV8.flagsRTL f a b rm tm := by
  unfold FMulV8.flags FMulV8.flagsRTL
  rw [FMulV4.invalidRTL_eq_simple f hf a b]
  unfold FMulV4.invalidSimple
  rfl


end Fpu
