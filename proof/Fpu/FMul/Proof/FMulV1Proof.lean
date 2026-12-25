import Fpu.FMul.Impl.FMulV1
import Fpu.FMul.Spec.FMulV1Spec
import Fpu.BasicLemmas
import Lean.Elab.Tactic.Omega

/-!
# Correctness of FMulV1

The main theorem is a universal statement over all normal input encodings
and all supported formats.  It is not a bounded-model-checking query: the
inputs are symbolic bit vectors.

The proof is factored into lemmas about the bit widths of the multiplier,
the exponent arithmetic, the normalization shift, and finally the packing.
-/

namespace Fpu

/-! ## Small arithmetic helpers -/

private theorem zeroExtend_toNat_eq {w v : Nat} (h : w ≤ v) (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  calc
    x.toNat < 2 ^ w := x.isLt
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h

private theorem toInt_add_of_range {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow : ((2 ^ w : Nat) : Int) =
        2 * ((2 ^ (w - 1) : Nat) : Int) := by
      have h := pow_two_eq_two_mul_pred w hw
      rw [h]
      simp [Int.natCast_mul]
    rw [hpow]
    omega
  · have hpow : ((2 ^ w : Nat) : Int) =
        2 * ((2 ^ (w - 1) : Nat) : Int) := by
      have h := pow_two_eq_two_mul_pred w hw
      rw [h]
      simp [Int.natCast_mul]
    rw [hpow]
    omega

private theorem pow_two_intCast_mul (w : Nat) (hw : 1 ≤ w) :
    ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
  have h := pow_two_eq_two_mul_pred w hw
  rw [h]
  simp [Int.natCast_mul]

/-- A nonnegative literal below half the range converts exactly. -/
private theorem toInt_ofNat_of_lt_half {w d : Nat} (hw : 2 ≤ w)
    (hd : d < 2 ^ (w - 1)) :
    (BitVec.ofNat w d).toInt = (d : Int) := by
  rw [BitVec.toInt_ofNat']
  have hpow := pow_two_intCast_mul w (by omega : 1 ≤ w)
  have hcast : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) :=
    Int.natCast_pow 2 (w - 1)
  have hd' : (d : Int) < ((2 ^ (w - 1) : Nat) : Int) := by
    exact_mod_cast hd
  have hd0 : (0 : Int) ≤ d := by exact_mod_cast Nat.zero_le d
  apply Int.bmod_eq_of_le_mul_two
  · rw [hpow]
    omega
  · rw [hpow]
    omega

private theorem ofNat_bias_toInt_gen (f : Format) (hf : f.Valid) :
    (BitVec.ofNat (f.eBits + 1) f.bias).toInt = (f.bias : Int) := by
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  apply toInt_ofNat_of_lt_half (w := f.eBits + 1) (d := f.bias) (by omega)
  rw [show f.eBits + 1 - 1 = f.eBits by omega]
  unfold Format.bias
  have h := pow_two_eq_two_mul_pred f.eBits he1
  rw [h]
  have hp := Nat.two_pow_pos (f.eBits - 1)
  omega

private theorem nat_sub_eq_of_int {n b : Nat} {J : Int}
    (h : J = (n : Int) - (b : Int)) (h0 : 0 ≤ J) :
    n - b = J.toNat := by
  have hbank : b ≤ n := by
    by_cases hle : b ≤ n
    · exact hle
    · have hlt : n < b := Nat.lt_of_not_le hle
      have hlt' : (n : Int) < (b : Int) := by exact_mod_cast hlt
      omega
  have hcast : ((n - b : Nat) : Int) = (n : Int) - (b : Int) :=
    Int.ofNat_sub hbank
  have hJ : ((n - b : Nat) : Int) = J := by rw [hcast, ← h]
  have hJtoNat : (J.toNat : Int) = J := Int.toNat_of_nonneg h0
  exact_mod_cast (show ((n - b : Nat) : Int) = (J.toNat : Int) by
    rw [hJ, hJtoNat])

/-! ## The significand product -/

/-- The exact product of two restored significands is a
`2*mBits + 1`- or `2*mBits + 2`-bit number. -/
theorem FMulV1.exactProdXY_bounds (f : Format) (_hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    2 ^ (2 * f.mBits) ≤ FMulV1.exactProdXY f ma mb ∧
    FMulV1.exactProdXY f ma mb < 2 ^ (2 * f.mBits + 2) := by
  let X := 2 ^ f.mBits + ma.toNat
  let Y := 2 ^ f.mBits + mb.toNat
  have hXlo : 2 ^ f.mBits ≤ X := by
    dsimp [X]
    exact Nat.le_add_right _ _
  have hYlo : 2 ^ f.mBits ≤ Y := by
    dsimp [Y]
    exact Nat.le_add_right _ _
  have hXhi : X < 2 ^ (f.mBits + 1) := by
    dsimp [X]
    have h := ma.isLt
    have hpow : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by
      rw [Nat.pow_succ]
    omega
  have hYhi : Y < 2 ^ (f.mBits + 1) := by
    dsimp [Y]
    have h := mb.isLt
    have hpow : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by
      rw [Nat.pow_succ]
    omega
  have hMlo : 2 ^ (2 * f.mBits) ≤ X * Y := by
    calc
      2 ^ (2 * f.mBits) = 2 ^ f.mBits * 2 ^ f.mBits := by
        rw [show 2 * f.mBits = f.mBits + f.mBits by omega, Nat.pow_add]
      _ ≤ X * Y := Nat.mul_le_mul hXlo hYlo
  have hMhi : X * Y < 2 ^ (2 * f.mBits + 2) := by
    have hprod := Nat.mul_lt_mul'' hXhi hYhi
    have hExp : (f.mBits + 1) + (f.mBits + 1) = 2 * f.mBits + 2 := by omega
    rwa [← Nat.pow_add, hExp] at hprod
  constructor
  · unfold FMulV1.exactProdXY
    change 2 ^ (2 * f.mBits) ≤ X * Y
    exact hMlo
  · unfold FMulV1.exactProdXY
    change X * Y < 2 ^ (2 * f.mBits + 2)
    exact hMhi

/-- The product computed at width `2*mBits + 2` is exact. -/
theorem FMulV1.mul_toNat (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    (FMulV1.mul f ma mb).toNat = FMulV1.exactProdXY f ma mb := by
  let W := 2 * f.mBits + 2
  have hbounds := FMulV1.exactProdXY_bounds f hf ma mb
  have hXze : (BitVec.zeroExtend W (f.manWithOne ma)).toNat =
      (f.manWithOne ma).toNat := by
    apply zeroExtend_toNat_eq
    omega
  have hYze : (BitVec.zeroExtend W (f.manWithOne mb)).toNat =
      (f.manWithOne mb).toNat := by
    apply zeroExtend_toNat_eq
    omega
  unfold FMulV1.mul
  rw [BitVec.toNat_mul, hXze, hYze, manWithOne_toNat f hf,
    manWithOne_toNat f hf]
  apply Nat.mod_eq_of_lt
  simpa [W, FMulV1.exactProdXY] using hbounds.2

/-- The carry bit is set exactly when the product reaches the extra bit. -/
theorem FMulV1.carry_iff (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    (FMulV1.mul f ma mb).getLsbD (2 * f.mBits + 1) = true ↔
      2 ^ (2 * f.mBits + 1) ≤ FMulV1.exactProdXY f ma mb := by
  have hlt : (FMulV1.mul f ma mb).toNat < 2 ^ ((2 * f.mBits + 1) + 1) := by
    rw [FMulV1.mul_toNat f hf ma mb]
    have h := (FMulV1.exactProdXY_bounds f hf ma mb).2
    have hExp : (2 * f.mBits + 1) + 1 = 2 * f.mBits + 2 := by omega
    rwa [hExp]
  have h := getLsbD_eq_true_iff_two_pow_le (FMulV1.mul f ma mb)
    (2 * f.mBits + 1) hlt
  simpa [FMulV1.mul_toNat f hf ma mb] using h

/-- After normalization the significand is the product, optionally halved. -/
theorem FMulV1.mulAdj_toNat (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    (FMulV1.mulAdj f (FMulV1.mul f ma mb)).toNat =
      if (FMulV1.mul f ma mb).getLsbD (2 * f.mBits + 1) then
        FMulV1.exactProdXY f ma mb / 2
      else
        FMulV1.exactProdXY f ma mb := by
  let mu := FMulV1.mul f ma mb
  let M := FMulV1.exactProdXY f ma mb
  let c := mu.getLsbD (2 * f.mBits + 1)
  have hM : mu.toNat = M := FMulV1.mul_toNat f hf ma mb
  have hbounds := FMulV1.exactProdXY_bounds f hf ma mb
  have hcarry := FMulV1.carry_iff f hf ma mb
  unfold FMulV1.mulAdj
  change (if c then mu.extractLsb' 1 (2 * f.mBits + 1)
    else mu.extractLsb' 0 (2 * f.mBits + 1)).toNat =
      if c then M / 2 else M
  by_cases hc : c = true
  · simp [hc]
    rw [hM, Nat.shiftRight_eq_div_pow]
    simp only [Nat.pow_one]
    apply Nat.mod_eq_of_lt
    have hlt : M < 2 ^ (2 * f.mBits + 2) := hbounds.2
    have hpow : 2 ^ (2 * f.mBits + 2) =
        2 ^ (2 * f.mBits + 1) * 2 := by
      rw [show 2 * f.mBits + 2 = (2 * f.mBits + 1) + 1 by omega,
        Nat.pow_succ]
    rw [hpow] at hlt
    have hlt' : M < 2 * 2 ^ (2 * f.mBits + 1) := by
      rw [Nat.mul_comm]
      exact hlt
    exact Nat.div_lt_of_lt_mul hlt'
  · have hcf : c = false := Bool.eq_false_iff.mpr hc
    simp [hcf]
    rw [hM]
    apply Nat.mod_eq_of_lt
    have hnot : ¬ 2 ^ (2 * f.mBits + 1) ≤ M := by
      intro hle
      have htrue : c = true := hcarry.mpr hle
      rw [hcf] at htrue
      exact Bool.noConfusion htrue
    omega

/-- The leading-bit position of the product is `2*mBits` or
`2*mBits + 1`, matching the carry bit. -/
theorem FMulV1.log2_prod (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    Nat.log2 (FMulV1.exactProdXY f ma mb) =
      2 * f.mBits +
        (if (FMulV1.mul f ma mb).getLsbD (2 * f.mBits + 1) then 1 else 0) := by
  let mu := FMulV1.mul f ma mb
  let M := FMulV1.exactProdXY f ma mb
  let c := mu.getLsbD (2 * f.mBits + 1)
  have hbounds := FMulV1.exactProdXY_bounds f hf ma mb
  have hcarry := FMulV1.carry_iff f hf ma mb
  have hMne : M ≠ 0 := by
    have h := hbounds.1
    have hpos : 0 < 2 ^ (2 * f.mBits) := Nat.two_pow_pos _
    omega
  rw [Nat.log2_eq_iff hMne]
  change 2 ^ (2 * f.mBits + (if c then 1 else 0)) ≤ M ∧
    M < 2 ^ ((2 * f.mBits + (if c then 1 else 0)) + 1)
  constructor
  · by_cases hc : c = true
    · have hle : 2 ^ (2 * f.mBits + 1) ≤ M := hcarry.mp hc
      simpa [hc] using hle
    · have hcf : c = false := Bool.eq_false_iff.mpr hc
      simpa [hcf] using hbounds.1
  · by_cases hc : c = true
    · have hlt : M < 2 ^ (2 * f.mBits + 2) := hbounds.2
      simpa [hc] using hlt
    · have hcf : c = false := Bool.eq_false_iff.mpr hc
      have hnot : ¬ 2 ^ (2 * f.mBits + 1) ≤ M := by
        intro hle
        have htrue : c = true := hcarry.mpr hle
        rw [hcf] at htrue
        exact Bool.noConfusion htrue
      have hlt : M < 2 ^ (2 * f.mBits + 1) := by omega
      simpa [hcf] using hlt

/-- The normalized significand field is the mathematical truncation. -/
theorem FMulV1.resMan_toNat (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    (FMulV1.resMan f (FMulV1.mul f ma mb)).toNat =
      FMulV1.specMantXY f ma mb := by
  let mu := FMulV1.mul f ma mb
  let M := FMulV1.exactProdXY f ma mb
  let c := mu.getLsbD (2 * f.mBits + 1)
  let adj := (FMulV1.mulAdj f mu).toNat
  have hm1 : 1 ≤ f.mBits := hf.2
  have hbounds := FMulV1.exactProdXY_bounds f hf ma mb
  have hcarry := FMulV1.carry_iff f hf ma mb
  have hlog := FMulV1.log2_prod f hf ma mb
  have hadj : adj = if c = true then M / 2 else M := by
    dsimp [adj, c, mu]
    exact FMulV1.mulAdj_toNat f hf ma mb
  have hDlo : 2 ^ (2 * f.mBits) ≤ adj := by
    by_cases hc : c = true
    · have hle : 2 ^ (2 * f.mBits + 1) ≤ M := hcarry.mp hc
      rw [hadj]
      simp [hc]
      have hpow : 2 ^ (2 * f.mBits) * 2 = 2 ^ (2 * f.mBits + 1) := by
        rw [show 2 * f.mBits + 1 = 2 * f.mBits + 1 by rfl,
          Nat.pow_succ, Nat.mul_comm]
      omega
    · have hcf : c = false := Bool.eq_false_iff.mpr hc
      rw [hadj]
      simp [hcf]
      exact hbounds.1
  have hDhi : adj < 2 ^ (2 * f.mBits + 1) := by
    by_cases hc : c = true
    · rw [hadj]
      simp [hc]
      have hlt : M < 2 ^ (2 * f.mBits + 2) := hbounds.2
      have hpow : 2 ^ (2 * f.mBits + 2) = 2 * 2 ^ (2 * f.mBits + 1) := by
        rw [show 2 * f.mBits + 2 = (2 * f.mBits + 1) + 1 by omega,
          Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hlt
      exact Nat.div_lt_of_lt_mul hlt
    · have hcf : c = false := Bool.eq_false_iff.mpr hc
      rw [hadj]
      simp [hcf]
      have hnot : ¬ 2 ^ (2 * f.mBits + 1) ≤ M := by
        intro hle
        have htrue : c = true := hcarry.mpr hle
        rw [hcf] at htrue
        exact Bool.noConfusion htrue
      omega
  have hqlo : 2 ^ f.mBits ≤ adj / 2 ^ f.mBits := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    have hpow : 2 ^ f.mBits * 2 ^ f.mBits = 2 ^ (2 * f.mBits) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow]
    exact hDlo
  have hqhi : adj / 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ f.mBits * 2 ^ (f.mBits + 1) = 2 ^ (2 * f.mBits + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow]
    exact hDhi
  have hres : (FMulV1.resMan f mu).toNat = adj / 2 ^ f.mBits - 2 ^ f.mBits := by
    dsimp [FMulV1.resMan, adj]
    rw [Nat.shiftRight_eq_div_pow]
    have hqhi' : adj / 2 ^ f.mBits < 2 * 2 ^ f.mBits := by
      have hpow2 : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [← hpow2]
      exact hqhi
    have hmod := mod_eq_sub_of_half_le (adj / 2 ^ f.mBits) (2 ^ f.mBits)
      hqlo hqhi'
    rw [hmod]
  have hmain : adj / 2 ^ f.mBits - 2 ^ f.mBits =
      M / 2 ^ (f.mBits + (if c then 1 else 0)) - 2 ^ f.mBits := by
    by_cases hc : c = true
    · rw [hadj]
      simp [hc]
      rw [Nat.div_div_eq_div_mul]
      have hpow : 2 * 2 ^ f.mBits = 2 ^ (f.mBits + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
    · have hcf : c = false := Bool.eq_false_iff.mpr hc
      rw [hadj]
      simp [hcf]
  have hspec : FMulV1.specMantXY f ma mb =
      M / 2 ^ (f.mBits + (if c then 1 else 0)) - 2 ^ f.mBits := by
    unfold FMulV1.specMantXY
    dsimp [M]
    rw [hlog]
    have hsub : 2 * f.mBits + (if c then 1 else 0) - f.mBits =
        f.mBits + (if c then 1 else 0) := by
      by_cases hc : c = true <;> simp [hc] <;> omega
    rw [hsub]
  calc
    (FMulV1.resMan f mu).toNat = adj / 2 ^ f.mBits - 2 ^ f.mBits := hres
    _ = M / 2 ^ (f.mBits + (if c then 1 else 0)) - 2 ^ f.mBits := hmain
    _ = FMulV1.specMantXY f ma mb := hspec.symm

/-- The truncation significand is always a valid `mBits`-bit field. -/
theorem FMulV1.specMantXY_lt (f : Format) (hf : f.Valid)
    (ma mb : BitVec f.mBits) :
    FMulV1.specMantXY f ma mb < 2 ^ f.mBits := by
  let M := FMulV1.exactProdXY f ma mb
  let k := Nat.log2 M
  have hbounds := FMulV1.exactProdXY_bounds f hf ma mb
  have hMne : M ≠ 0 := by
    have hpos : 0 < 2 ^ (2 * f.mBits) := Nat.two_pow_pos _
    have h := hbounds.1
    omega
  have hlog := (Nat.log2_eq_iff hMne).mp rfl
  have hkge : 2 * f.mBits ≤ k := by
    have h := (Nat.le_log2 hMne).mpr hbounds.1
    simpa [k] using h
  have hm1 : 1 ≤ f.mBits := hf.2
  have hqlo : 2 ^ f.mBits ≤ M / 2 ^ (k - f.mBits) := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    have hpow : 2 ^ f.mBits * 2 ^ (k - f.mBits) = 2 ^ k := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow]
    exact hlog.1
  have hqhi : M / 2 ^ (k - f.mBits) < 2 ^ (f.mBits + 1) := by
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ (k - f.mBits) * 2 ^ (f.mBits + 1) = 2 ^ (k + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow]
    exact hlog.2
  have hpow2 : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
    rw [Nat.pow_succ, Nat.mul_comm]
  unfold FMulV1.specMantXY
  change M / 2 ^ (k - f.mBits) - 2 ^ f.mBits < 2 ^ f.mBits
  omega

/-! ## The exponent arithmetic -/

/-- The signed exponent sum is computed without overflow. -/
theorem FMulV1.expMul_toInt (f : Format) (hf : f.Valid)
    (ea eb : BitVec f.eBits)
    (ha1 : 1 ≤ ea.toNat) (ha2 : ea.toNat ≤ 2 ^ f.eBits - 2)
    (hb1 : 1 ≤ eb.toNat) (hb2 : eb.toNat ≤ 2 ^ f.eBits - 2) :
    (FMulV1.expMul f ea eb).toInt =
      (ea.toNat : Int) + (eb.toNat : Int) - 2 * (f.bias : Int) := by
  let w := f.eBits + 1
  let P : Int := (2 : Int) ^ (f.eBits - 1)
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have hw : 1 ≤ w := by omega
  have hw2 : 2 ≤ w := by omega
  let wa := BitVec.signExtend w (f.expActual ea)
  let wb := BitVec.signExtend w (f.expActual eb)
  have hwa : wa.toInt = (ea.toNat : Int) - (f.bias : Int) := by
    dsimp [wa]
    rw [toInt_signExtend_of_le he1 (by omega)]
    exact expActual_toInt f hf ea ha1 ha2
  have hwb : wb.toInt = (eb.toNat : Int) - (f.bias : Int) := by
    dsimp [wb]
    rw [toInt_signExtend_of_le he1 (by omega)]
    exact expActual_toInt f hf eb hb1 hb2
  have hpow := two_pow_intCast_eq_mul f.eBits he1
  have hbI := bias_intCast f
  have hbI' : (f.bias : Int) = P - 1 := by
    dsimp [P]
    exact hbI
  have hpow' : ((2 ^ f.eBits : Nat) : Int) = 2 * P := by
    dsimp [P]
    exact hpow
  have hPle : (1 : Int) ≤ P := by
    dsimp [P]
    exact one_le_two_pow_int (f.eBits - 1)
  have ha1I : (1 : Int) ≤ (ea.toNat : Int) := by exact_mod_cast ha1
  have hb1I : (1 : Int) ≤ (eb.toNat : Int) := by exact_mod_cast hb1
  have ha2I : (ea.toNat : Int) + 2 ≤ 2 * P := by
    have hNat : ea.toNat + 2 ≤ 2 ^ f.eBits := by omega
    have hInt : ((ea.toNat + 2 : Nat) : Int) ≤ ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast hNat
    rw [hpow'] at hInt
    simpa using hInt
  have hb2I : (eb.toNat : Int) + 2 ≤ 2 * P := by
    have hNat : eb.toNat + 2 ≤ 2 ^ f.eBits := by omega
    have hInt : ((eb.toNat + 2 : Nat) : Int) ≤ ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast hNat
    rw [hpow'] at hInt
    simpa using hInt
  have hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ wa.toInt + wb.toInt := by
    have hw_eq : w - 1 = f.eBits := by dsimp [w]
    rw [hw_eq, hpow', hwa, hwb, hbI']
    omega
  have hhi : wa.toInt + wb.toInt < ((2 ^ (w - 1) : Nat) : Int) := by
    have hw_eq : w - 1 = f.eBits := by dsimp [w]
    rw [hw_eq, hpow', hwa, hwb, hbI']
    omega
  unfold FMulV1.expMul
  change (wa + wb).toInt = _
  rw [toInt_add_of_range hw wa wb hlo hhi, hwa, hwb]
  omega

/-- Adding the normalization increment to the exponent also cannot wrap. -/
theorem FMulV1.expMulAdj_toInt (f : Format) (hf : f.Valid)
    (ea eb : BitVec f.eBits)
    (ha1 : 1 ≤ ea.toNat) (ha2 : ea.toNat ≤ 2 ^ f.eBits - 2)
    (hb1 : 1 ≤ eb.toNat) (hb2 : eb.toNat ≤ 2 ^ f.eBits - 2)
    (carry : Bool) :
    (FMulV1.expMulAdj f (FMulV1.expMul f ea eb) carry).toInt =
      (ea.toNat : Int) + (eb.toNat : Int) - 2 * (f.bias : Int)
        + (if carry then (1 : Int) else 0) := by
  let w := f.eBits + 1
  let P : Int := (2 : Int) ^ (f.eBits - 1)
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have hw : 1 ≤ w := by omega
  have hw2 : 2 ≤ w := by omega
  have hE := FMulV1.expMul_toInt f hf ea eb ha1 ha2 hb1 hb2
  have hpow := two_pow_intCast_eq_mul f.eBits he1
  have hbI := bias_intCast f
  have hbI' : (f.bias : Int) = P - 1 := by dsimp [P]; exact hbI
  have hpow' : ((2 ^ f.eBits : Nat) : Int) = 2 * P := by
    dsimp [P]; exact hpow
  have ha2I : (ea.toNat : Int) + 2 ≤ 2 * P := by
    have hNat : ea.toNat + 2 ≤ 2 ^ f.eBits := by omega
    have hInt : ((ea.toNat + 2 : Nat) : Int) ≤ ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast hNat
    rw [hpow'] at hInt
    simpa using hInt
  have hb2I : (eb.toNat : Int) + 2 ≤ 2 * P := by
    have hNat : eb.toNat + 2 ≤ 2 ^ f.eBits := by omega
    have hInt : ((eb.toNat + 2 : Nat) : Int) ≤ ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast hNat
    rw [hpow'] at hInt
    simpa using hInt
  have hc0 : (0 : Int) ≤ (if carry then (1 : Int) else 0) := by
    cases carry <;> simp
  have hc1 : (if carry then (1 : Int) else 0) ≤ 1 := by
    cases carry <;> simp
  have hOne1 : (BitVec.ofNat w 1).toInt = (1 : Int) := by
    apply toInt_ofNat_of_lt_half (by omega)
    change 1 < 2 ^ f.eBits
    have hpow0 := pow_two_ge_two f.eBits hf.1
    omega
  have hOne : (BitVec.ofNat w (if carry then 1 else 0)).toInt =
      (if carry then (1 : Int) else 0) := by
    by_cases hc : carry = true
    · simp only [hc, ite_true]
      exact hOne1
    · have hcf : carry = false := Bool.eq_false_iff.mpr hc
      simp [hcf]
  have hlo : -((2 ^ (w - 1) : Nat) : Int) ≤
      (FMulV1.expMul f ea eb).toInt
        + (BitVec.ofNat w (if carry then 1 else 0)).toInt := by
    have hw_eq : w - 1 = f.eBits := by dsimp [w]
    rw [hw_eq, hpow', hE, hOne, hbI']
    omega
  have hhi : (FMulV1.expMul f ea eb).toInt
      + (BitVec.ofNat w (if carry then 1 else 0)).toInt <
      ((2 ^ (w - 1) : Nat) : Int) := by
    have hw_eq : w - 1 = f.eBits := by dsimp [w]
    rw [hw_eq, hpow', hE, hOne, hbI']
    omega
  unfold FMulV1.expMulAdj
  by_cases hc : carry = true
  · simp only [hc, ite_true]
    have hlo1 := hlo
    have hhi1 := hhi
    simp only [hc, ite_true] at hlo1 hhi1
    rw [toInt_add_of_range hw _ _ hlo1 hhi1, hE]
    rw [hOne1]
  · have hcf : carry = false := Bool.eq_false_iff.mpr hc
    simpa [hcf] using hE

/-- The final exponent field is the exact sum plus the bias, with the
optional normalization increment, and cannot wrap under the normal-result
hypothesis. -/
theorem FMulV1.resExp_toInt (f : Format) (hf : f.Valid)
    (ea eb : BitVec f.eBits)
    (ha1 : 1 ≤ ea.toNat) (ha2 : ea.toNat ≤ 2 ^ f.eBits - 2)
    (hb1 : 1 ≤ eb.toNat) (hb2 : eb.toNat ≤ 2 ^ f.eBits - 2)
    (carry : Bool)
    (hlo : ((1 : Nat) : Int) ≤
      ((ea.toNat + eb.toNat + (if carry then 1 else 0) : Nat) : Int)
        - (f.bias : Int))
    (hhi : ((ea.toNat + eb.toNat + (if carry then 1 else 0) : Nat) : Int)
        - (f.bias : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int)) :
    (FMulV1.resExp f ea eb carry).toInt =
      ((ea.toNat + eb.toNat + (if carry then 1 else 0) : Nat) : Int)
        - (f.bias : Int) := by
  let w := f.eBits + 1
  let n := ea.toNat + eb.toNat + (if carry then 1 else 0)
  let J : Int := (n : Int) - (f.bias : Int)
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have hw : 1 ≤ w := by omega
  have hw2 : 2 ≤ w := by omega
  have hE := FMulV1.expMulAdj_toInt f hf ea eb ha1 ha2 hb1 hb2 carry
  have hbias := ofNat_bias_toInt_gen f hf
  have hcast : (ea.toNat : Int) + (eb.toNat : Int)
      + (if carry then (1 : Int) else 0) = (n : Int) := by
    dsimp [n]
    by_cases hc : carry = true
    · simp [hc]
    · have hcf : carry = false := Bool.eq_false_iff.mpr hc
      simp [hcf]
  have hsumEq : (FMulV1.expMulAdj f (FMulV1.expMul f ea eb) carry).toInt
      + (f.bias : Int) = J := by
    rw [hE]
    dsimp [J]
    omega
  have hw_eq : w - 1 = f.eBits := by dsimp [w]
  have hpow : ((2 ^ (w - 1) : Nat) : Int) = ((2 ^ f.eBits : Nat) : Int) := by
    rw [hw_eq]
  have hlo' : -((2 ^ (w - 1) : Nat) : Int) ≤
      (FMulV1.expMulAdj f (FMulV1.expMul f ea eb) carry).toInt
        + (BitVec.ofNat (f.eBits + 1) f.bias).toInt := by
    rw [hbias, hsumEq, hpow]
    have h1 : (1 : Int) ≤ ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast Nat.one_le_two_pow (n := f.eBits)
    omega
  have hhi' : (FMulV1.expMulAdj f (FMulV1.expMul f ea eb) carry).toInt
      + (BitVec.ofNat (f.eBits + 1) f.bias).toInt
      < ((2 ^ (w - 1) : Nat) : Int) := by
    rw [hbias, hsumEq, hpow]
    have hsub : ((2 ^ f.eBits - 2 : Nat) : Int) =
        ((2 ^ f.eBits : Nat) : Int) - 2 := by
      exact Int.ofNat_sub (by
        have h := pow_two_ge_two f.eBits hf.1
        omega)
    have h2 : (2 : Int) ≤ ((2 ^ f.eBits : Nat) : Int) := by
      exact_mod_cast pow_two_ge_two f.eBits hf.1
    omega
  unfold FMulV1.resExp
  rw [toInt_add_of_range hw _ _ hlo' hhi', hbias, hsumEq]

/-! ## Core correctness on unpacked fields -/

theorem FMulV1_core (f : Format) (hf : f.Valid)
    (ea eb : BitVec f.eBits) (ma mb : BitVec f.mBits)
    (ha1 : 1 ≤ ea.toNat) (ha2 : ea.toNat ≤ 2 ^ f.eBits - 2)
    (hb1 : 1 ≤ eb.toNat) (hb2 : eb.toNat ≤ 2 ^ f.eBits - 2)
    (hno1 : 1 ≤ FMulV1.specExpXY f ea eb ma mb)
    (hno2 : FMulV1.specExpXY f ea eb ma mb ≤ 2 ^ f.eBits - 2) :
    (FMulV1.resExp f ea eb
        ((FMulV1.mul f ma mb).getLsbD (2 * f.mBits + 1))).extractLsb' 0 f.eBits
        = BitVec.ofNat f.eBits (FMulV1.specExpXY f ea eb ma mb) ∧
      FMulV1.resMan f (FMulV1.mul f ma mb)
        = BitVec.ofNat f.mBits (FMulV1.specMantXY f ma mb) := by
  let mu := FMulV1.mul f ma mb
  let M := FMulV1.exactProdXY f ma mb
  let carry := mu.getLsbD (2 * f.mBits + 1)
  let cNat : Nat := if carry then 1 else 0
  let n := ea.toNat + eb.toNat + cNat
  let J : Int := (n : Int) - (f.bias : Int)
  have hlog := FMulV1.log2_prod f hf ma mb
  have hspecExpn : FMulV1.specExpXY f ea eb ma mb = n - f.bias := by
    unfold FMulV1.specExpXY
    rw [show FMulV1.exactProdXY f ma mb = M from rfl, hlog]
    have hsub : 2 * f.mBits + (if carry then 1 else 0) - 2 * f.mBits =
        cNat := by
      dsimp [cNat]
      by_cases hc : carry = true <;> simp [hc]
    rw [hsub]
  have hb_le_n : f.bias ≤ n := by
    have h := hno1
    rw [hspecExpn] at h
    omega
  have hJeq : J = ((FMulV1.specExpXY f ea eb ma mb : Nat) : Int) := by
    dsimp [J]
    rw [hspecExpn, Int.ofNat_sub hb_le_n]
  have hJ0 : 0 ≤ J := by
    rw [hJeq]
    have h : 0 ≤ FMulV1.specExpXY f ea eb ma mb := by omega
    exact_mod_cast h
  have hresToInt : (FMulV1.resExp f ea eb carry).toInt = J := by
    have hlo : ((1 : Nat) : Int) ≤ (n : Int) - (f.bias : Int) := by
      rw [← show J = (n : Int) - (f.bias : Int) from rfl, hJeq]
      have h : 1 ≤ FMulV1.specExpXY f ea eb ma mb := hno1
      exact_mod_cast h
    have hhi : (n : Int) - (f.bias : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
      rw [← show J = (n : Int) - (f.bias : Int) from rfl, hJeq]
      exact_mod_cast hno2
    have := FMulV1.resExp_toInt f hf ea eb ha1 ha2 hb1 hb2 carry hlo hhi
    dsimp [n] at this
    simpa [J, n, cNat] using this
  have hspecLt : FMulV1.specExpXY f ea eb ma mb < 2 ^ f.eBits := by
    have h2 := pow_two_ge_two f.eBits hf.1
    omega
  have hbmod : ((FMulV1.specExpXY f ea eb ma mb : Nat) : Int).bmod
      (2 ^ (f.eBits + 1)) = ((FMulV1.specExpXY f ea eb ma mb : Nat) : Int) := by
    apply Int.bmod_eq_of_le_mul_two
    · have hpow := pow_two_intCast_mul (f.eBits + 1) (by omega)
      have h0 : (0 : Int) ≤ (FMulV1.specExpXY f ea eb ma mb : Nat) := by
        exact_mod_cast Nat.zero_le _
      rw [hpow]
      omega
    · have hpow := pow_two_intCast_mul (f.eBits + 1) (by omega)
      have hlt : (FMulV1.specExpXY f ea eb ma mb : Nat) < 2 ^ f.eBits := hspecLt
      have hltI : ((FMulV1.specExpXY f ea eb ma mb : Nat) : Int) <
          ((2 ^ f.eBits : Nat) : Int) := by exact_mod_cast hlt
      rw [hpow]
      omega
  have hresToNat : (FMulV1.resExp f ea eb carry).toNat =
      FMulV1.specExpXY f ea eb ma mb := by
    apply toNat_eq_of_toInt_bmod
    · calc
        FMulV1.specExpXY f ea eb ma mb < 2 ^ f.eBits := hspecLt
        _ ≤ 2 ^ (f.eBits + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · rw [hresToInt, hJeq]
      exact hbmod.symm
  have hlow : (FMulV1.resExp f ea eb carry).extractLsb' 0 f.eBits =
      BitVec.ofNat f.eBits (FMulV1.specExpXY f ea eb ma mb) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, hresToNat, BitVec.toNat_ofNat]
    simp only [Nat.shiftRight_zero]
  have hman : FMulV1.resMan f mu =
      BitVec.ofNat f.mBits (FMulV1.specMantXY f ma mb) := by
    apply BitVec.eq_of_toNat_eq
    rw [FMulV1.resMan_toNat f hf ma mb, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (FMulV1.specMantXY_lt f hf ma mb)).symm
  constructor
  · simpa [mu, carry] using hlow
  · simpa [mu] using hman

/-! ## The final correctness theorem -/

theorem FMulV1_correct : FMulV1_correct_statement := by
  unfold FMulV1_correct_statement
  intro f hf a b rm tm ha hb hno1 hno2
  let ea := f.expField a
  let eb := f.expField b
  let ma := f.manField a
  let mb := f.manField b
  have hcore := FMulV1_core f hf ea eb ma mb ha.1 ha.2 hb.1 hb.2 hno1 hno2
  have hmodel : FMulV1 f a b rm tm =
      (f.pack (BitVec.ofBool (FMulV1.specSign f a b))
        ((FMulV1.resExp f ea eb
          ((FMulV1.mul f ma mb).getLsbD (2 * f.mBits + 1))).extractLsb' 0 f.eBits)
        (FMulV1.resMan f (FMulV1.mul f ma mb)), Flags.zero) := by
    simp [FMulV1, FMulV1.specSign, ea, eb, ma, mb]
  rw [hmodel, hcore.1, hcore.2]
  simp [FMulV1.spec, FMulV1.specExp, FMulV1.specMant, FMulV1.specSign,
    ea, eb, ma, mb]

end Fpu
