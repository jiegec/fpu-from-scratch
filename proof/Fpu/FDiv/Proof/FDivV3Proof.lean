import Fpu.FDiv.Impl.FDivV3
import Fpu.FDiv.Spec.FDivV3Spec
import Fpu.FDiv.Proof.FDivV1Proof
import Fpu.FDiv.Proof.FDivV2Proof
import Fpu.BasicLemmas
import Lean.Elab.Tactic.Omega

/-!
# Correctness of FDivV3

The proof follows the RTL stages: normalize subnormal inputs, restore the
quotient word, extract the normalized mantissa and guard/sticky bits, perform
subnormal alignment when needed, apply the rounding increment, and finally
compute the exponent field and packed result.
-/

namespace Fpu

/-- The normalized significand of a finite nonzero operand lies in
`[2^mBits, 2^(mBits+1))`. -/
theorem FDivV3.manActual_bounds (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    2 ^ f.mBits ≤ FDivV3.manActual f x ∧
      FDivV3.manActual f x < 2 ^ (f.mBits + 1) := by
  have hm : 1 ≤ f.mBits := hf.2
  have hmanlt : (f.manField x).toNat < 2 ^ f.mBits :=
    manField_toNat_lt f x
  let M := (f.manField x).toNat
  have hMlt : M < 2 ^ f.mBits := by simpa [M] using hmanlt
  by_cases hzero : (f.expField x).toNat = 0
  · have hMne : M ≠ 0 := by
      dsimp [M]
      rcases hx.2 with h | h
      · exact absurd hzero h
      · exact h
    have hlog_lt : Nat.log2 M < f.mBits := by
      by_cases hlt : Nat.log2 M < f.mBits
      · exact hlt
      · have hle : f.mBits ≤ Nat.log2 M := by omega
        have h1 : 2 ^ f.mBits ≤ 2 ^ Nat.log2 M :=
          Nat.pow_le_pow_right (by omega) hle
        have h2 := Nat.log2_self_le hMne
        omega
    have hshift : FDivV3.subnormalShift f (f.manField x) =
        f.mBits - Nat.log2 M := by
      unfold FDivV3.subnormalShift
      simp [M, hMne]
    have hsub_true : FDivV3.isSubnormalField f x = true := by
      unfold FDivV3.isSubnormalField
      have hMne' : (f.manField x).toNat ≠ 0 := by simpa [M] using hMne
      simp [hzero, hMne']
    have hmanEq : FDivV3.manActual f x =
        M * 2 ^ (f.mBits - Nat.log2 M) := by
      unfold FDivV3.manActual
      dsimp only
      rw [ite_eq_left hsub_true]
      simp [M, hshift]
    rw [hmanEq]
    constructor
    · have hlog := Nat.log2_self_le hMne
      have hpow : 2 ^ f.mBits =
          2 ^ Nat.log2 M * 2 ^ (f.mBits - Nat.log2 M) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hpow]
      exact Nat.mul_le_mul_right _ hlog
    · have hltlog := Nat.lt_log2_self (n := M)
      have hmul := Nat.mul_lt_mul_of_pos_right hltlog
        (Nat.two_pow_pos (f.mBits - Nat.log2 M))
      have hpow : Nat.log2 M + 1 + (f.mBits - Nat.log2 M) = f.mBits + 1 := by
        omega
      rw [← Nat.pow_add, hpow] at hmul
      exact hmul
  · have hsub_false : FDivV3.isSubnormalField f x = false := by
      unfold FDivV3.isSubnormalField
      simp [hzero]
    have hsub_not : ¬ (FDivV3.isSubnormalField f x = true) := by
      rw [hsub_false]
      simp
    have hmanEq : FDivV3.manActual f x = 2 ^ f.mBits + M := by
      unfold FDivV3.manActual
      dsimp only
      rw [ite_eq_right hsub_not]
    rw [hmanEq]
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    constructor <;> omega

/-- The `(mBits + 3)`-bit quotient word is
`floor(A * 2^(mBits+2) / B)`. -/
theorem FDivV3.quotient_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV3.quotient f a b =
      FDivV3.manActual f a * 2 ^ (f.mBits + 2)
        / FDivV3.manActual f b := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2 : 2 ^ f.mBits * 2 ≤ B * 2 :=
      Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by
      simpa [hp] using hA.2
    omega
  have hquot : FDivV3.quotient f a b =
      ((if (if B ≤ A then (A - B, true) else (A, false)).2 then 1 else 0)
        * B
      + (if B ≤ A then (A - B, true) else (A, false)).1)
      * 2 ^ (f.mBits + 2) / B := by
    unfold FDivV3.quotient
    dsimp only
    by_cases hBA : B ≤ A
    · have hr : A - B < B := by omega
      have hq := FDivV1.divLoop_quotient B hBpos (f.mBits + 2)
        (A - B) (1 : Nat) hr
      simp [hBA] at hq
      simpa [hBA, A, B, Nat.mul_comm] using hq
    · have hr : A < B := by omega
      have hq := FDivV1.divLoop_quotient B hBpos (f.mBits + 2)
        A (0 : Nat) hr
      simp at hq
      simpa [hBA, A, B, Nat.mul_comm] using hq
  rw [hquot]
  by_cases hBA : B ≤ A
  · have hAB : (if B ≤ A then (A - B, true) else (A, false)).1 = A - B := by
      simp [hBA]
    have hq0 : (if (if B ≤ A then (A - B, true) else (A, false)).2 then 1 else 0)
        = 1 := by simp [hBA]
    rw [hAB, hq0]
    have hsum : (1 * B + (A - B)) * 2 ^ (f.mBits + 2)
        = A * 2 ^ (f.mBits + 2) := by
      congr 1
      omega
    rw [hsum]
  · have hAB : (if B ≤ A then (A - B, true) else (A, false)).1 = A := by
      simp [hBA]
    have hq0 : (if (if B ≤ A then (A - B, true) else (A, false)).2 then 1 else 0)
        = 0 := by simp [hBA]
    rw [hAB, hq0]
    simp [A, B]

/-- The quotient word lies in `[2^(mBits+1), 2^(mBits+3))`. -/
theorem FDivV3.quotient_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    2 ^ (f.mBits + 1) ≤ FDivV3.quotient f a b ∧
      FDivV3.quotient f a b < 2 ^ (f.mBits + 3) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  constructor
  · rw [FDivV3.quotient_eq f hf a b ha hb, Nat.le_div_iff_mul_le hBpos]
    have h1 : 2 ^ (f.mBits + 1) * B
        < 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) :=
      Nat.mul_lt_mul_of_pos_left hB.2 (Nat.two_pow_pos _)
    have h2 : 2 ^ f.mBits * 2 ^ (f.mBits + 2)
        ≤ A * 2 ^ (f.mBits + 2) :=
      Nat.mul_le_mul_right _ hA.1
    have hp : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1)
        = 2 ^ f.mBits * 2 ^ (f.mBits + 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    rw [hp] at h1
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le h1 h2)
  · rw [FDivV3.quotient_eq f hf a b ha hb, Nat.div_lt_iff_lt_mul hBpos]
    have h1 : A * 2 ^ (f.mBits + 2)
        < 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 2) :=
      Nat.mul_lt_mul_of_pos_right hA.2 (Nat.two_pow_pos _)
    have h2 : 2 ^ (f.mBits + 3) * 2 ^ f.mBits
        ≤ 2 ^ (f.mBits + 3) * B :=
      Nat.mul_le_mul_left _ hB.1
    have hp : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 2)
        = 2 ^ (f.mBits + 3) * 2 ^ f.mBits := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    rw [hp] at h1
    exact Nat.lt_of_lt_of_le h1 h2

/-- The high bit of the quotient word is `q0 = (B <= A)`. -/
theorem FDivV3.msb_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV3.msb f a b =
      decide (FDivV3.manActual f b ≤ FDivV3.manActual f a) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let Q := FDivV3.quotient f a b
  have hQ : 2 ^ (f.mBits + 1) ≤ Q ∧ Q < 2 ^ (f.mBits + 3) :=
    FDivV3.quotient_bounds f hf a b ha hb
  have hQeq : Q = A * 2 ^ (f.mBits + 2) / B := by
    dsimp [Q, A, B]
    exact FDivV3.quotient_eq f hf a b ha hb
  have hBpos : 0 < B := by
    have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
      FDivV3.manActual_bounds f hf b hb
    omega
  have hQlt : Q < 2 ^ (f.mBits + 3) := hQ.2
  have hq : (BitVec.ofNat (f.mBits + 3) Q).toNat = Q := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hQlt
  have hbit : FDivV3.msb f a b = true ↔ 2 ^ (f.mBits + 2) ≤ Q := by
    unfold FDivV3.msb
    have hh : (BitVec.ofNat (f.mBits + 3) Q).toNat
        < 2 ^ ((f.mBits + 2) + 1) := by
      rw [hq]
      have : (f.mBits + 2) + 1 = f.mBits + 3 := by omega
      simpa [this] using hQlt
    have h := getLsbD_eq_true_iff_two_pow_le
      (BitVec.ofNat (f.mBits + 3) Q) (f.mBits + 2) hh
    simpa [hq, Q] using h
  have hQge : 2 ^ (f.mBits + 2) ≤ Q ↔ B ≤ A := by
    rw [hQeq]
    constructor
    · intro hle
      by_cases hBA : B ≤ A
      · exact hBA
      · have hBA' : A < B := by omega
        have hmul : A * 2 ^ (f.mBits + 2) < B * 2 ^ (f.mBits + 2) :=
          Nat.mul_lt_mul_of_pos_right hBA' (Nat.two_pow_pos _)
        have hlt : A * 2 ^ (f.mBits + 2) / B < 2 ^ (f.mBits + 2) := by
          rw [Nat.div_lt_iff_lt_mul hBpos]
          simpa [Nat.mul_comm] using hmul
        omega
    · intro hBA
      rw [Nat.le_div_iff_mul_le hBpos]
      have hmul : B * 2 ^ (f.mBits + 2) ≤ A * 2 ^ (f.mBits + 2) :=
        Nat.mul_le_mul_right _ hBA
      simpa [Nat.mul_comm] using hmul
  apply Bool.eq_iff_iff.mpr
  rw [hbit, hQge, decide_eq_true_eq]

/-- The truncated normalized significand lies in `[2^mBits, 2^(mBits+1))`. -/
theorem FDivV3.specQ_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    2 ^ f.mBits ≤ FDivV3.specQ f a b ∧
      FDivV3.specQ f a b < 2 ^ (f.mBits + 1) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hqeq : FDivV3.specQ f a b =
      if B ≤ A then A * 2 ^ f.mBits / B
      else A * 2 ^ (f.mBits + 1) / B := rfl
  rw [hqeq]
  by_cases hBA : B ≤ A
  · rw [ite_eq_left hBA]
    constructor
    · rw [Nat.le_div_iff_mul_le hBpos]
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2 ^ f.mBits) hBA
    · rw [Nat.div_lt_iff_lt_mul hBpos]
      have h1 : A * 2 ^ f.mBits < 2 ^ (f.mBits + 1) * 2 ^ f.mBits :=
        Nat.mul_lt_mul_of_pos_right hA.2 (Nat.two_pow_pos _)
      have h2 : 2 ^ (f.mBits + 1) * 2 ^ f.mBits
          ≤ 2 ^ (f.mBits + 1) * B :=
        Nat.mul_le_mul_left _ hB.1
      exact Nat.lt_of_lt_of_le h1 h2
  · have hAB : A < B := by omega
    rw [ite_eq_right hBA]
    constructor
    · rw [Nat.le_div_iff_mul_le hBpos]
      have h1 : 2 ^ f.mBits * B
          < 2 ^ f.mBits * 2 ^ (f.mBits + 1) :=
        Nat.mul_lt_mul_of_pos_left hB.2 (Nat.two_pow_pos _)
      have h2 : 2 ^ f.mBits * 2 ^ (f.mBits + 1)
          ≤ A * 2 ^ (f.mBits + 1) :=
        Nat.mul_le_mul_right _ hA.1
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le h1 h2)
    · rw [Nat.div_lt_iff_lt_mul hBpos]
      have h1 : A * 2 ^ (f.mBits + 1)
          < B * 2 ^ (f.mBits + 1) :=
        Nat.mul_lt_mul_of_pos_right hAB (Nat.two_pow_pos _)
      simpa [Nat.mul_comm] using h1

/-- The pre-rounding mantissa field is `specQ - 2^mBits`. -/
theorem FDivV3.step3Man_toNat (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FDivV3.step3Man f a b).toNat =
      FDivV3.specQ f a b - 2 ^ f.mBits := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let Q := FDivV3.quotient f a b
  let q := FDivV3.specQ f a b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hQ : 2 ^ (f.mBits + 1) ≤ Q ∧ Q < 2 ^ (f.mBits + 3) :=
    FDivV3.quotient_bounds f hf a b ha hb
  have hQlt : Q < 2 ^ (f.mBits + 3) := hQ.2
  have hQeq : Q = A * 2 ^ (f.mBits + 2) / B := by
    dsimp [Q, A, B]
    exact FDivV3.quotient_eq f hf a b ha hb
  have hq : 2 ^ f.mBits ≤ q ∧ q < 2 ^ (f.mBits + 1) :=
    FDivV3.specQ_bounds f hf a b ha hb
  have hqeq : q = if B ≤ A then A * 2 ^ f.mBits / B
      else A * 2 ^ (f.mBits + 1) / B := rfl
  have hqtoNat : (BitVec.ofNat (f.mBits + 3) Q).toNat = Q := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hQlt
  have hmod : q % 2 ^ f.mBits = q - 2 ^ f.mBits := by
    have hdiv : q / 2 ^ f.mBits = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using hq.1
      · have hp : (1 + 1) * 2 ^ f.mBits = 2 ^ (f.mBits + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
    rw [Nat.mod_eq_sub, hdiv]
    omega
  have hQdiv4 : Q / 4 = A * 2 ^ f.mBits / B := by
    rw [hQeq, Nat.div_div_eq_div_mul]
    have hpow : 2 ^ (f.mBits + 2) = 2 ^ f.mBits * 4 := by
      rw [Nat.pow_add]
    have hnum : A * 2 ^ (f.mBits + 2) = (A * 2 ^ f.mBits) * 4 := by
      rw [hpow, Nat.mul_assoc]
    rw [hnum]
    exact Nat.mul_div_mul_right (m := 4) (n := A * 2 ^ f.mBits) (k := B) (by omega)
  have hQdiv2 : Q / 2 = A * 2 ^ (f.mBits + 1) / B := by
    rw [hQeq, Nat.div_div_eq_div_mul]
    have hnum : A * 2 ^ (f.mBits + 2) = (A * 2 ^ (f.mBits + 1)) * 2 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hnum]
    exact Nat.mul_div_mul_right (m := 2) (n := A * 2 ^ (f.mBits + 1)) (k := B) (by omega)
  have hmsb := FDivV3.msb_eq f hf a b ha hb
  by_cases hBA : B ≤ A
  · have hmsb_true : FDivV3.msb f a b = true := by
      rw [hmsb]
      exact decide_eq_true hBA
    have hq_eq : q = A * 2 ^ f.mBits / B := by
      rw [hqeq, ite_eq_left hBA]
    have hbit_true :
        (BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b)).getLsbD
            (f.mBits + 2) = true := by
      simpa [FDivV3.msb] using hmsb_true
    have hres : FDivV3.step3Man f a b =
        (BitVec.ofNat (f.mBits + 3) Q).extractLsb' 2 f.mBits := by
      unfold FDivV3.step3Man
      dsimp only [Q]
      rw [ite_eq_left hbit_true]
    rw [hres, BitVec.extractLsb'_toNat, hqtoNat, Nat.shiftRight_eq_div_pow]
    change (Q / 2 ^ 2) % 2 ^ f.mBits = q - 2 ^ f.mBits
    have h2 : 2 ^ 2 = 4 := by rfl
    rw [h2, hQdiv4, ← hq_eq, hmod]
  · have hmsb_false : FDivV3.msb f a b = false := by
      rw [hmsb]
      exact decide_eq_false hBA
    have hq_eq : q = A * 2 ^ (f.mBits + 1) / B := by
      rw [hqeq, ite_eq_right hBA]
    have hbit_false :
        (BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b)).getLsbD
            (f.mBits + 2) = false := by
      simpa [FDivV3.msb] using hmsb_false
    have hbit_not :
        ¬ ((BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b)).getLsbD
            (f.mBits + 2) = true) := by
      rw [hbit_false]
      simp
    have hres : FDivV3.step3Man f a b =
        (BitVec.ofNat (f.mBits + 3) Q).extractLsb' 1 f.mBits := by
      unfold FDivV3.step3Man
      dsimp only [Q]
      rw [ite_eq_right hbit_not]
    rw [hres, BitVec.extractLsb'_toNat, hqtoNat, Nat.shiftRight_eq_div_pow]
    change (Q / 2 ^ 1) % 2 ^ f.mBits = q - 2 ^ f.mBits
    have h1 : 2 ^ 1 = 2 := by rfl
    rw [h1, hQdiv2, ← hq_eq, hmod]


/-- The round bit is the first discarded bit of the exact quotient
significand, i.e. `(B <= 2 * remainder)`. -/
theorem FDivV3.oldRoundBit_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV3.oldRoundBit f a b =
      decide (FDivV3.manActual f b
        ≤ 2 * FDivV3.specRem f a b) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let Q := FDivV3.quotient f a b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hQlt : Q < 2 ^ (f.mBits + 3) :=
    (FDivV3.quotient_bounds f hf a b ha hb).2
  have hQeq : Q = A * 2 ^ (f.mBits + 2) / B := by
    dsimp [Q, A, B]
    exact FDivV3.quotient_eq f hf a b ha hb
  have hqtoNat : (BitVec.ofNat (f.mBits + 3) Q).toNat = Q := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hQlt
  have hmsb := FDivV3.msb_eq f hf a b ha hb
  by_cases hBA : B ≤ A
  · have hBA' : FDivV3.manActual f b
        ≤ FDivV3.manActual f a := by
      simpa [A, B] using hBA
    have hmsb_true : FDivV3.msb f a b = true := by
      rw [hmsb]
      exact decide_eq_true hBA'
    have hbit_true :
        (BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b)).getLsbD
            (f.mBits + 2) = true := by
      simpa [FDivV3.msb] using hmsb_true
    have hspecRem : FDivV3.specRem f a b = A * 2 ^ f.mBits % B := by
      unfold FDivV3.specRem
      dsimp only [A, B]
      rw [ite_eq_left hBA']
    let N := A * 2 ^ f.mBits
    have hQhalf : Q / 2 = 2 * N / B := by
      rw [hQeq, Nat.div_div_eq_div_mul]
      have hp : 2 ^ (f.mBits + 2) = 2 ^ f.mBits * 4 := by
        rw [Nat.pow_add]
      have hnum : A * 2 ^ (f.mBits + 2) = (2 * N) * 2 := by
        dsimp [N]
        calc
          A * 2 ^ (f.mBits + 2) = A * (2 ^ f.mBits * 4) := by rw [hp]
          _ = (A * 2 ^ f.mBits) * 4 :=
            (Nat.mul_assoc A (2 ^ f.mBits) 4).symm
          _ = (2 * (A * 2 ^ f.mBits)) * 2 :=
            (FDivV2.two_mul_mul_two (A * 2 ^ f.mBits)).symm
      rw [hnum]
      exact Nat.mul_div_mul_right (m := 2) (n := 2 * N) (k := B) (by omega)
    have hbit1 : (BitVec.ofNat (f.mBits + 3) Q).getLsbD 1 =
        decide ((2 * N / B) % 2 = 1) := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hqtoNat]
      change decide (Q / 2 % 2 = 1) = decide ((2 * N / B) % 2 = 1)
      rw [hQhalf]
    have hround : FDivV3.oldRoundBit f a b =
        (BitVec.ofNat (f.mBits + 3) Q).getLsbD 1 := by
      unfold FDivV3.oldRoundBit
      dsimp only [Q]
      rw [ite_eq_left hbit_true]
    rw [hround, hbit1, hspecRem]
    apply decide_eq_decide.mpr
    rw [FDivV2.two_mul_div_mod_two N B hBpos]
    change ((if B ≤ 2 * (N % B) then 1 else 0) = 1) ↔ B ≤ 2 * (N % B)
    by_cases h : B ≤ 2 * (N % B) <;> simp [h]
  · have hBA' : ¬ FDivV3.manActual f b
        ≤ FDivV3.manActual f a := by
      simpa [A, B] using hBA
    have hmsb_false : FDivV3.msb f a b = false := by
      rw [hmsb]
      exact decide_eq_false hBA'
    have hbit_false :
        (BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b)).getLsbD
            (f.mBits + 2) = false := by
      simpa [FDivV3.msb] using hmsb_false
    have hbit_not :
        ¬ ((BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b)).getLsbD
            (f.mBits + 2) = true) := by
      rw [hbit_false]
      simp
    have hspecRem : FDivV3.specRem f a b =
        A * 2 ^ (f.mBits + 1) % B := by
      unfold FDivV3.specRem
      dsimp only [A, B]
      rw [ite_eq_right hBA']
    let N := A * 2 ^ (f.mBits + 1)
    have hQeq2 : Q = 2 * N / B := by
      rw [hQeq]
      have hnum : A * 2 ^ (f.mBits + 2) = 2 * N := by
        dsimp [N]
        calc
          A * 2 ^ (f.mBits + 2) = A * (2 ^ (f.mBits + 1) * 2) := by
            rw [Nat.pow_succ]
          _ = A * (2 * 2 ^ (f.mBits + 1)) := by
            rw [Nat.mul_comm (2 ^ (f.mBits + 1)) 2]
          _ = 2 * (A * 2 ^ (f.mBits + 1)) := by ac_rfl
      rw [hnum]
    have hbit0 : (BitVec.ofNat (f.mBits + 3) Q).getLsbD 0 =
        decide ((2 * N / B) % 2 = 1) := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hqtoNat, hQeq2]
      change decide ((2 * N / B) / 1 % 2 = 1) =
        decide ((2 * N / B) % 2 = 1)
      rw [Nat.div_one]
    have hround : FDivV3.oldRoundBit f a b =
        (BitVec.ofNat (f.mBits + 3) Q).getLsbD 0 := by
      unfold FDivV3.oldRoundBit
      dsimp only [Q]
      rw [ite_eq_right hbit_not]
    rw [hround, hbit0, hspecRem]
    apply decide_eq_decide.mpr
    rw [FDivV2.two_mul_div_mod_two N B hBpos]
    change ((if B ≤ 2 * (N % B) then 1 else 0) = 1) ↔ B ≤ 2 * (N % B)
    by_cases h : B ≤ 2 * (N % B) <;> simp [h]

/-- The sticky bit is whether the remainder below the round bit is nonzero,
i.e. whether `2 * remainder` leaves a nonzero remainder modulo `B`. -/
theorem FDivV3.oldStickyBit_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV3.oldStickyBit f a b =
      decide (2 * FDivV3.specRem f a b % FDivV3.manActual f b ≠ 0) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let first := if B ≤ A then (A - B, true) else (A, false)
  let q0 := if first.2 then 1 else 0
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2 : 2 ^ f.mBits * 2 ≤ B * 2 :=
      Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by
      simpa [hp] using hA.2
    omega
  have hinit : q0 * B + first.1 = A := by
    dsimp [q0, first]
    by_cases hBA : B ≤ A
    · simp [hBA]
    · simp [hBA]
  have hr0 : first.1 < B := by
    dsimp [first]
    by_cases hBA : B ≤ A
    · simp [hBA]
      omega
    · simp [hBA]
      omega
  have hremLoop : ∀ n : Nat,
      (FDivV1.divLoop B n first.1 q0).1 = (A * 2 ^ n) % B := by
    intro n
    have h := FDivV2.divLoop_remainder B hBpos n first.1 q0 hr0
    rw [hinit] at h
    exact h
  by_cases hBA : B ≤ A
  · have hBA' : FDivV3.manActual f b ≤ FDivV3.manActual f a := by
      simpa [A, B] using hBA
    have hspecRem : FDivV3.specRem f a b = A * 2 ^ f.mBits % B := by
      unfold FDivV3.specRem
      dsimp only [A, B]
      rw [ite_eq_left hBA']
    have hsticky : FDivV3.oldStickyBit f a b =
        decide ((FDivV1.divLoop B (f.mBits + 1) first.1 q0).1 ≠ 0) := by
      unfold FDivV3.oldStickyBit
      simp [A, B, first, q0, hBA]
    rw [hsticky, hremLoop (f.mBits + 1), hspecRem]
    congr 1
    have hpow : A * 2 ^ (f.mBits + 1) = 2 * (A * 2 ^ f.mBits) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc A (2 ^ f.mBits) 2,
        Nat.mul_comm (A * 2 ^ f.mBits) 2]
    rw [hpow, ← Nat.mul_mod_mod 2 (A * 2 ^ f.mBits) B]
  · have hBA' : ¬ FDivV3.manActual f b ≤ FDivV3.manActual f a := by
      simpa [A, B] using hBA
    have hspecRem : FDivV3.specRem f a b =
        A * 2 ^ (f.mBits + 1) % B := by
      unfold FDivV3.specRem
      dsimp only [A, B]
      rw [ite_eq_right hBA']
    have hsticky : FDivV3.oldStickyBit f a b =
        decide ((FDivV1.divLoop B (f.mBits + 2) first.1 q0).1 ≠ 0) := by
      unfold FDivV3.oldStickyBit
      simp [A, B, first, q0, hBA]
    rw [hsticky, hremLoop (f.mBits + 2), hspecRem]
    congr 1
    have hpow : A * 2 ^ (f.mBits + 2) = 2 * (A * 2 ^ (f.mBits + 1)) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc A (2 ^ (f.mBits + 1)) 2,
        Nat.mul_comm (A * 2 ^ (f.mBits + 1)) 2]
    rw [hpow, ← Nat.mul_mod_mod 2 (A * 2 ^ (f.mBits + 1)) B]


/-- The normalized significand with its leading one equals the specification's
`specQ`. -/
theorem FDivV3.normalizedQ_eq_specQ (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV3.normalizedQ f a b = FDivV3.specQ f a b := by
  have h := FDivV3.step3Man_toNat f hf a b ha hb
  have hq := (FDivV3.specQ_bounds f hf a b ha hb).1
  unfold FDivV3.normalizedQ
  omega

/-- Bounds on the normalized significand with its leading one. -/
theorem FDivV3.normalizedQ_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    2 ^ f.mBits ≤ FDivV3.normalizedQ f a b ∧
      FDivV3.normalizedQ f a b < 2 ^ (f.mBits + 1) := by
  rw [FDivV3.normalizedQ_eq_specQ f hf a b ha hb]
  exact FDivV3.specQ_bounds f hf a b ha hb

/-- The normalized exponent equal the specification's `specExpAdj`. -/
theorem FDivV3.expAdj_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV3.expAdj f a b = FDivV3.specExpAdj f a b := by
  unfold FDivV3.expAdj FDivV3.specExpAdj
  have hmsb := FDivV3.msb_eq f hf a b ha hb
  by_cases hBA : FDivV3.manActual f b ≤ FDivV3.manActual f a
  · have hm : FDivV3.msb f a b = true := by
      rw [hmsb]
      exact decide_eq_true hBA
    simp [hBA, hm]
  · have hm : FDivV3.msb f a b = false := by
      rw [hmsb]
      exact decide_eq_false hBA
    simp [hBA, hm]

/-- The model's subnormal-output decision equals the specification's. -/
theorem FDivV3.outputSubnormal_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV3.outputSubnormal f a b = FDivV3.specSubnormal f a b := by
  unfold FDivV3.outputSubnormal FDivV3.specSubnormal
  rw [FDivV3.expAdj_eq_spec f hf a b ha hb]

/-- The model's subnormal right shift equals the specification's. -/
theorem FDivV3.rightShift_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV3.rightShift f a b = FDivV3.specShift f a b := by
  unfold FDivV3.rightShift FDivV3.specShift
  rw [FDivV3.outputSubnormal_eq_spec f hf a b ha hb,
    FDivV3.expAdj_eq_spec f hf a b ha hb]

/-- The LSB of the truncated normalized mantissa is the parity of `specQ`. -/
theorem FDivV3.step3ManLsb_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FDivV3.step3Man f a b).getLsbD 0 =
      decide (FDivV3.specQ f a b % 2 = 1) := by
  let q := FDivV3.specQ f a b
  have hq : 2 ^ f.mBits ≤ q ∧ q < 2 ^ (f.mBits + 1) :=
    FDivV3.specQ_bounds f hf a b ha hb
  have hto : (FDivV3.step3Man f a b).toNat = q - 2 ^ f.mBits :=
    FDivV3.step3Man_toNat f hf a b ha hb
  have hm : 1 ≤ f.mBits := hf.2
  have heven : 2 ^ f.mBits % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, f.mBits = k + 1 := ⟨f.mBits - 1, by omega⟩
    rw [hk, Nat.pow_succ, Nat.mul_mod_left]
  have hqeq : q = (q - 2 ^ f.mBits) + 2 ^ f.mBits :=
    (Nat.sub_add_cancel hq.1).symm
  have hpar : q % 2 = (q - 2 ^ f.mBits) % 2 := by
    calc
      q % 2 = ((q - 2 ^ f.mBits) + 2 ^ f.mBits) % 2 :=
        congrArg (fun x => x % 2) hqeq
      _ = ((q - 2 ^ f.mBits) % 2 + 2 ^ f.mBits % 2) % 2 := by
        rw [Nat.add_mod]
      _ = (q - 2 ^ f.mBits) % 2 := by
        rw [heven, Nat.add_zero, Nat.mod_mod]
  rw [FDivV2.getLsbD_zero_decide, hto]
  rw [← hpar]


/-- Every normalized finite nonzero operand significand is positive. -/
theorem FDivV3.manActual_pos (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    0 < FDivV3.manActual f x := by
  have h := FDivV3.manActual_bounds f hf x hx
  omega

/-- The remainder below the normalized significand is below `B`. -/
theorem FDivV3.specRem_lt (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (_ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV3.specRem f a b < FDivV3.manActual f b := by
  have hB := FDivV3.manActual_pos f hf b hb
  unfold FDivV3.specRem
  by_cases hBA : FDivV3.manActual f b ≤ FDivV3.manActual f a
  · rw [ite_eq_left hBA]
    exact Nat.mod_lt _ hB
  · rw [ite_eq_right hBA]
    exact Nat.mod_lt _ hB

/-- The model's sign equals the specification's sign. -/
theorem FDivV3.resSignOf_eq_spec (f : Format) (a b : BitVec f.width) :
    FDivV3.resSignOf f a b = FDivV3.specSignOf f a b := rfl

/-- The rounding increment of the normal path agrees with the mathematical
rounding decision. -/
theorem FDivV3.incrementOf_normal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hsub : FDivV3.outputSubnormal f a b = false) :
    FDivV3.incrementOf f a b rm =
      FDivV2.roundIncrementBool rm (FDivV3.specSignOf f a b)
        (FDivV3.manActual f b) (FDivV3.specQ f a b)
        (FDivV3.specRem f a b) := by
  have hsub_not : ¬ (FDivV3.outputSubnormal f a b = true) := by
    rw [hsub]
    simp
  have hB := FDivV3.manActual_pos f hf b hb
  have hrem := FDivV3.specRem_lt f hf a b ha hb
  unfold FDivV3.incrementOf
  rw [FDivV3.resSignOf_eq_spec]
  have hman : FDivV3.resManAfterShift f a b = FDivV3.step3Man f a b := by
    unfold FDivV3.resManAfterShift
    rw [ite_eq_right hsub_not]
  have hrb : FDivV3.roundBitAfterShift f a b = FDivV3.oldRoundBit f a b := by
    unfold FDivV3.roundBitAfterShift
    rw [ite_eq_right hsub_not]
  have hsb : FDivV3.stickyBitAfterShift f a b = FDivV3.oldStickyBit f a b := by
    unfold FDivV3.stickyBitAfterShift
    rw [ite_eq_right hsub_not]
  rw [hman, hrb, hsb, FDivV3.oldRoundBit_eq f hf a b ha hb,
    FDivV3.oldStickyBit_eq f hf a b ha hb, FDivV3.step3ManLsb_eq f hf a b ha hb]
  exact FDivV2.roundingLogic_eq rm (FDivV3.specSignOf f a b)
    (FDivV3.manActual f b) (FDivV3.specQ f a b) (FDivV3.specRem f a b)
    hB hrem

/-- The normal-path rounding increment as a natural number matches the
specification's `normalIncrement`. -/
theorem FDivV3.incrementNat_eq_normal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hsub : FDivV3.outputSubnormal f a b = false) :
    (if FDivV3.incrementOf f a b rm then 1 else 0) =
      FDivV3.normalIncrement f a b rm := by
  rw [FDivV3.incrementOf_normal f hf a b ha hb rm hsub]
  unfold FDivV3.normalIncrement FDivV2.roundIncrement
  rfl

/-- `(decide (rem ≠ 0) || decide (low ≠ 0))` says that `low * B + rem` is
nonzero. -/
theorem FDivV3.or_nonzero_add_mul_eq (B low rem : Nat) (hB : 0 < B) :
    (decide (rem ≠ 0) || decide (low ≠ 0))
      = decide (low * B + rem ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h hsum
    rcases h with hr | hl
    · have : rem = 0 := by
        have hle : rem ≤ low * B + rem := Nat.le_add_left _ _
        omega
      exact hr this
    · have hpos : 0 < low * B :=
        Nat.mul_pos (Nat.pos_of_ne_zero hl) hB
      omega
  · intro hsum
    by_cases hl : low = 0
    · have hr : rem ≠ 0 := by
        intro hr
        apply hsum
        rw [hl, hr, Nat.zero_mul, Nat.zero_add]
      exact Or.inl hr
    · exact Or.inr hl

/-- Multiplication by `B` rewrites with one subtracted unit. -/
theorem FDivV3.mul_eq_pred_mul_add (n B : Nat) (hn : 1 ≤ n) :
    n * B = (n - 1) * B + B := by
  calc
    n * B = ((n - 1) + 1) * B := by
      congr 1
      omega
    _ = (n - 1) * B + 1 * B := Nat.add_mul _ _ _
    _ = (n - 1) * B + B := by rw [Nat.one_mul]

/-- `2 ≤ 2^r` for `r ≥ 1`. -/
theorem FDivV3.two_le_two_pow (r : Nat) (hr : 1 ≤ r) : 2 ≤ 2 ^ r := by
  have h := Nat.pow_le_pow_right (by omega : 0 < 2) hr
  simpa using h

/-- The low bit of the shifted quotient is `q % 2^(r-1)`, which agrees with
the low bits of `q % 2^r`. -/
theorem FDivV3.sub_low_mod_half (q r : Nat) (hr : 1 ≤ r) :
    q % 2 ^ (r - 1) = (q % 2 ^ r) % 2 ^ (r - 1) := by
  have hpow : 2 ^ r = 2 ^ (r - 1) * 2 := by
    calc
      2 ^ r = 2 ^ ((r - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
  rw [hpow]
  exact (Nat.mod_mul_right_mod q (2 ^ (r - 1)) 2).symm

/-- The shifted round bit is exactly the comparison of the subnormal rounding
remainder with half its scaled denominator. -/
theorem FDivV3.sub_round_eq (B q rem r : Nat) (_hB : 0 < B)
    (hrem : rem < B) (hr : 1 ≤ r) :
    decide (B * 2 ^ r ≤ 2 * ((q % 2 ^ r) * B + rem))
      = decide (2 ^ (r - 1) ≤ q % 2 ^ r) := by
  let half := 2 ^ (r - 1)
  let low := q % 2 ^ r
  let T := low * B + rem
  have hhalf_pos : 0 < half := Nat.two_pow_pos _
  have hpow : 2 ^ r = 2 * half := by
    dsimp [half]
    calc
      2 ^ r = 2 ^ ((r - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
      _ = 2 * 2 ^ (r - 1) := Nat.mul_comm _ _
  have hlow_lt : low < 2 * half := by
    dsimp [low]
    rw [← hpow]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hD : B * 2 ^ r = 2 * (half * B) := by
    rw [hpow]
    ac_rfl
  change decide (B * 2 ^ r ≤ 2 * T) = decide (half ≤ low)
  by_cases hle : half ≤ low
  · have h1 : half * B ≤ low * B := Nat.mul_le_mul_right B hle
    have h2 : low * B ≤ T := Nat.le_add_right _ _
    have hprop : B * 2 ^ r ≤ 2 * T := by
      rw [hD]
      exact Nat.mul_le_mul_left 2 (Nat.le_trans h1 h2)
    rw [decide_eq_true hprop, decide_eq_true hle]
  · have hlt : low < half := by omega
    have hT : T < half * B := by
      have h1 : low * B ≤ (half - 1) * B :=
        Nat.mul_le_mul_right B (by omega)
      have hsplit := FDivV3.mul_eq_pred_mul_add half B (by omega)
      dsimp [T]
      omega
    have hnot : ¬ B * 2 ^ r ≤ 2 * T := by
      rw [hD]
      have h2T : 2 * T < 2 * (half * B) :=
        Nat.mul_lt_mul_of_pos_left hT (by omega)
      omega
    rw [decide_eq_false hnot, decide_eq_false hle]

/-- The shifted sticky bit exactly says that twice the subnormal rounding
remainder is nonzero modulo the scaled denominator. -/
theorem FDivV3.sub_sticky_eq (B q rem r : Nat) (hB : 0 < B)
    (hrem : rem < B) (hr : 1 ≤ r) :
    (decide (rem ≠ 0) || decide (q % 2 ^ (r - 1) ≠ 0))
      = decide (2 * ((q % 2 ^ r) * B + rem) % (B * 2 ^ r) ≠ 0) := by
  let half := 2 ^ (r - 1)
  let low := q % 2 ^ r
  let T := low * B + rem
  have hhalf_pos : 0 < half := Nat.two_pow_pos _
  have h2pow : 2 ≤ 2 ^ r := FDivV3.two_le_two_pow r hr
  have hpow : 2 ^ r = 2 * half := by
    dsimp [half]
    calc
      2 ^ r = 2 ^ ((r - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
      _ = 2 * 2 ^ (r - 1) := Nat.mul_comm _ _
  have hlow_lt : low < 2 * half := by
    dsimp [low]
    rw [← hpow]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hD : B * 2 ^ r = 2 * (half * B) := by
    rw [hpow]
    ac_rfl
  have hqmod : q % 2 ^ (r - 1) = low % half := by
    have h := FDivV3.sub_low_mod_half q r hr
    simpa [low, half] using h
  have hBpos : 0 < B * 2 ^ r := Nat.mul_pos hB (Nat.two_pow_pos _)
  have h2BleD : 2 * B ≤ B * 2 ^ r := by
    have h := Nat.mul_le_mul_left B h2pow
    simpa [Nat.mul_comm] using h
  rw [hqmod]
  change (decide (rem ≠ 0) || decide (low % half ≠ 0))
    = decide (2 * T % (B * 2 ^ r) ≠ 0)
  by_cases hlt : low < half
  · -- below half: `2 * T < D`, so the modulo is `2 * T`.
    have hlmod : low % half = low := Nat.mod_eq_of_lt hlt
    rw [hlmod]
    have hT : T < half * B := by
      have h1 : low * B ≤ (half - 1) * B :=
        Nat.mul_le_mul_right B (by omega)
      have hsplit := FDivV3.mul_eq_pred_mul_add half B (by omega)
      dsimp [T]
      omega
    have hmod : 2 * T % (B * 2 ^ r) = 2 * T := by
      rw [hD]
      apply Nat.mod_eq_of_lt
      exact Nat.mul_lt_mul_of_pos_left hT (by omega)
    rw [hmod]
    rw [FDivV3.or_nonzero_add_mul_eq B low rem hB]
    apply decide_eq_decide.mpr
    dsimp [T]
    omega
  · by_cases heq : low = half
    · -- exactly half: modulo is `2 * rem`.
      have hlmod : low % half = 0 := by rw [heq, Nat.mod_self]
      rw [hlmod]
      have h2remlt : 2 * rem < B * 2 ^ r := by
        have h1 : 2 * rem < 2 * B := by omega
        omega
      have h2T : 2 * T = B * 2 ^ r + 2 * rem := by
        dsimp [T]
        rw [heq]
        calc
          2 * (half * B + rem) = 2 * (half * B) + 2 * rem :=
            Nat.mul_add 2 (half * B) rem
          _ = B * 2 ^ r + 2 * rem := by rw [hD]
      have hmod : 2 * T % (B * 2 ^ r) = 2 * rem := by
        rw [h2T]
        have h := Nat.add_mod (B * 2 ^ r) (2 * rem) (B * 2 ^ r)
        rw [Nat.mod_self, Nat.zero_add] at h
        rw [h, Nat.mod_mod, Nat.mod_eq_of_lt h2remlt]
      rw [hmod]
      have hleft : (decide (rem ≠ 0) || decide (0 ≠ 0))
          = decide (rem ≠ 0) := by
        by_cases hr0 : rem = 0 <;> simp [hr0]
      rw [hleft]
      by_cases hr0 : rem = 0
      · simp [hr0]
      · have h2rne : 2 * rem ≠ 0 := by omega
        simp [hr0, h2rne]
    · -- above half: modulo is `2 * T - D`, strictly between `0` and `D`.
      have hgt : half < low := by omega
      have hlmod : low % half = low - half := by
        have hle : half ≤ low := by omega
        have hsub : low - half < half := by omega
        calc
          low % half = (low - half) % half := by
            rw [Nat.mod_eq_sub_mod hle]
          _ = low - half := Nat.mod_eq_of_lt hsub
      rw [hlmod]
      have hlow_ne : low - half ≠ 0 := by omega
      have hleft : (decide (rem ≠ 0) || decide (low - half ≠ 0)) = true := by
        rw [decide_eq_true hlow_ne]
        simp
      rw [hleft]
      have hRlt : 2 * (low - half) * B + 2 * rem < B * 2 ^ r := by
        have hcoef : 2 * (low - half) ≤ 2 * (half - 1) := by omega
        have h2 : 2 * (low - half) * B ≤ 2 * (half - 1) * B :=
          Nat.mul_le_mul_right B hcoef
        have hsplit : (2 * half) * B = 2 * (half - 1) * B + 2 * B := by
          calc
            (2 * half) * B = (2 * (half - 1) + 2) * B := by
              congr 1
              omega
            _ = (2 * (half - 1)) * B + 2 * B := Nat.add_mul _ _ _
            _ = 2 * (half - 1) * B + 2 * B := by rw [Nat.mul_assoc]
        have hD' : B * 2 ^ r = (2 * half) * B := by
          rw [hD]
          ac_rfl
        rw [hD', hsplit]
        have h2rem : 2 * rem < 2 * B := by omega
        omega
      have h2T : 2 * T = B * 2 ^ r
          + (2 * (low - half) * B + 2 * rem) := by
        have hlowB : low * B = half * B + (low - half) * B := by
          calc
            low * B = (half + (low - half)) * B := by
              congr 1
              omega
            _ = half * B + (low - half) * B := Nat.add_mul _ _ _
        dsimp [T]
        rw [hlowB]
        calc
          2 * (half * B + (low - half) * B + rem)
              = 2 * ((half * B + (low - half) * B) + rem) := rfl
          _ = 2 * (half * B + (low - half) * B) + 2 * rem := by
                rw [Nat.mul_add]
          _ = (2 * (half * B) + 2 * ((low - half) * B)) + 2 * rem := by
                rw [Nat.mul_add]
          _ = 2 * (half * B)
                + (2 * (low - half) * B + 2 * rem) := by
                rw [← Nat.mul_assoc 2 (low - half) B]
                ac_rfl
          _ = B * 2 ^ r
                + (2 * (low - half) * B + 2 * rem) := by
                rw [hD]
      have hRpos : 0 < 2 * (low - half) * B + 2 * rem := by
        have hk : 0 < low - half := by omega
        have h2k : 0 < 2 * (low - half) := by omega
        have hB2 : 0 < 2 * (low - half) * B := Nat.mul_pos h2k hB
        omega
      have hmod : 2 * T % (B * 2 ^ r)
          = 2 * (low - half) * B + 2 * rem := by
        rw [h2T]
        have h := Nat.add_mod (B * 2 ^ r)
          (2 * (low - half) * B + 2 * rem) (B * 2 ^ r)
        rw [Nat.mod_self, Nat.zero_add] at h
        rw [h, Nat.mod_mod, Nat.mod_eq_of_lt hRlt]
      rw [hmod, decide_eq_true (by omega : 2 * (low - half) * B + 2 * rem ≠ 0)]

/-- The right shift for a subnormal result is at least one. -/
theorem FDivV3.rightShift_pos (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : FDivV3.outputSubnormal f a b = true) :
    1 ≤ FDivV3.rightShift f a b := by
  have hsub_spec : FDivV3.specSubnormal f a b = true := by
    rw [← FDivV3.outputSubnormal_eq_spec f hf a b ha hb]
    exact hsub
  have hlt : FDivV3.specExpAdj f a b < (f.eMin : Int) :=
    of_decide_eq_true hsub_spec
  have hpos : (0 : Int) < (f.eMin : Int) - FDivV3.specExpAdj f a b := by
    omega
  rw [FDivV3.rightShift_eq_spec f hf a b ha hb]
  unfold FDivV3.specShift
  rw [ite_eq_left hsub_spec]
  have hto : (((f.eMin : Int) - FDivV3.specExpAdj f a b).toNat : Int) =
      (f.eMin : Int) - FDivV3.specExpAdj f a b :=
    Int.toNat_of_nonneg (by omega)
  by_cases hzero : ((f.eMin : Int) - FDivV3.specExpAdj f a b).toNat = 0
  · rw [hzero] at hto
    simp at hto
    omega
  · omega

/-- The `(r-1)`-th bit of `q` is set exactly when `q % 2^r` reaches
`2^(r-1)`. -/
theorem FDivV3.div_mod_two_bit_eq (q r : Nat) (hr : 1 ≤ r) :
    decide (q / 2 ^ (r - 1) % 2 = 1)
      = decide (2 ^ (r - 1) ≤ q % 2 ^ r) := by
  let half := 2 ^ (r - 1)
  have hpow : 2 ^ r = half * 2 := by
    dsimp [half]
    calc
      2 ^ r = 2 ^ ((r - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
  let bit := q / half % 2
  have hbitlt : bit < 2 := Nat.mod_lt _ (by omega)
  have hmod := Nat.mod_mul (a := half) (b := 2) (x := q)
  rw [← hpow] at hmod
  change decide (bit = 1) = decide (half ≤ q % 2 ^ r)
  have hlowlt : q % half < half := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases hb : bit = 1
  · have hge : half ≤ q % 2 ^ r := by
      rw [hmod]
      have hbit' : q / half % 2 = 1 := hb
      rw [hbit']
      omega
    rw [decide_eq_true hb, decide_eq_true hge]
  · have hb0 : bit = 0 := by omega
    have hlt : q % 2 ^ r < half := by
      rw [hmod]
      have hbit' : q / half % 2 = 0 := hb0
      rw [hbit', Nat.mul_zero, Nat.add_zero]
      exact hlowlt
    have hnot : ¬ half ≤ q % 2 ^ r := by omega
    rw [decide_eq_false hb, decide_eq_false hnot]

/-- A shifted subnormal mantissa is below `2^mBits`. -/
theorem FDivV3.specSubMan_lt (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : FDivV3.outputSubnormal f a b = true) :
    FDivV3.specSubMan f a b < 2 ^ f.mBits := by
  have hsub_spec : FDivV3.specSubnormal f a b = true := by
    rw [← FDivV3.outputSubnormal_eq_spec f hf a b ha hb]
    exact hsub
  have hr : 1 ≤ FDivV3.specShift f a b := by
    rw [← FDivV3.rightShift_eq_spec f hf a b ha hb]
    exact FDivV3.rightShift_pos f hf a b ha hb hsub
  have hq := (FDivV3.specQ_bounds f hf a b ha hb).2
  have hpowge : 2 ≤ 2 ^ FDivV3.specShift f a b :=
    FDivV3.two_le_two_pow _ hr
  unfold FDivV3.specSubMan
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  have hmul : 2 ^ f.mBits * 2 ≤ 2 ^ f.mBits * 2 ^ FDivV3.specShift f a b :=
    Nat.mul_le_mul_left _ hpowge
  have h2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
  omega

/-- The subnormal rounding remainder is below the scaled denominator. -/
theorem FDivV3.specSubRem_lt (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV3.specSubRem f a b < FDivV3.specSubDen f a b := by
  have hB := FDivV3.manActual_pos f hf b hb
  have hrem := FDivV3.specRem_lt f hf a b ha hb
  have hmodlt : FDivV3.specQ f a b % 2 ^ FDivV3.specShift f a b
      < 2 ^ FDivV3.specShift f a b :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpowpos : 1 ≤ 2 ^ FDivV3.specShift f a b :=
    Nat.one_le_two_pow
  have h1 : (FDivV3.specQ f a b % 2 ^ FDivV3.specShift f a b)
        * FDivV3.manActual f b
      ≤ (2 ^ FDivV3.specShift f a b - 1) * FDivV3.manActual f b :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (FDivV3.specQ f a b % 2 ^ FDivV3.specShift f a b)
        * FDivV3.manActual f b + FDivV3.specRem f a b
      < (FDivV3.specQ f a b % 2 ^ FDivV3.specShift f a b)
        * FDivV3.manActual f b + FDivV3.manActual f b :=
    Nat.add_lt_add_left hrem _
  have h3 : (FDivV3.specQ f a b % 2 ^ FDivV3.specShift f a b)
        * FDivV3.manActual f b + FDivV3.manActual f b
      ≤ (2 ^ FDivV3.specShift f a b - 1) * FDivV3.manActual f b
        + FDivV3.manActual f b :=
    Nat.add_le_add_right h1 _
  have h4 : (2 ^ FDivV3.specShift f a b - 1) * FDivV3.manActual f b
        + FDivV3.manActual f b
      = 2 ^ FDivV3.specShift f a b * FDivV3.manActual f b :=
    (FDivV3.mul_eq_pred_mul_add
      (2 ^ FDivV3.specShift f a b) (FDivV3.manActual f b) hpowpos).symm
  have h5 : 2 ^ FDivV3.specShift f a b * FDivV3.manActual f b
      = FDivV3.manActual f b * 2 ^ FDivV3.specShift f a b :=
    Nat.mul_comm _ _
  unfold FDivV3.specSubRem FDivV3.specSubDen
  rw [h4, h5] at h3
  exact Nat.lt_of_lt_of_le h2 h3

/-- The mantissa after subnormal alignment has value `specSubMan`. -/
theorem FDivV3.resManAfterShift_toNat_subnormal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : FDivV3.outputSubnormal f a b = true) :
    (FDivV3.resManAfterShift f a b).toNat = FDivV3.specSubMan f a b := by
  unfold FDivV3.resManAfterShift
  rw [ite_eq_left hsub]
  rw [BitVec.toNat_ofNat]
  rw [FDivV3.normalizedQ_eq_specQ f hf a b ha hb]
  rw [FDivV3.rightShift_eq_spec f hf a b ha hb]
  unfold FDivV3.specSubMan
  exact Nat.mod_eq_of_lt (FDivV3.specSubMan_lt f hf a b ha hb hsub)

/-- The rounding increment of the subnormal/zero path agrees with the
mathematical rounding decision. -/
theorem FDivV3.incrementOf_subnormal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hsub : FDivV3.outputSubnormal f a b = true) :
    FDivV3.incrementOf f a b rm =
      FDivV2.roundIncrementBool rm (FDivV3.specSignOf f a b)
        (FDivV3.specSubDen f a b) (FDivV3.specSubMan f a b)
        (FDivV3.specSubRem f a b) := by
  let B := FDivV3.manActual f b
  let q := FDivV3.specQ f a b
  let rem := FDivV3.specRem f a b
  let r := FDivV3.rightShift f a b
  have hB : 0 < B := FDivV3.manActual_pos f hf b hb
  have hrem : rem < B := FDivV3.specRem_lt f hf a b ha hb
  have hr : 1 ≤ r := FDivV3.rightShift_pos f hf a b ha hb hsub
  have hshift : FDivV3.rightShift f a b = FDivV3.specShift f a b :=
    FDivV3.rightShift_eq_spec f hf a b ha hb
  have hqeq : FDivV3.normalizedQ f a b = q :=
    FDivV3.normalizedQ_eq_specQ f hf a b ha hb
  have hM : (FDivV3.resManAfterShift f a b).toNat =
      FDivV3.specSubMan f a b :=
    FDivV3.resManAfterShift_toNat_subnormal f hf a b ha hb hsub
  have hround : FDivV3.roundBitAfterShift f a b =
      decide (FDivV3.specSubDen f a b ≤ 2 * FDivV3.specSubRem f a b) := by
    unfold FDivV3.roundBitAfterShift
    rw [ite_eq_left hsub]
    rw [hqeq, hshift]
    change decide (q / 2 ^ (FDivV3.specShift f a b - 1) % 2 = 1)
      = decide (FDivV3.manActual f b * 2 ^ FDivV3.specShift f a b
        ≤ 2 * ((q % 2 ^ FDivV3.specShift f a b)
          * FDivV3.manActual f b + rem))
    rw [FDivV3.div_mod_two_bit_eq q (FDivV3.specShift f a b) (by
      rw [← hshift]; exact hr)]
    rw [FDivV3.sub_round_eq B q rem (FDivV3.specShift f a b) hB hrem (by
      rw [← hshift]; exact hr)]
  have hsticky : FDivV3.stickyBitAfterShift f a b =
      decide (2 * FDivV3.specSubRem f a b
        % FDivV3.specSubDen f a b ≠ 0) := by
    unfold FDivV3.stickyBitAfterShift
    rw [ite_eq_left hsub]
    rw [hqeq, hshift]
    change (FDivV3.oldStickyBit f a b || FDivV3.oldRoundBit f a b
        || decide (q % 2 ^ (FDivV3.specShift f a b - 1) ≠ 0))
      = decide (2 * ((q % 2 ^ FDivV3.specShift f a b)
          * FDivV3.manActual f b + rem)
        % (FDivV3.manActual f b * 2 ^ FDivV3.specShift f a b) ≠ 0)
    rw [FDivV3.oldStickyBit_eq f hf a b ha hb,
      FDivV3.oldRoundBit_eq f hf a b ha hb]
    change (decide (2 * rem % B ≠ 0) || decide (B ≤ 2 * rem)
        || decide (q % 2 ^ (FDivV3.specShift f a b - 1) ≠ 0))
      = decide (2 * ((q % 2 ^ FDivV3.specShift f a b) * B + rem)
        % (B * 2 ^ FDivV3.specShift f a b) ≠ 0)
    rw [Bool.or_comm (decide (2 * rem % B ≠ 0))
      (decide (B ≤ 2 * rem))]
    rw [FDivV2.bool_nonzero B rem hB hrem]
    rw [FDivV3.sub_sticky_eq B q rem (FDivV3.specShift f a b) hB hrem (by
      rw [← hshift]; exact hr)]
  have hlsb : (FDivV3.resManAfterShift f a b).getLsbD 0 =
      decide (FDivV3.specSubMan f a b % 2 = 1) := by
    rw [FDivV2.getLsbD_zero_decide, hM]
  have hDpos : 0 < FDivV3.specSubDen f a b := by
    unfold FDivV3.specSubDen
    exact Nat.mul_pos hB (Nat.two_pow_pos _)
  have hTlt : FDivV3.specSubRem f a b < FDivV3.specSubDen f a b :=
    FDivV3.specSubRem_lt f hf a b ha hb
  unfold FDivV3.incrementOf
  rw [FDivV3.resSignOf_eq_spec, hround, hsticky, hlsb]
  exact FDivV2.roundingLogic_eq rm (FDivV3.specSignOf f a b)
    (FDivV3.specSubDen f a b) (FDivV3.specSubMan f a b)
    (FDivV3.specSubRem f a b) hDpos hTlt

/-- The subnormal-path rounding increment as a natural number matches the
specification's `subnormalIncrement`. -/
theorem FDivV3.incrementNat_eq_subnormal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hsub : FDivV3.outputSubnormal f a b = true) :
    (if FDivV3.incrementOf f a b rm then 1 else 0) =
      FDivV3.subnormalIncrement f a b rm := by
  rw [FDivV3.incrementOf_subnormal f hf a b ha hb rm hsub]
  unfold FDivV3.subnormalIncrement FDivV2.roundIncrement
  rfl


/-- The mantissa after subnormal alignment has value `specSubMan` or
`specQ - 2^mBits` depending on the output-subnormal branch. -/
theorem FDivV3.resManAfterShift_toNat_normal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : FDivV3.outputSubnormal f a b = false) :
    (FDivV3.resManAfterShift f a b).toNat =
      FDivV3.specQ f a b - 2 ^ f.mBits := by
  have hnot : ¬ (FDivV3.outputSubnormal f a b = true) := by
    rw [hsub]
    simp
  unfold FDivV3.resManAfterShift
  rw [ite_eq_right hnot]
  exact FDivV3.step3Man_toNat f hf a b ha hb

/-- Final mantissa equals the specification's mantissa on the normal path. -/
theorem FDivV3.resManFinalOf_eq_spec_normal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hsub : FDivV3.outputSubnormal f a b = false) :
    FDivV3.resManFinalOf f a b rm =
      BitVec.ofNat f.mBits (FDivV3.specMantNat f a b rm) := by
  have hsub_spec : FDivV3.specSubnormal f a b = false := by
    rw [← FDivV3.outputSubnormal_eq_spec f hf a b ha hb]
    exact hsub
  have hsub_spec_not : ¬ (FDivV3.specSubnormal f a b = true) := by
    rw [hsub_spec]
    simp
  have hq := FDivV3.specQ_bounds f hf a b ha hb
  let inc := FDivV3.normalIncrement f a b rm
  have hinc_le : inc ≤ 1 := by
    dsimp [inc]
    unfold FDivV3.normalIncrement FDivV2.roundIncrement
    split <;> omega
  have hM : (FDivV3.resManAfterShift f a b).toNat =
      FDivV3.specQ f a b - 2 ^ f.mBits :=
    FDivV3.resManAfterShift_toNat_normal f hf a b ha hb hsub
  have hinc : (if FDivV3.incrementOf f a b rm then 1 else 0) = inc :=
    FDivV3.incrementNat_eq_normal f hf a b ha hb rm hsub
  have hcarry : FDivV3.carryAfterPlusOf f a b rm =
      decide (FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1)) := by
    unfold FDivV3.carryAfterPlusOf
    rw [hM, hinc]
    apply decide_eq_decide.mpr
    constructor <;> intro h <;> omega
  have hspec : FDivV3.specMantNat f a b rm =
      if FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1) then 0
      else FDivV3.specQ f a b + inc - 2 ^ f.mBits := by
    unfold FDivV3.specMantNat
    rw [ite_eq_right hsub_spec_not]
  have hspec_lt : FDivV3.specMantNat f a b rm < 2 ^ f.mBits := by
    rw [hspec]
    by_cases hc : FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1)
    · rw [ite_eq_left hc]
      omega
    · rw [ite_eq_right hc]
      have hle : FDivV3.specQ f a b + inc ≤ 2 ^ (f.mBits + 1) := by
        have := hq.2
        omega
      omega
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hspec_lt]
  unfold FDivV3.resManFinalOf
  by_cases hc : FDivV3.carryAfterPlusOf f a b rm = true
  · have hprop : FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1) := by
      have := (Bool.eq_iff_iff.mp hcarry).mp hc
      exact of_decide_eq_true this
    rw [ite_eq_left hc, BitVec.toNat_ofNat, hspec, ite_eq_left hprop]
    simp
  · have hnot : ¬ (FDivV3.carryAfterPlusOf f a b rm = true) := hc
    rw [ite_eq_right hnot]
    have hMinc : (FDivV3.resManAfterShift f a b).toNat
        + (if FDivV3.incrementOf f a b rm then 1 else 0)
        = FDivV3.specQ f a b + inc - 2 ^ f.mBits := by
      rw [hM, hinc]
      have := hq.1
      omega
    have hMlt : FDivV3.specQ f a b + inc - 2 ^ f.mBits < 2 ^ f.mBits := by
      have hne : ¬ (FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1)) := by
        intro heq
        apply hnot
        rw [hcarry]
        exact decide_eq_true heq
      have hle : FDivV3.specQ f a b + inc ≤ 2 ^ (f.mBits + 1) := by
        have := hq.2
        omega
      omega
    rw [BitVec.toNat_ofNat, hMinc, Nat.mod_eq_of_lt hMlt]
    have hne : ¬ (FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1)) := by
      intro heq
      apply hnot
      rw [hcarry]
      exact decide_eq_true heq
    rw [hspec, ite_eq_right hne]

/-- Final mantissa equals the specification's mantissa on the subnormal/zero
path. -/
theorem FDivV3.resManFinalOf_eq_spec_subnormal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hsub : FDivV3.outputSubnormal f a b = true) :
    FDivV3.resManFinalOf f a b rm =
      BitVec.ofNat f.mBits (FDivV3.specMantNat f a b rm) := by
  have hsub_spec : FDivV3.specSubnormal f a b = true := by
    rw [← FDivV3.outputSubnormal_eq_spec f hf a b ha hb]
    exact hsub
  have hM : (FDivV3.resManAfterShift f a b).toNat =
      FDivV3.specSubMan f a b :=
    FDivV3.resManAfterShift_toNat_subnormal f hf a b ha hb hsub
  let inc := FDivV3.subnormalIncrement f a b rm
  have hinc_le : inc ≤ 1 := by
    dsimp [inc]
    unfold FDivV3.subnormalIncrement FDivV2.roundIncrement
    split <;> omega
  have hinc : (if FDivV3.incrementOf f a b rm then 1 else 0) = inc :=
    FDivV3.incrementNat_eq_subnormal f hf a b ha hb rm hsub
  have hcarry : FDivV3.carryAfterPlusOf f a b rm =
      decide (FDivV3.specSubMan f a b + inc = 2 ^ f.mBits) := by
    unfold FDivV3.carryAfterPlusOf
    rw [hM, hinc]
  have hspec : FDivV3.specMantNat f a b rm =
      if FDivV3.specSubMan f a b + inc = 2 ^ f.mBits then 0
      else FDivV3.specSubMan f a b + inc := by
    unfold FDivV3.specMantNat
    rw [ite_eq_left hsub_spec]
  have hsubMan_lt := FDivV3.specSubMan_lt f hf a b ha hb hsub
  have hspec_lt : FDivV3.specMantNat f a b rm < 2 ^ f.mBits := by
    rw [hspec]
    by_cases hc : FDivV3.specSubMan f a b + inc = 2 ^ f.mBits
    · rw [ite_eq_left hc]
      omega
    · rw [ite_eq_right hc]
      omega
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hspec_lt]
  unfold FDivV3.resManFinalOf
  by_cases hc : FDivV3.carryAfterPlusOf f a b rm = true
  · have hprop : FDivV3.specSubMan f a b + inc = 2 ^ f.mBits := by
      have := (Bool.eq_iff_iff.mp hcarry).mp hc
      exact of_decide_eq_true this
    rw [ite_eq_left hc, BitVec.toNat_ofNat, hspec, ite_eq_left hprop]
    simp
  · have hnot : ¬ (FDivV3.carryAfterPlusOf f a b rm = true) := hc
    rw [ite_eq_right hnot]
    have hMinc : (FDivV3.resManAfterShift f a b).toNat
        + (if FDivV3.incrementOf f a b rm then 1 else 0)
        = FDivV3.specSubMan f a b + inc := by
      rw [hM, hinc]
    have hMlt : FDivV3.specSubMan f a b + inc < 2 ^ f.mBits := by
      have hne : ¬ (FDivV3.specSubMan f a b + inc = 2 ^ f.mBits) := by
        intro heq
        apply hnot
        rw [hcarry]
        exact decide_eq_true heq
      omega
    rw [BitVec.toNat_ofNat, hMinc, Nat.mod_eq_of_lt hMlt]
    have hne : ¬ (FDivV3.specSubMan f a b + inc = 2 ^ f.mBits) := by
      intro heq
      apply hnot
      rw [hcarry]
      exact decide_eq_true heq
    rw [hspec, ite_eq_right hne]

/-- The final biased exponent field equals the specification's exponent
field, including the subnormal-to-normal rounding promotion. -/
theorem FDivV3.resExpOf_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV3.resExpOf f a b rm =
      BitVec.ofNat f.eBits (FDivV3.specExp f a b rm) := by
  have hout := FDivV3.outputSubnormal_eq_spec f hf a b ha hb
  by_cases hsub : FDivV3.outputSubnormal f a b = true
  · have hsub_spec : FDivV3.specSubnormal f a b = true := by
      rw [← hout]
      exact hsub
    let inc := FDivV3.subnormalIncrement f a b rm
    have hinc_le : inc ≤ 1 := by
      dsimp [inc]
      unfold FDivV3.subnormalIncrement FDivV2.roundIncrement
      split <;> omega
    have hM := FDivV3.resManAfterShift_toNat_subnormal f hf a b ha hb hsub
    have hinc : (if FDivV3.incrementOf f a b rm then 1 else 0) = inc :=
      FDivV3.incrementNat_eq_subnormal f hf a b ha hb rm hsub
    have hcarry : FDivV3.carryAfterPlusOf f a b rm =
        decide (FDivV3.specSubMan f a b + inc = 2 ^ f.mBits) := by
      unfold FDivV3.carryAfterPlusOf
      rw [hM, hinc]
    have hmodel : FDivV3.resExpOf f a b rm =
        BitVec.ofNat f.eBits
          (((-(f.bias : Int))
            + (if FDivV3.carryAfterPlusOf f a b rm then (1 : Int) else 0)
            + (f.bias : Int)).toNat) := by
      unfold FDivV3.resExpOf FDivV3.expDivAdjAfterPlus
        FDivV3.expDivAdjAfterShift
      rw [ite_eq_left hsub]
    have hspec : FDivV3.specExp f a b rm =
        if FDivV3.carryAfterPlusOf f a b rm then 1 else 0 := by
      unfold FDivV3.specExp
      rw [ite_eq_left hsub_spec]
      dsimp only
      by_cases hc : FDivV3.carryAfterPlusOf f a b rm = true
      · have hprop : FDivV3.specSubMan f a b + inc = 2 ^ f.mBits := by
          have := (Bool.eq_iff_iff.mp hcarry).mp hc
          exact of_decide_eq_true this
        have hprop_inc : FDivV3.specSubMan f a b
            + FDivV3.subnormalIncrement f a b rm = 2 ^ f.mBits := hprop
        rw [ite_eq_left hprop_inc]
        -- need match the if condition in target
        have hc' : (FDivV3.carryAfterPlusOf f a b rm = true) := hc
        simp [hc']
      · have hprop : FDivV3.specSubMan f a b + inc ≠ 2 ^ f.mBits := by
          intro heq
          apply hc
          rw [hcarry]
          exact decide_eq_true heq
        have hprop_inc : FDivV3.specSubMan f a b
            + FDivV3.subnormalIncrement f a b rm ≠ 2 ^ f.mBits := hprop
        rw [ite_eq_right hprop_inc]
        have hnot : ¬ (FDivV3.carryAfterPlusOf f a b rm = true) := hc
        have hc' : (FDivV3.carryAfterPlusOf f a b rm = true) = False := by
          simp [hc]
        simp [hc']
    rw [hmodel, hspec]
    by_cases hc : FDivV3.carryAfterPlusOf f a b rm = true
    · have hval : (-(f.bias : Int)) + (1 : Int) + (f.bias : Int) = 1 := by omega
      rw [ite_eq_left hc, ite_eq_left hc]
      rw [hval]
      rfl
    · have hval : (-(f.bias : Int)) + (0 : Int) + (f.bias : Int) = 0 := by omega
      have hnot : ¬ (FDivV3.carryAfterPlusOf f a b rm = true) := hc
      rw [ite_eq_right hc, ite_eq_right hc]
      rw [hval]
      rfl
  · have hsub_false : FDivV3.outputSubnormal f a b = false :=
      Bool.eq_false_iff.mpr hsub
    have hsub_spec_false : FDivV3.specSubnormal f a b = false := by
      rw [← hout]
      exact hsub_false
    have hsub_spec_not : ¬ (FDivV3.specSubnormal f a b = true) :=
      Bool.eq_false_iff.mp hsub_spec_false
    have hsub_not : ¬ (FDivV3.outputSubnormal f a b = true) := hsub
    have hq := FDivV3.specQ_bounds f hf a b ha hb
    let inc := FDivV3.normalIncrement f a b rm
    have hinc_le : inc ≤ 1 := by
      dsimp [inc]
      unfold FDivV3.normalIncrement FDivV2.roundIncrement
      split <;> omega
    have hM := FDivV3.resManAfterShift_toNat_normal f hf a b ha hb hsub_false
    have hinc : (if FDivV3.incrementOf f a b rm then 1 else 0) = inc :=
      FDivV3.incrementNat_eq_normal f hf a b ha hb rm hsub_false
    have hcarry : FDivV3.carryAfterPlusOf f a b rm =
        decide (FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1)) := by
      unfold FDivV3.carryAfterPlusOf
      rw [hM, hinc]
      apply decide_eq_decide.mpr
      constructor <;> intro h <;> omega
    have hcarryInt :
        (if FDivV3.carryAfterPlusOf f a b rm then (1 : Int) else 0)
          = (if FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1)
              then (1 : Int) else 0) := by
      by_cases hc : FDivV3.carryAfterPlusOf f a b rm = true
      · have hprop : FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1) := by
          have := (Bool.eq_iff_iff.mp hcarry).mp hc
          exact of_decide_eq_true this
        rw [ite_eq_left hc, ite_eq_left hprop]
      · have hnot : ¬ (FDivV3.carryAfterPlusOf f a b rm = true) := hc
        have hprop : ¬ (FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1)) := by
          intro heq
          apply hc
          rw [hcarry]
          exact decide_eq_true heq
        rw [ite_eq_right hnot, ite_eq_right hprop]
    have hmodel : FDivV3.resExpOf f a b rm =
        BitVec.ofNat f.eBits
          ((FDivV3.specExpAdj f a b
            + (if FDivV3.carryAfterPlusOf f a b rm then (1 : Int) else 0)
            + (f.bias : Int)).toNat) := by
      unfold FDivV3.resExpOf FDivV3.expDivAdjAfterPlus
        FDivV3.expDivAdjAfterShift
      rw [ite_eq_right hsub_not, FDivV3.expAdj_eq_spec f hf a b ha hb]
    have hspec : FDivV3.specExp f a b rm =
        (FDivV3.specExpAdj f a b
          + (if FDivV3.specQ f a b + inc = 2 ^ (f.mBits + 1)
              then (1 : Int) else 0)
          + (f.bias : Int)).toNat := by
      unfold FDivV3.specExp
      rw [ite_eq_right hsub_spec_not]
    rw [hmodel, hspec, hcarryInt]

/-- Final mantissa equality across both the normal and subnormal paths. -/
theorem FDivV3.resManFinalOf_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV3.resManFinalOf f a b rm =
      BitVec.ofNat f.mBits (FDivV3.specMantNat f a b rm) := by
  by_cases hsub : FDivV3.outputSubnormal f a b = true
  · exact FDivV3.resManFinalOf_eq_spec_subnormal f hf a b ha hb rm hsub
  · have hfalse : FDivV3.outputSubnormal f a b = false :=
      Bool.eq_false_iff.mpr hsub
    exact FDivV3.resManFinalOf_eq_spec_normal f hf a b ha hb rm hfalse

/-- FDivV3 computes the correctly rounded quotient of finite nonzero normal or
subnormal operands on its no-overflow domain, and clears all exception flags. -/
theorem FDivV3_correct : FDivV3_correct_statement := by
  unfold FDivV3_correct_statement
  intro f hf a b rm tm _hfit ha hb _hover
  have hman := FDivV3.resManFinalOf_eq_spec f hf a b ha hb rm
  have hexp := FDivV3.resExpOf_eq_spec f hf a b ha hb rm
  have hsign : BitVec.ofBool (FDivV3.resSignOf f a b) =
      BitVec.ofBool (FDivV3.specSignOf f a b) := rfl
  unfold FDivV3 FDivV3.spec
  rw [hman, hexp, hsign]

end Fpu
