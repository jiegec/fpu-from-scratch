import Fpu.FDiv.Impl.FDivV2
import Fpu.FDiv.Spec.FDivV2Spec
import Fpu.FDiv.Proof.FDivV1Proof
import Fpu.BasicLemmas
import Lean.Elab.Tactic.Omega

/-!
# Correctness of FDivV2

The proof follows the implementation stages: the restoring-division quotient,
the normalized truncation, the round/sticky bits, the rounding increment and
carry, and finally the biased exponent and packed result.
-/

namespace Fpu

/-- The remainder after the restoring-division loop is the remainder of the
scaled dividend modulo the divisor. -/
theorem FDivV2.divLoop_remainder (b : Nat) (hb : 0 < b)
    (n r q : Nat) (hr : r < b) :
    (FDivV1.divLoop b n r q).1 = ((q * b + r) * 2 ^ n) % b := by
  have hspec := FDivV1.divLoop_spec b hb n r q hr
  have hval : (q * b + r) * 2 ^ n =
      (FDivV1.divLoop b n r q).2 * b + (FDivV1.divLoop b n r q).1 :=
    hspec.2.symm
  rw [hval, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hspec.1]

/-- The `(mBits + 3)`-bit quotient word is `floor(A * 2^(mBits+2) / B)`. -/
theorem FDivV2.quotient_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    FDivV2.quotient f a b =
      FDivV2.significand f a * 2 ^ (f.mBits + 2)
        / FDivV2.significand f b := by
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf a
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf b
  have hBpos : 0 < B := by omega
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2 : 2 ^ f.mBits * 2 ≤ B * 2 :=
      Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by
      simpa [hp] using hA.2
    omega
  have hquot : FDivV2.quotient f a b =
      ((if (if B ≤ A then (A - B, true) else (A, false)).2 then 1 else 0)
        * B
      + (if B ≤ A then (A - B, true) else (A, false)).1)
      * 2 ^ (f.mBits + 2) / B := by
    unfold FDivV2.quotient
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
theorem FDivV2.quotient_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    2 ^ (f.mBits + 1) ≤ FDivV2.quotient f a b ∧
      FDivV2.quotient f a b < 2 ^ (f.mBits + 3) := by
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf a
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf b
  have hBpos : 0 < B := by omega
  constructor
  · rw [FDivV2.quotient_eq f hf a b, Nat.le_div_iff_mul_le hBpos]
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
  · rw [FDivV2.quotient_eq f hf a b, Nat.div_lt_iff_lt_mul hBpos]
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
theorem FDivV2.msb_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    FDivV2.msb f a b = decide (FDivV2.significand f b ≤ FDivV2.significand f a) := by
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  let Q := FDivV2.quotient f a b
  have hQ : 2 ^ (f.mBits + 1) ≤ Q ∧ Q < 2 ^ (f.mBits + 3) :=
    FDivV2.quotient_bounds f hf a b
  have hQeq : Q = A * 2 ^ (f.mBits + 2) / B := by
    dsimp [Q, A, B]
    exact FDivV2.quotient_eq f hf a b
  have hBpos : 0 < B := by
    have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
      FDivV1.significand_bounds f hf b
    omega
  have hQlt : Q < 2 ^ (f.mBits + 3) := hQ.2
  have hq : (BitVec.ofNat (f.mBits + 3) Q).toNat = Q := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hQlt
  have hbit : FDivV2.msb f a b = true ↔ 2 ^ (f.mBits + 2) ≤ Q := by
    unfold FDivV2.msb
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
theorem FDivV2.specQ_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    2 ^ f.mBits ≤ FDivV2.specQ f a b ∧
      FDivV2.specQ f a b < 2 ^ (f.mBits + 1) := by
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf a
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf b
  have hBpos : 0 < B := by omega
  have hqeq : FDivV2.specQ f a b =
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
theorem FDivV2.resManOf_toNat (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    (FDivV2.resManOf f a b).toNat =
      FDivV2.specQ f a b - 2 ^ f.mBits := by
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  let Q := FDivV2.quotient f a b
  let q := FDivV2.specQ f a b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf a
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf b
  have hBpos : 0 < B := by omega
  have hQ : 2 ^ (f.mBits + 1) ≤ Q ∧ Q < 2 ^ (f.mBits + 3) :=
    FDivV2.quotient_bounds f hf a b
  have hQlt : Q < 2 ^ (f.mBits + 3) := hQ.2
  have hQeq : Q = A * 2 ^ (f.mBits + 2) / B := by
    dsimp [Q, A, B]
    exact FDivV2.quotient_eq f hf a b
  have hq : 2 ^ f.mBits ≤ q ∧ q < 2 ^ (f.mBits + 1) :=
    FDivV2.specQ_bounds f hf a b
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
  have hmsb := FDivV2.msb_eq f hf a b
  by_cases hBA : B ≤ A
  · have hmsb_true : FDivV2.msb f a b = true := by
      rw [hmsb]
      exact decide_eq_true hBA
    have hq_eq : q = A * 2 ^ f.mBits / B := by
      rw [hqeq, ite_eq_left hBA]
    have hbit_true :
        (BitVec.ofNat (f.mBits + 3) (FDivV2.quotient f a b)).getLsbD
            (f.mBits + 2) = true := by
      simpa [FDivV2.msb] using hmsb_true
    have hres : FDivV2.resManOf f a b =
        (BitVec.ofNat (f.mBits + 3) Q).extractLsb' 2 f.mBits := by
      unfold FDivV2.resManOf
      dsimp only [Q]
      rw [ite_eq_left hbit_true]
    rw [hres, BitVec.extractLsb'_toNat, hqtoNat, Nat.shiftRight_eq_div_pow]
    change (Q / 2 ^ 2) % 2 ^ f.mBits = q - 2 ^ f.mBits
    have h2 : 2 ^ 2 = 4 := by rfl
    rw [h2, hQdiv4, ← hq_eq, hmod]
  · have hmsb_false : FDivV2.msb f a b = false := by
      rw [hmsb]
      exact decide_eq_false hBA
    have hq_eq : q = A * 2 ^ (f.mBits + 1) / B := by
      rw [hqeq, ite_eq_right hBA]
    have hbit_false :
        (BitVec.ofNat (f.mBits + 3) (FDivV2.quotient f a b)).getLsbD
            (f.mBits + 2) = false := by
      simpa [FDivV2.msb] using hmsb_false
    have hbit_not :
        ¬ ((BitVec.ofNat (f.mBits + 3) (FDivV2.quotient f a b)).getLsbD
            (f.mBits + 2) = true) := by
      rw [hbit_false]
      simp
    have hres : FDivV2.resManOf f a b =
        (BitVec.ofNat (f.mBits + 3) Q).extractLsb' 1 f.mBits := by
      unfold FDivV2.resManOf
      dsimp only [Q]
      rw [ite_eq_right hbit_not]
    rw [hres, BitVec.extractLsb'_toNat, hqtoNat, Nat.shiftRight_eq_div_pow]
    change (Q / 2 ^ 1) % 2 ^ f.mBits = q - 2 ^ f.mBits
    have h1 : 2 ^ 1 = 2 := by rfl
    rw [h1, hQdiv2, ← hq_eq, hmod]

/-- `(2*N)*2 = N*4` by associativity and commutativity. -/
theorem FDivV2.two_mul_mul_two (N : Nat) : (2 * N) * 2 = N * 4 := by
  calc
    (2 * N) * 2 = 2 * (N * 2) := Nat.mul_assoc 2 N 2
    _ = 2 * (2 * N) := by rw [Nat.mul_comm N 2]
    _ = (2 * 2) * N := (Nat.mul_assoc 2 2 N).symm
    _ = N * 4 := by rw [Nat.mul_comm (2 * 2) N]

/-- Dividing `2*N` by `B` separates the quotient and remainder of `N`. -/
theorem FDivV2.two_mul_div_eq (N B : Nat) (hB : 0 < B) :
    2 * N / B = 2 * (N / B) + 2 * (N % B) / B := by
  have h2N : 2 * N = 2 * (N % B) + (2 * (N / B)) * B := by
    have hN : N = B * (N / B) + N % B := (Nat.div_add_mod N B).symm
    calc
      2 * N = 2 * (B * (N / B) + N % B) := by
        exact congrArg (fun x => 2 * x) hN
      _ = 2 * (B * (N / B)) + 2 * (N % B) := by rw [Nat.mul_add]
      _ = 2 * (N % B) + (2 * (N / B)) * B := by ac_rfl
  calc
    2 * N / B = (2 * (N % B) + (2 * (N / B)) * B) / B := by rw [h2N]
    _ = 2 * (N % B) / B + 2 * (N / B) := by
      rw [Nat.add_mul_div_right _ _ hB]
    _ = 2 * (N / B) + 2 * (N % B) / B := Nat.add_comm _ _

/-- The low bit of `floor(2*N/B)` is the first fractional bit of `N/B`. -/
theorem FDivV2.two_mul_div_mod_two (N B : Nat) (hB : 0 < B) :
    (2 * N / B) % 2 = if B ≤ 2 * (N % B) then 1 else 0 := by
  have hdiv := FDivV2.two_mul_div_eq N B hB
  have hremlt : N % B < B := Nat.mod_lt N hB
  have h2remlt : 2 * (N % B) < 2 * B := by omega
  have hd_lt : 2 * (N % B) / B < 2 := by
    rw [Nat.div_lt_iff_lt_mul hB]
    simpa [Nat.mul_comm] using h2remlt
  have hd : 2 * (N % B) / B =
      if B ≤ 2 * (N % B) then 1 else 0 := by
    by_cases h : B ≤ 2 * (N % B)
    · rw [ite_eq_left h]
      apply Nat.div_eq_of_lt_le
      · simpa using h
      · have : (1 + 1) * B = 2 * B := by omega
        rw [this]
        exact h2remlt
    · rw [ite_eq_right h]
      exact Nat.div_eq_of_lt (by omega)
  rw [hdiv, hd]
  by_cases h : B ≤ 2 * (N % B)
  · rw [ite_eq_left h]
    have : (2 * (N / B) + 1) % 2 = 1 := by
      rw [Nat.add_comm, Nat.mul_comm 2 (N / B),
        Nat.add_mul_mod_self_right]
    exact this
  · rw [ite_eq_right h]
    have : (2 * (N / B) + 0) % 2 = 0 := by
      rw [Nat.add_zero, Nat.mul_mod_right]
    exact this

/-- The round bit is the first discarded bit of the exact quotient
significand, i.e. `(B <= 2 * remainder)`. -/
theorem FDivV2.roundBitOf_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    FDivV2.roundBitOf f a b =
      decide (FDivV2.significand f b
        ≤ 2 * FDivV2.specRem f a b) := by
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  let Q := FDivV2.quotient f a b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf a
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf b
  have hBpos : 0 < B := by omega
  have hQlt : Q < 2 ^ (f.mBits + 3) :=
    (FDivV2.quotient_bounds f hf a b).2
  have hQeq : Q = A * 2 ^ (f.mBits + 2) / B := by
    dsimp [Q, A, B]
    exact FDivV2.quotient_eq f hf a b
  have hqtoNat : (BitVec.ofNat (f.mBits + 3) Q).toNat = Q := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hQlt
  have hmsb := FDivV2.msb_eq f hf a b
  by_cases hBA : B ≤ A
  · have hBA' : FDivV2.significand f b
        ≤ FDivV2.significand f a := by
      simpa [A, B] using hBA
    have hmsb_true : FDivV2.msb f a b = true := by
      rw [hmsb]
      exact decide_eq_true hBA'
    have hbit_true :
        (BitVec.ofNat (f.mBits + 3) (FDivV2.quotient f a b)).getLsbD
            (f.mBits + 2) = true := by
      simpa [FDivV2.msb] using hmsb_true
    have hspecRem : FDivV2.specRem f a b = A * 2 ^ f.mBits % B := by
      unfold FDivV2.specRem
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
    have hround : FDivV2.roundBitOf f a b =
        (BitVec.ofNat (f.mBits + 3) Q).getLsbD 1 := by
      unfold FDivV2.roundBitOf
      dsimp only [Q]
      rw [ite_eq_left hbit_true]
    rw [hround, hbit1, hspecRem]
    apply decide_eq_decide.mpr
    rw [FDivV2.two_mul_div_mod_two N B hBpos]
    change ((if B ≤ 2 * (N % B) then 1 else 0) = 1) ↔ B ≤ 2 * (N % B)
    by_cases h : B ≤ 2 * (N % B) <;> simp [h]
  · have hBA' : ¬ FDivV2.significand f b
        ≤ FDivV2.significand f a := by
      simpa [A, B] using hBA
    have hmsb_false : FDivV2.msb f a b = false := by
      rw [hmsb]
      exact decide_eq_false hBA'
    have hbit_false :
        (BitVec.ofNat (f.mBits + 3) (FDivV2.quotient f a b)).getLsbD
            (f.mBits + 2) = false := by
      simpa [FDivV2.msb] using hmsb_false
    have hbit_not :
        ¬ ((BitVec.ofNat (f.mBits + 3) (FDivV2.quotient f a b)).getLsbD
            (f.mBits + 2) = true) := by
      rw [hbit_false]
      simp
    have hspecRem : FDivV2.specRem f a b =
        A * 2 ^ (f.mBits + 1) % B := by
      unfold FDivV2.specRem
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
    have hround : FDivV2.roundBitOf f a b =
        (BitVec.ofNat (f.mBits + 3) Q).getLsbD 0 := by
      unfold FDivV2.roundBitOf
      dsimp only [Q]
      rw [ite_eq_right hbit_not]
    rw [hround, hbit0, hspecRem]
    apply decide_eq_decide.mpr
    rw [FDivV2.two_mul_div_mod_two N B hBpos]
    change ((if B ≤ 2 * (N % B) then 1 else 0) = 1) ↔ B ≤ 2 * (N % B)
    by_cases h : B ≤ 2 * (N % B) <;> simp [h]

/-- The sticky bit is whether the remainder below the round bit is nonzero,
i.e. whether `2 * remainder` leaves a nonzero remainder modulo `B`. -/
theorem FDivV2.stickyBitOf_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    FDivV2.stickyBitOf f a b =
      decide (2 * FDivV2.specRem f a b % FDivV2.significand f b ≠ 0) := by
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  let first := if B ≤ A then (A - B, true) else (A, false)
  let q0 := if first.2 then 1 else 0
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf a
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf b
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
  · have hBA' : FDivV2.significand f b ≤ FDivV2.significand f a := by
      simpa [A, B] using hBA
    have hspecRem : FDivV2.specRem f a b = A * 2 ^ f.mBits % B := by
      unfold FDivV2.specRem
      dsimp only [A, B]
      rw [ite_eq_left hBA']
    have hsticky : FDivV2.stickyBitOf f a b =
        decide ((FDivV1.divLoop B (f.mBits + 1) first.1 q0).1 ≠ 0) := by
      unfold FDivV2.stickyBitOf
      simp [A, B, first, q0, hBA]
    rw [hsticky, hremLoop (f.mBits + 1), hspecRem]
    congr 1
    have hpow : A * 2 ^ (f.mBits + 1) = 2 * (A * 2 ^ f.mBits) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc A (2 ^ f.mBits) 2,
        Nat.mul_comm (A * 2 ^ f.mBits) 2]
    rw [hpow, ← Nat.mul_mod_mod 2 (A * 2 ^ f.mBits) B]
  · have hBA' : ¬ FDivV2.significand f b ≤ FDivV2.significand f a := by
      simpa [A, B] using hBA
    have hspecRem : FDivV2.specRem f a b =
        A * 2 ^ (f.mBits + 1) % B := by
      unfold FDivV2.specRem
      dsimp only [A, B]
      rw [ite_eq_right hBA']
    have hsticky : FDivV2.stickyBitOf f a b =
        decide ((FDivV1.divLoop B (f.mBits + 2) first.1 q0).1 ≠ 0) := by
      unfold FDivV2.stickyBitOf
      simp [A, B, first, q0, hBA]
    rw [hsticky, hremLoop (f.mBits + 2), hspecRem]
    congr 1
    have hpow : A * 2 ^ (f.mBits + 2) = 2 * (A * 2 ^ (f.mBits + 1)) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc A (2 ^ (f.mBits + 1)) 2,
        Nat.mul_comm (A * 2 ^ (f.mBits + 1)) 2]
    rw [hpow, ← Nat.mul_mod_mod 2 (A * 2 ^ (f.mBits + 1)) B]

/-- The least significant bit of a bit-vector is the parity of its value. -/
theorem FDivV2.getLsbD_zero_decide {w : Nat} (x : BitVec w) :
    x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_zero x.toNat

/-- The LSB of the pre-rounding mantissa is the parity of `specQ`. -/
theorem FDivV2.resManLsb_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    (FDivV2.resManOf f a b).getLsbD 0 =
      decide (FDivV2.specQ f a b % 2 = 1) := by
  let q := FDivV2.specQ f a b
  have hq : 2 ^ f.mBits ≤ q ∧ q < 2 ^ (f.mBits + 1) :=
    FDivV2.specQ_bounds f hf a b
  have hto : (FDivV2.resManOf f a b).toNat = q - 2 ^ f.mBits := by
    simpa [q] using FDivV2.resManOf_toNat f hf a b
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

/-- `!decide (B ≤ 2*rem)` is the strict comparison `decide (2*rem < B)`. -/
theorem FDivV2.bool_not_le (B rem : Nat) :
    (! decide (B ≤ 2 * rem)) = decide (2 * rem < B) := by
  by_cases h : 2 * rem < B
  · have hn : ¬ B ≤ 2 * rem := by omega
    simp [h, hn]
  · have hle : B ≤ 2 * rem := by omega
    simp [h, hle]

/-- Round/sticky non-lowness equals nonzero remainder. -/
theorem FDivV2.bool_nonzero (B rem : Nat) (hB : 0 < B) (hrem : rem < B) :
    (decide (B ≤ 2 * rem) || decide (2 * rem % B ≠ 0))
      = decide (rem ≠ 0) := by
  by_cases hr : rem = 0
  · have hn : ¬ B ≤ 2 * rem := by omega
    have hmod : 2 * rem % B = 0 := by simp [hr]
    have hBne : B ≠ 0 := by omega
    simp [hr, hBne]
  · by_cases hle : B ≤ 2 * rem
    · simp [hle, hr]
    · have hlt : 2 * rem < B := by omega
      have hpos : 0 < rem := by omega
      have hmod : 2 * rem % B = 2 * rem := Nat.mod_eq_of_lt hlt
      have hne : 2 * rem ≠ 0 := by omega
      simp [hle, hmod, hne, hr]

/-- Guard set and no sticky equals an exact half. -/
theorem FDivV2.bool_exact_half (B rem : Nat) (_hB : 0 < B) (hrem : rem < B) :
    (decide (B ≤ 2 * rem) && ! decide (2 * rem % B ≠ 0))
      = decide (2 * rem = B) := by
  have h2remlt : 2 * rem < 2 * B := by omega
  by_cases heq : 2 * rem = B
  · have hmod : 2 * rem % B = 0 := by rw [heq, Nat.mod_self]
    simp [heq]
  · by_cases hle : B ≤ 2 * rem
    · have hlt : 2 * rem - B < B := by omega
      have hmod : 2 * rem % B = 2 * rem - B := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt]
      have hne : 2 * rem % B ≠ 0 := by
        rw [hmod]
        omega
      simp [heq, hle, hne]
    · simp [heq, hle]

/-- The hardware rounding logic and the mathematical rounding decision agree. -/
theorem FDivV2.roundingLogic_eq (rm : RoundingMode) (sign : Bool)
    (B q rem : Nat) (hB : 0 < B) (hrem : rem < B) :
    FDivV2.roundingLogic rm sign
        (decide (B ≤ 2 * rem)) (decide (2 * rem % B ≠ 0))
        (decide (q % 2 = 1))
      = FDivV2.roundIncrementBool rm sign B q rem := by
  have hnotle := FDivV2.bool_not_le B rem
  have hnonzero := FDivV2.bool_nonzero B rem hB hrem
  have hexact := FDivV2.bool_exact_half B rem hB hrem
  unfold FDivV2.roundingLogic FDivV2.roundIncrementBool
  dsimp only
  rw [hnotle, hnonzero, hexact]
  cases rm with
  | RNE =>
      by_cases hlt : 2 * rem < B
      · have hdec : decide (2 * rem < B) = true := decide_eq_true hlt
        simp [hdec]
      · have hdec : decide (2 * rem < B) = false := decide_eq_false hlt
        by_cases heq : 2 * rem = B
        · have hdec2 : decide (2 * rem = B) = true := decide_eq_true heq
          simp [hdec, hdec2]
        · have hdec2 : decide (2 * rem = B) = false := decide_eq_false heq
          simp [hdec, hdec2]
  | RNA =>
      by_cases h : B ≤ 2 * rem
      · have hnlt : ¬ 2 * rem < B := by omega
        simp [h, hnlt]
      · have hlt : 2 * rem < B := by omega
        have hnot : ¬ B ≤ 2 * rem := h
        simp [hnot, hlt]
  | RTZ => simp
  | RUP =>
      by_cases hs : sign
      · simp [hs]
      · have hpos : decide (0 < rem) = decide (rem ≠ 0) := by
          apply decide_eq_decide.mpr
          omega
        simp [hs, hpos]
  | RDN =>
      by_cases hs : sign
      · have hpos : decide (0 < rem) = decide (rem ≠ 0) := by
          apply decide_eq_decide.mpr
          omega
        simp [hs, hpos]
      · simp [hs]

/-- The hardware increment Boolean equals the mathematical rounding decision. -/
theorem FDivV2.incrementOf_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) :
    FDivV2.incrementOf f a b rm =
      FDivV2.roundIncrementBool rm (FDivV2.specSignOf f a b)
        (FDivV2.significand f b)
        (FDivV2.specQ f a b) (FDivV2.specRem f a b) := by
  let B := FDivV2.significand f b
  have hB : 0 < B := by
    have h : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
      FDivV1.significand_bounds f hf b
    omega
  have hrem : FDivV2.specRem f a b < B := by
    unfold FDivV2.specRem
    by_cases hBA : FDivV2.significand f b ≤ FDivV2.significand f a
    · rw [ite_eq_left hBA]
      exact Nat.mod_lt _ hB
    · rw [ite_eq_right hBA]
      exact Nat.mod_lt _ hB
  have hs : FDivV2.resSignOf f a b = FDivV2.specSignOf f a b := rfl
  unfold FDivV2.incrementOf
  rw [hs, FDivV2.roundBitOf_eq f hf a b, FDivV2.stickyBitOf_eq f hf a b,
    FDivV2.resManLsb_eq f hf a b]
  exact FDivV2.roundingLogic_eq rm (FDivV2.specSignOf f a b) B
    (FDivV2.specQ f a b) (FDivV2.specRem f a b) hB hrem

/-- The increment bit as a natural number matches the specification's
`roundIncrement`. -/
theorem FDivV2.incrementNat_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) :
    (if FDivV2.incrementOf f a b rm then 1 else 0) =
      FDivV2.roundIncrement rm (FDivV2.specSignOf f a b)
        (FDivV2.significand f b)
        (FDivV2.specQ f a b) (FDivV2.specRem f a b) := by
  rw [FDivV2.incrementOf_eq f hf a b rm]
  unfold FDivV2.roundIncrement
  rfl

/-- The mantissa after adding the increment, at width `mBits+1`, has value
`specQ + increment - 2^mBits`. -/
theorem FDivV2.resManAfterPlusOf_toNat (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) :
    (FDivV2.resManAfterPlusOf f a b rm).toNat =
      FDivV2.specQ f a b
        + (if FDivV2.incrementOf f a b rm then 1 else 0)
        - 2 ^ f.mBits := by
  let q := FDivV2.specQ f a b
  have hm : 1 ≤ f.mBits := hf.2
  have hq : 2 ^ f.mBits ≤ q ∧ q < 2 ^ (f.mBits + 1) :=
    FDivV2.specQ_bounds f hf a b
  have hman : (FDivV2.resManOf f a b).toNat = q - 2 ^ f.mBits :=
    FDivV2.resManOf_toNat f hf a b
  have hmlt : (FDivV2.resManOf f a b).toNat < 2 ^ f.mBits := by
    rw [hman]
    omega
  have hzto : (BitVec.zeroExtend (f.mBits + 1)
      (FDivV2.resManOf f a b)).toNat =
      (FDivV2.resManOf f a b).toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hp : 2 ^ f.mBits ≤ 2 ^ (f.mBits + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hone_to : (BitVec.ofNat (f.mBits + 1) 1).toNat = 1 := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have h := pow_two_ge_two (f.mBits + 1) (by omega)
    omega
  by_cases hinc : FDivV2.incrementOf f a b rm = true
  · unfold FDivV2.resManAfterPlusOf
    dsimp only
    rw [ite_eq_left hinc]
    have hsumlt :
        (BitVec.zeroExtend (f.mBits + 1)
          (FDivV2.resManOf f a b)).toNat
        + (BitVec.ofNat (f.mBits + 1) 1).toNat
        < 2 ^ (f.mBits + 1) := by
      rw [hzto, hone_to]
      have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by
        rw [Nat.pow_succ]
      omega
    rw [BitVec.toNat_add_of_lt hsumlt, hzto, hone_to, hman]
    simp [q, hinc]
    omega
  · unfold FDivV2.resManAfterPlusOf
    dsimp only
    rw [ite_eq_right hinc]
    rw [hzto, hman]
    simp [q, hinc]

/-- Adding the rounding increment carries out of the mantissa exactly when
the rounded significand reaches `2^(mBits+1)`. -/
theorem FDivV2.carryAfterPlusOf_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) :
    FDivV2.carryAfterPlusOf f a b rm =
      decide (FDivV2.specRoundedQ f a b rm = 2 ^ (f.mBits + 1)) := by
  let q := FDivV2.specQ f a b
  let inc := if FDivV2.incrementOf f a b rm then 1 else 0
  let q' := FDivV2.specRoundedQ f a b rm
  have hq : 2 ^ f.mBits ≤ q ∧ q < 2 ^ (f.mBits + 1) :=
    FDivV2.specQ_bounds f hf a b
  have hq' : q' = q + inc := by
    dsimp [q', q, inc]
    dsimp only [FDivV2.specRoundedQ]
    rw [← FDivV2.incrementNat_eq f hf a b rm]
  have hx := FDivV2.resManAfterPlusOf_toNat f hf a b rm
  have hx' : (FDivV2.resManAfterPlusOf f a b rm).toNat = q' - 2 ^ f.mBits := by
    rw [hx, hq']
  have hxlt : (FDivV2.resManAfterPlusOf f a b rm).toNat
      < 2 ^ ((f.mBits) + 1) := by
    rw [hx']
    have hp : 2 ^ (f.mBits + 1) * 0 = 0 := by omega
    have hinc_le : inc ≤ 1 := by
      dsimp [inc]
      split <;> omega
    have hq'_le : q' ≤ 2 ^ (f.mBits + 1) := by
      rw [hq']
      omega
    have hq'_ge : 2 ^ f.mBits ≤ q' := by
      rw [hq']
      omega
    omega
  unfold FDivV2.carryAfterPlusOf
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have hbit := getLsbD_eq_true_iff_two_pow_le
    (FDivV2.resManAfterPlusOf f a b rm) (f.mBits) hxlt
  constructor
  · intro h
    have hle : 2 ^ f.mBits ≤
        (FDivV2.resManAfterPlusOf f a b rm).toNat :=
      (hbit.mp h)
    rw [hx'] at hle
    have hinc_le : inc ≤ 1 := by
      dsimp [inc]
      split <;> omega
    have hq'_le : q' ≤ 2 ^ (f.mBits + 1) := by
      rw [hq']
      omega
    have : 2 ^ (f.mBits + 1) ≤ q' := by omega
    omega
  · intro h
    have hq'_ge : 2 ^ f.mBits ≤ q' := by omega
    change q' = 2 ^ (f.mBits + 1) at h
    rw [hq'] at h
    have hle : 2 ^ f.mBits ≤
        (FDivV2.resManAfterPlusOf f a b rm).toNat := by
      rw [hx']
      omega
    exact hbit.mpr hle

/-- The final mantissa field equals the specification's mantissa field. -/
theorem FDivV2.resManFinalOf_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) :
    FDivV2.resManFinalOf f a b rm =
      BitVec.ofNat f.mBits (FDivV2.specMantNat f a b rm) := by
  let q := FDivV2.specQ f a b
  let inc := if FDivV2.incrementOf f a b rm then 1 else 0
  let q' := FDivV2.specRoundedQ f a b rm
  have hq : 2 ^ f.mBits ≤ q ∧ q < 2 ^ (f.mBits + 1) :=
    FDivV2.specQ_bounds f hf a b
  have hq' : q' = q + inc := by
    dsimp [q', q, inc]
    dsimp only [FDivV2.specRoundedQ]
    rw [← FDivV2.incrementNat_eq f hf a b rm]
  have hx := FDivV2.resManAfterPlusOf_toNat f hf a b rm
  have hx' : (FDivV2.resManAfterPlusOf f a b rm).toNat = q' - 2 ^ f.mBits := by
    rw [hx, hq']
  have hcarry := FDivV2.carryAfterPlusOf_eq f hf a b rm
  have hinc_le : inc ≤ 1 := by
    dsimp [inc]
    split <;> omega
  have hq'_le : q' ≤ 2 ^ (f.mBits + 1) := by
    rw [hq']; omega
  have hq'_ge : 2 ^ f.mBits ≤ q' := by
    rw [hq']; omega
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ofNat]
  by_cases hc : FDivV2.carryAfterPlusOf f a b rm = true
  · have hcarry' : FDivV2.specRoundedQ f a b rm = 2 ^ (f.mBits + 1) := by
      have := (Bool.eq_iff_iff.mp hcarry).mp hc
      exact of_decide_eq_true this
    have hspec : FDivV2.specMantNat f a b rm = 0 := by
      unfold FDivV2.specMantNat
      dsimp only
      rw [ite_eq_left hcarry']
    have hman_to : (FDivV2.resManFinalOf f a b rm).toNat = 0 := by
      unfold FDivV2.resManFinalOf
      rw [ite_eq_left hc]
      rw [BitVec.toNat_ofNat]
      simp
    have hzero : FDivV2.specMantNat f a b rm = 0 := hspec
    rw [hman_to, hzero]
    simp
  · have hcarry' : FDivV2.specRoundedQ f a b rm ≠ 2 ^ (f.mBits + 1) := by
      intro heq
      have : FDivV2.carryAfterPlusOf f a b rm = true := by
        rw [hcarry]
        exact decide_eq_true heq
      exact hc this
    have hspec : FDivV2.specMantNat f a b rm =
        FDivV2.specRoundedQ f a b rm - 2 ^ f.mBits := by
      unfold FDivV2.specMantNat
      dsimp only
      rw [ite_eq_right hcarry']
    have hspec_lt : FDivV2.specMantNat f a b rm < 2 ^ f.mBits := by
      rw [hspec]
      have hq'_exp : FDivV2.specRoundedQ f a b rm = q' := rfl
      have hq'_le : q' ≤ 2 ^ (f.mBits + 1) := by
        rw [hq']; omega
      have hq'_ge : 2 ^ f.mBits ≤ q' := by
        rw [hq']; omega
      have hne : q' ≠ 2 ^ (f.mBits + 1) := by
        simpa [hq'_exp] using hcarry'
      omega
    have hman_to : (FDivV2.resManFinalOf f a b rm).toNat =
        FDivV2.specRoundedQ f a b rm - 2 ^ f.mBits := by
      unfold FDivV2.resManFinalOf
      rw [ite_eq_right hc]
      rw [BitVec.extractLsb'_toNat, hx']
      change (q' - 2 ^ f.mBits) % 2 ^ f.mBits = q' - 2 ^ f.mBits
      apply Nat.mod_eq_of_lt
      have hq'_exp : FDivV2.specRoundedQ f a b rm = q' := rfl
      have hq'_le : q' ≤ 2 ^ (f.mBits + 1) := by
        rw [hq']; omega
      have hq'_ge : 2 ^ f.mBits ≤ q' := by
        rw [hq']; omega
      have hne : q' ≠ 2 ^ (f.mBits + 1) := by
        simpa [hq'_exp] using hcarry'
      omega
    have hlt : FDivV2.specRoundedQ f a b rm - 2 ^ f.mBits < 2 ^ f.mBits := by
      rw [← hspec]
      exact hspec_lt
    rw [hman_to, hspec, Nat.mod_eq_of_lt hlt]

/-- The adjusted exponent after the rounding carry has the signed value
`specUnbiasedExp + carry` modulo `2^eBits`. -/
theorem FDivV2.expAdjAfterPlus_toInt (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : FDivV2.isNormalOperand f a)
    (hb : FDivV2.isNormalOperand f b) (rm : RoundingMode) :
    (FDivV2.expAdjAfterPlusOf f a b rm).toInt =
      Int.bmod (FDivV1.specUnbiasedExp f a b
        + (if FDivV2.carryAfterPlusOf f a b rm = true then (1 : Int) else 0)) (2 ^ f.eBits) := by
  let A := FDivV2.significand f a
  let B := FDivV2.significand f b
  let D : Int :=
    ((f.expField a).toNat : Int) - ((f.expField b).toNat : Int)
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf a
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV1.significand_bounds f hf b
  have hBpos : 0 < B := by omega
  have hdiff := FDivV1.expDiff_toInt f hf (f.expField a) (f.expField b)
    ha.1 ha.2 hb.1 hb.2
  have hmsb := FDivV2.msb_eq f hf a b
  by_cases hBA : B ≤ A
  · have hBA1 : FDivV1.significand f b ≤ FDivV1.significand f a := by
      simpa [A, B, FDivV2.significand] using hBA
    have hBA2 : FDivV2.significand f b ≤ FDivV2.significand f a := by
      simpa [A, B] using hBA
    have hmsb_true : FDivV2.msb f a b = true := by
      rw [hmsb]
      exact decide_eq_true hBA2
    have hspec : FDivV1.specUnbiasedExp f a b = D := by
      dsimp [FDivV1.specUnbiasedExp, D]
      rw [ite_eq_left hBA1]
    by_cases hcarry : FDivV2.carryAfterPlusOf f a b rm = true
    · have hadj : FDivV2.expAdjAfterPlusOf f a b rm =
          FDivV1.expDiffOf f a b + BitVec.ofNat f.eBits 1 := by
        unfold FDivV2.expAdjAfterPlusOf FDivV2.expAdjOf
        rw [ite_eq_left hcarry, ite_eq_left hmsb_true]
      rw [hadj, BitVec.toInt_add, FDivV1.expDiffOf, hdiff,
        ofNat_one_toInt f hf, Int.bmod_add_bmod]
      change Int.bmod (D + 1) (2 ^ f.eBits) =
        Int.bmod (FDivV1.specUnbiasedExp f a b
          + (if FDivV2.carryAfterPlusOf f a b rm = true then (1 : Int) else 0)) (2 ^ f.eBits)
      rw [hspec]
      simp [hcarry]
    · have hadj : FDivV2.expAdjAfterPlusOf f a b rm =
          FDivV1.expDiffOf f a b := by
        unfold FDivV2.expAdjAfterPlusOf FDivV2.expAdjOf
        rw [ite_eq_right hcarry, ite_eq_left hmsb_true]
      rw [hadj, FDivV1.expDiffOf, hdiff]
      change Int.bmod D (2 ^ f.eBits) =
        Int.bmod (FDivV1.specUnbiasedExp f a b
          + (if FDivV2.carryAfterPlusOf f a b rm = true then (1 : Int) else 0)) (2 ^ f.eBits)
      rw [hspec]
      simp [hcarry]
  · have hAB : A < B := by omega
    have hBA1 : ¬ FDivV1.significand f b ≤ FDivV1.significand f a := by
      simpa [A, B, FDivV2.significand] using hBA
    have hBA2 : ¬ FDivV2.significand f b ≤ FDivV2.significand f a := by
      simpa [A, B] using hBA
    have hmsb_false : FDivV2.msb f a b = false := by
      rw [hmsb]
      exact decide_eq_false hBA2
    have hmsb_not : ¬ (FDivV2.msb f a b = true) := by
      rw [hmsb_false]
      simp
    have hspec : FDivV1.specUnbiasedExp f a b = D - 1 := by
      dsimp [FDivV1.specUnbiasedExp, D]
      rw [ite_eq_right hBA1]
    by_cases hcarry : FDivV2.carryAfterPlusOf f a b rm = true
    · have hadj : FDivV2.expAdjAfterPlusOf f a b rm =
          (FDivV1.expDiffOf f a b - BitVec.ofNat f.eBits 1)
            + BitVec.ofNat f.eBits 1 := by
        unfold FDivV2.expAdjAfterPlusOf FDivV2.expAdjOf
        rw [ite_eq_left hcarry, ite_eq_right hmsb_not]
      rw [hadj, BitVec.toInt_add, BitVec.toInt_sub, FDivV1.expDiffOf,
        hdiff, ofNat_one_toInt f hf, Int.bmod_sub_bmod, Int.bmod_add_bmod]
      change Int.bmod ((D - 1) + 1) (2 ^ f.eBits) =
        Int.bmod (FDivV1.specUnbiasedExp f a b
          + (if FDivV2.carryAfterPlusOf f a b rm = true then (1 : Int) else 0)) (2 ^ f.eBits)
      rw [hspec]
      simp [hcarry]
    · have hadj : FDivV2.expAdjAfterPlusOf f a b rm =
          FDivV1.expDiffOf f a b - BitVec.ofNat f.eBits 1 := by
        unfold FDivV2.expAdjAfterPlusOf FDivV2.expAdjOf
        rw [ite_eq_right hcarry, ite_eq_right hmsb_not]
      rw [hadj, BitVec.toInt_sub, FDivV1.expDiffOf, hdiff,
        ofNat_one_toInt f hf, Int.bmod_sub_bmod]
      change Int.bmod (D - 1) (2 ^ f.eBits) =
        Int.bmod (FDivV1.specUnbiasedExp f a b
          + (if FDivV2.carryAfterPlusOf f a b rm = true then (1 : Int) else 0)) (2 ^ f.eBits)
      rw [hspec]
      simp [hcarry]

/-- The hardware result exponent field equals `specExp`. -/
theorem FDivV2.resExpOf_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : FDivV2.isNormalOperand f a)
    (hb : FDivV2.isNormalOperand f b)
    (rm : RoundingMode) (hdom : FDivV2.inDomain f a b rm) :
    FDivV2.resExpOf f a b rm =
      BitVec.ofNat f.eBits (FDivV2.specExp f a b rm) := by
  let cInt : Int :=
    if FDivV2.carryAfterPlusOf f a b rm = true then (1 : Int) else 0
  let E : Int := FDivV1.specUnbiasedExp f a b + cInt + (f.bias : Int)
  have hcarry_int : cInt =
      (if FDivV2.specRoundedQ f a b rm = 2 ^ (f.mBits + 1)
        then (1 : Int) else 0) := by
    dsimp [cInt]
    rw [FDivV2.carryAfterPlusOf_eq f hf a b rm]
    by_cases h : FDivV2.specRoundedQ f a b rm = 2 ^ (f.mBits + 1) <;>
      simp [h]
  have hspecArg : FDivV1.specUnbiasedExp f a b
      + (if FDivV2.specRoundedQ f a b rm = 2 ^ (f.mBits + 1)
          then (1 : Int) else 0)
      + (f.bias : Int) = E := by
    dsimp [E]
    rw [← hcarry_int]
  have hspecExp_eq : FDivV2.specExp f a b rm = E.toNat := by
    unfold FDivV2.specExp
    dsimp only
    rw [hspecArg]
  have hfield := FDivV1.specExp_field_bounds f hf a b hdom.1
  have hc_nonneg : (0 : Int) ≤ cInt := by
    dsimp [cInt]
    split <;> omega
  have hE_ge1 : (1 : Int) ≤ E := by
    dsimp [E]
    omega
  have hE_nonneg : (0 : Int) ≤ E := by omega
  have hE_eq_spec : E = (FDivV2.specExp f a b rm : Int) := by
    rw [hspecExp_eq]
    exact (Int.toNat_of_nonneg hE_nonneg).symm
  have hE_upper : E ≤ ((2 ^ f.eBits : Nat) : Int) - 2 := by
    rw [hE_eq_spec]
    have hcast : ((2 ^ f.eBits - 2 : Nat) : Int) =
        ((2 ^ f.eBits : Nat) : Int) - 2 := by
      rw [Int.ofNat_sub (pow_two_ge_two f.eBits hf.1)]
      simp
    rw [← hcast]
    exact_mod_cast hdom.2.2
  have hE_lt : E < ((2 ^ f.eBits : Nat) : Int) := by
    have hw : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hf.1
    omega
  have hspec_lt : FDivV2.specExp f a b rm < 2 ^ f.eBits := by
    have hlt := hE_lt
    rw [hE_eq_spec] at hlt
    exact_mod_cast hlt
  have hto : (FDivV2.resExpOf f a b rm).toInt =
      Int.bmod (FDivV2.specExp f a b rm : Int) (2 ^ f.eBits) := by
    unfold FDivV2.resExpOf
    rw [BitVec.toInt_add, FDivV2.expAdjAfterPlus_toInt f hf a b ha hb rm,
      ofNat_bias_toInt f hf, Int.bmod_add_bmod]
    have hE_unfold : FDivV1.specUnbiasedExp f a b
        + (if FDivV2.carryAfterPlusOf f a b rm = true then (1 : Int) else 0)
        + (f.bias : Int) = E := by
      rfl
    rw [hE_unfold, hE_eq_spec]
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hspec_lt]
  exact toNat_eq_of_toInt_bmod hspec_lt hto

/-- FDivV2 computes the correctly rounded normal quotient of two normal
operands of either sign, on its documented no-overflow/no-underflow domain. -/
theorem FDivV2_correct : FDivV2_correct_statement := by
  unfold FDivV2_correct_statement
  intro f hf a b rm tm ha hb hdom
  have hman := FDivV2.resManFinalOf_eq_spec f hf a b rm
  have hexp := FDivV2.resExpOf_eq_spec f hf a b ha hb rm hdom
  have hsign : BitVec.ofBool (FDivV2.resSignOf f a b) =
      BitVec.ofBool (FDivV2.specSignOf f a b) := by
    rfl
  unfold FDivV2 FDivV2.spec
  rw [hman, hexp, hsign]

end Fpu
