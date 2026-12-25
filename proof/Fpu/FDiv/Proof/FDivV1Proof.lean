import Fpu.FDiv.Impl.FDivV1
import Fpu.FDiv.Spec.FDivV1Spec
import Fpu.BasicLemmas

/-!
# Correctness of FDivV1

The proof is factored into the restoring-division invariant, the extraction of
the normalized mantissa, and the exponent-field calculation.
-/

namespace Fpu

/-- One restoring-division step preserves the invariant
`q * b + r = value` and keeps the remainder below `b`. -/
theorem FDivV1.divStep_spec (b r : Nat) (_hb : 0 < b) (hr : r < b) :
    (FDivV1.divStep b r).1 < b ∧
      (if (FDivV1.divStep b r).2 then 1 else 0) * b
        + (FDivV1.divStep b r).1 = 2 * r := by
  unfold FDivV1.divStep
  by_cases h : b ≤ 2 * r
  · simp [h]
    omega
  · simp [h]
    omega

/-- The restoring-division loop maintains the value invariant and the
remainder bound. -/
theorem FDivV1.divLoop_spec (b : Nat) (hb : 0 < b) :
    ∀ (n r q : Nat), r < b →
      (FDivV1.divLoop b n r q).1 < b ∧
        (FDivV1.divLoop b n r q).2 * b
          + (FDivV1.divLoop b n r q).1 = (q * b + r) * 2 ^ n := by
  intro n
  induction n with
  | zero =>
      intro r q hr
      simp [FDivV1.divLoop, hr]
  | succ n ih =>
      intro r q hr
      let s := FDivV1.divStep b r
      have hs := FDivV1.divStep_spec b r hb hr
      have hs1 : s.1 < b := hs.1
      have hs2 : (if s.2 then 1 else 0) * b + s.1 = 2 * r := hs.2
      change (FDivV1.divLoop b n s.1
          (2 * q + if s.2 then 1 else 0)).1 < b ∧
        (FDivV1.divLoop b n s.1
          (2 * q + if s.2 then 1 else 0)).2 * b
          + (FDivV1.divLoop b n s.1
            (2 * q + if s.2 then 1 else 0)).1
          = (q * b + r) * 2 ^ (n + 1)
      have ih' := ih s.1 (2 * q + if s.2 then 1 else 0) hs1
      constructor
      · exact ih'.1
      · calc
          (FDivV1.divLoop b n s.1
              (2 * q + if s.2 then 1 else 0)).2 * b
              + (FDivV1.divLoop b n s.1
                (2 * q + if s.2 then 1 else 0)).1
            = ((2 * q + if s.2 then 1 else 0) * b + s.1) * 2 ^ n :=
              ih'.2
          _ = ((q * b + r) * 2) * 2 ^ n := by
              congr 1
              rw [Nat.add_mul]
              have h1 : (2 * q) * b = 2 * (q * b) := by rw [Nat.mul_assoc]
              have h2 : (if s.2 then 1 else 0) * b + s.1 = 2 * r := hs2
              calc
                (2 * q) * b + (if s.2 then 1 else 0) * b + s.1
                    = 2 * (q * b)
                        + ((if s.2 then 1 else 0) * b + s.1) := by
                      rw [h1, Nat.add_assoc]
                _ = 2 * (q * b) + 2 * r := by rw [h2]
                _ = (q * b + r) * 2 := by
                      rw [Nat.add_mul, Nat.mul_comm (q * b) 2,
                        Nat.mul_comm r 2]
          _ = (q * b + r) * 2 ^ (n + 1) := by
              rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ n), ← Nat.pow_succ]

/-- The quotient word after `n` iterations is the floor division of the
running value by the divisor. -/
theorem FDivV1.divLoop_quotient (b : Nat) (hb : 0 < b)
    (n r q : Nat) (hr : r < b) :
    (FDivV1.divLoop b n r q).2 = (q * b + r) * 2 ^ n / b := by
  have hspec := FDivV1.divLoop_spec b hb n r q hr
  have hval : (q * b + r) * 2 ^ n =
      (FDivV1.divLoop b n r q).2 * b + (FDivV1.divLoop b n r q).1 :=
    hspec.2.symm
  have hr' : (FDivV1.divLoop b n r q).1 < b := hspec.1
  rw [hval, Nat.add_comm, Nat.add_mul_div_right _ _ hb,
    Nat.div_eq_of_lt hr', Nat.zero_add]

/-- The restored significands lie in `[2^mBits, 2^(mBits+1))`. -/
theorem FDivV1.significand_bounds (f : Format) (_hf : f.Valid)
    (x : BitVec f.width) :
    2 ^ f.mBits ≤ FDivV1.significand f x ∧
      FDivV1.significand f x < 2 ^ (f.mBits + 1) := by
  have hlt := manField_toNat_lt f x
  have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
  unfold FDivV1.significand
  constructor <;> omega

/-- The quotient word is exactly `floor(A * 2^(mBits+1) / B)`. -/
theorem FDivV1.quotient_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    FDivV1.quotient f a b =
      FDivV1.significand f a * 2 ^ (f.mBits + 1)
        / FDivV1.significand f b := by
  let A := FDivV1.significand f a
  let B := FDivV1.significand f b
  have hA := FDivV1.significand_bounds f hf a
  have hB := FDivV1.significand_bounds f hf b
  have hBpos : 0 < B := by omega
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2 : 2 ^ f.mBits * 2 ≤ B * 2 :=
      Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by
      simpa [hp] using hA.2
    omega
  have hquot : FDivV1.quotient f a b =
      ((if (if B ≤ A then (A - B, true) else (A, false)).2 then 1 else 0)
        * B
      + (if B ≤ A then (A - B, true) else (A, false)).1)
      * 2 ^ (f.mBits + 1) / B := by
    unfold FDivV1.quotient
    dsimp only
    by_cases hBA : B ≤ A
    · have hr : A - B < B := by omega
      have hq := FDivV1.divLoop_quotient B hBpos (f.mBits + 1)
        (A - B) (1 : Nat) hr
      simp at hq
      simpa [hBA, A, B, Nat.mul_comm] using hq
    · have hr : A < B := by omega
      have hq := FDivV1.divLoop_quotient B hBpos (f.mBits + 1)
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
    have hsum : (1 * B + (A - B)) * 2 ^ (f.mBits + 1)
        = A * 2 ^ (f.mBits + 1) := by
      congr 1
      omega
    rw [hsum]
  · have hAB : (if B ≤ A then (A - B, true) else (A, false)).1 = A := by
      simp [hBA]
    have hq0 : (if (if B ≤ A then (A - B, true) else (A, false)).2 then 1 else 0)
        = 0 := by simp [hBA]
    rw [hAB, hq0]
    simp [A, B]

/-- Bounds on the quotient word: it lies in `[2^mBits, 2^(mBits+2))`. -/
theorem FDivV1.quotient_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    2 ^ f.mBits ≤ FDivV1.quotient f a b ∧
      FDivV1.quotient f a b < 2 ^ (f.mBits + 2) := by
  let A := FDivV1.significand f a
  let B := FDivV1.significand f b
  have hA := FDivV1.significand_bounds f hf a
  have hB := FDivV1.significand_bounds f hf b
  have hBpos : 0 < B := by omega
  have hm : 1 ≤ f.mBits := hf.2
  constructor
  · rw [FDivV1.quotient_eq f hf a b, Nat.le_div_iff_mul_le hBpos]
    have h1 : 2 ^ f.mBits * B ≤ 2 ^ f.mBits * 2 ^ (f.mBits + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hB.2)
    have h2 : 2 ^ f.mBits * 2 ^ (f.mBits + 1)
        ≤ A * 2 ^ (f.mBits + 1) :=
      Nat.mul_le_mul_right _ hA.1
    exact Nat.le_trans h1 h2
  · rw [FDivV1.quotient_eq f hf a b, Nat.div_lt_iff_lt_mul hBpos]
    have hpos : 0 < 2 ^ (f.mBits + 1) := Nat.two_pow_pos _
    have h1 : A * 2 ^ (f.mBits + 1)
        < 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) :=
      Nat.mul_lt_mul_of_pos_right hA.2 hpos
    have h2 : 2 ^ (f.mBits + 2) * 2 ^ f.mBits
        ≤ 2 ^ (f.mBits + 2) * B :=
      Nat.mul_le_mul_left _ hB.1
    have hL : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1)
        = 2 ^ (2 * f.mBits + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hR : 2 ^ (f.mBits + 2) * 2 ^ f.mBits
        = 2 ^ (2 * f.mBits + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hL] at h1
    rw [hR] at h2
    exact Nat.lt_of_lt_of_le h1 h2

/-- The high bit of the quotient word is the integer quotient bit
`q0 = (B <= A)`. -/
theorem FDivV1.quotient_msb_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    FDivV1.msb f a b =
      decide (FDivV1.significand f b ≤ FDivV1.significand f a) := by
  let A := FDivV1.significand f a
  let B := FDivV1.significand f b
  let Q := FDivV1.quotient f a b
  have hA := FDivV1.significand_bounds f hf a
  have hB := FDivV1.significand_bounds f hf b
  have hQ := FDivV1.quotient_bounds f hf a b
  have hQlt : Q < 2 ^ (f.mBits + 2) := hQ.2
  have hq : (BitVec.ofNat (f.mBits + 2) Q).toNat = Q := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hQlt
  have hQeq : Q = A * 2 ^ (f.mBits + 1) / B := by
    dsimp [Q, A, B]
    exact FDivV1.quotient_eq f hf a b
  have hbit : FDivV1.msb f a b = true ↔ 2 ^ (f.mBits + 1) ≤ Q := by
    unfold FDivV1.msb
    have hh : (BitVec.ofNat (f.mBits + 2) Q).toNat
        < 2 ^ ((f.mBits + 1) + 1) := by
      rw [hq]
      have : (f.mBits + 1) + 1 = f.mBits + 2 := by omega
      simpa [this] using hQlt
    have h := getLsbD_eq_true_iff_two_pow_le
      (BitVec.ofNat (f.mBits + 2) Q) (f.mBits + 1) hh
    simpa [hq, Q] using h
  have hQge : 2 ^ (f.mBits + 1) ≤ Q ↔ B ≤ A := by
    rw [hQeq]
    constructor
    · intro hle
      by_cases hBA : B ≤ A
      · exact hBA
      · have hBA' : A < B := by omega
        have hmul : A * 2 ^ (f.mBits + 1) < B * 2 ^ (f.mBits + 1) :=
          Nat.mul_lt_mul_of_pos_right hBA' (Nat.two_pow_pos _)
        have hlt : A * 2 ^ (f.mBits + 1) / B < 2 ^ (f.mBits + 1) := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < B)]
          simpa [Nat.mul_comm] using hmul
        omega
    · intro hBA
      rw [Nat.le_div_iff_mul_le (by omega : 0 < B)]
      have hmul : B * 2 ^ (f.mBits + 1) ≤ A * 2 ^ (f.mBits + 1) :=
        Nat.mul_le_mul_right _ hBA
      simpa [Nat.mul_comm] using hmul
  apply Bool.eq_iff_iff.mpr
  rw [hbit, hQge, decide_eq_true_eq]

/-- The normalized mantissa extracted from the quotient word equals the
truncated exact quotient specification. -/
theorem FDivV1.resManOf_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    FDivV1.resManOf f a b =
      BitVec.ofNat f.mBits (FDivV1.specManNat f a b) := by
  let A := FDivV1.significand f a
  let B := FDivV1.significand f b
  let Q := FDivV1.quotient f a b
  have hA := FDivV1.significand_bounds f hf a
  have hB := FDivV1.significand_bounds f hf b
  have hBpos : 0 < B := by omega
  have hQ := FDivV1.quotient_bounds f hf a b
  have hQlt : Q < 2 ^ (f.mBits + 2) := hQ.2
  have hq : (BitVec.ofNat (f.mBits + 2) Q).toNat = Q := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hQlt
  have hmsb := FDivV1.quotient_msb_eq f hf a b
  have hQeq : Q = A * 2 ^ (f.mBits + 1) / B := by
    dsimp [Q, A, B]
    exact FDivV1.quotient_eq f hf a b
  have hres := resMan_extract_toNat f hf
    (BitVec.ofNat (f.mBits + 2) Q) Q hq hQ.1 hQlt
  have hres' : (FDivV1.resManOf f a b).toNat =
      if FDivV1.msb f a b then Q / 2 - 2 ^ f.mBits
        else Q - 2 ^ f.mBits := by
    simpa [FDivV1.resManOf, Q, FDivV1.msb] using hres
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ofNat]
  by_cases hBA : B ≤ A
  · have hmsb_true : FDivV1.msb f a b = true := by
      rw [hmsb]
      exact decide_eq_true hBA
    have hman_toNat : (FDivV1.resManOf f a b).toNat =
        Q / 2 - 2 ^ f.mBits := by
      simpa [hmsb_true] using hres'
    have hQhalf : Q / 2 = A * 2 ^ f.mBits / B := by
      rw [hQeq]
      rw [Nat.div_div_eq_div_mul]
      have hnum : A * 2 ^ (f.mBits + 1) = (A * 2 ^ f.mBits) * 2 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have hden : B * 2 = B * 2 := rfl
      rw [hnum]
      exact Nat.mul_div_mul_right (m := 2) (n := A * 2 ^ f.mBits) (k := B) (by omega)
    have hspec_lt : FDivV1.specManNat f a b < 2 ^ f.mBits := by
      have hto := hman_toNat
      have hspec : FDivV1.specManNat f a b =
          (FDivV1.resManOf f a b).toNat := by
        simp [FDivV1.specManNat, A, B, hBA, hQhalf, hto]
      rw [hspec]
      exact (FDivV1.resManOf f a b).isLt
    rw [Nat.mod_eq_of_lt hspec_lt]
    rw [hman_toNat]
    simp [FDivV1.specManNat, A, B, hBA, hQhalf]
  · have hmsb_false : FDivV1.msb f a b = false := by
      rw [hmsb]
      exact decide_eq_false hBA
    have hman_toNat : (FDivV1.resManOf f a b).toNat =
        Q - 2 ^ f.mBits := by
      simpa [hmsb_false] using hres'
    have hspec_lt : FDivV1.specManNat f a b < 2 ^ f.mBits := by
      have hspec : FDivV1.specManNat f a b =
          (FDivV1.resManOf f a b).toNat := by
        simp [FDivV1.specManNat, A, B, hBA, hQeq, hman_toNat]
      rw [hspec]
      exact (FDivV1.resManOf f a b).isLt
    rw [Nat.mod_eq_of_lt hspec_lt]
    rw [hman_toNat]
    simp [FDivV1.specManNat, A, B, hBA, hQeq]

/-- The modular difference of the two actual exponents has the signed value
`expA - expB`, reduced modulo `2^eBits`. -/
theorem FDivV1.expDiff_toInt (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2) :
    (f.expActual ex - f.expActual ey).toInt =
      Int.bmod ((ex.toNat : Int) - (ey.toNat : Int)) (2 ^ f.eBits) := by
  have hx := expActual_toInt f hf ex hx1 hx2
  have hy := expActual_toInt f hf ey hy1 hy2
  rw [BitVec.toInt_sub, hx, hy]
  have hsub : ((ex.toNat : Int) - (f.bias : Int))
      - ((ey.toNat : Int) - (f.bias : Int))
      = (ex.toNat : Int) - (ey.toNat : Int) := by omega
  rw [hsub]

/-- Twice the bias is the largest finite biased exponent. -/
theorem FDivV1.two_bias (f : Format) (hf : f.Valid) :
    2 * (f.bias : Int) = ((2 ^ f.eBits : Nat) : Int) - 2 := by
  have hw1 : 1 ≤ f.eBits := by have := hf.1; omega
  have hb := bias_intCast f
  have hp := two_pow_intCast_eq_mul f.eBits hw1
  rw [hb, hp]
  omega

/-- Under the normal-result domain condition, adding the bias to the
truncated quotient exponent gives a valid normal exponent field. -/
theorem FDivV1.specExp_field_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hdom : FDivV1.inNormalDomain f a b) :
    (1 : Int) ≤ FDivV1.specUnbiasedExp f a b + (f.bias : Int) ∧
      FDivV1.specUnbiasedExp f a b + (f.bias : Int)
        ≤ ((2 ^ f.eBits : Nat) : Int) - 2 := by
  let D : Int :=
    ((f.expField a).toNat : Int) - ((f.expField b).toNat : Int)
  let A := FDivV1.significand f a
  let B := FDivV1.significand f b
  have hdom' : (((f.eMin : Int) < D
        ∨ (D = (f.eMin : Int) ∧ B ≤ A)) ∧
      (D < (f.eMax : Int) + 1
        ∨ (D = (f.eMax : Int) + 1 ∧ A < B))) := by
    simpa [FDivV1.inNormalDomain, D, A, B] using hdom
  have hbias := FDivV1.two_bias f hf
  have hemin : (f.eMin : Int) = 1 - (f.bias : Int) := rfl
  have hemax : (f.eMax : Int) = (f.bias : Int) := rfl
  by_cases hBA : B ≤ A
  · have hBA' : FDivV1.significand f b ≤ FDivV1.significand f a := by
      simpa [A, B] using hBA
    have hspec : FDivV1.specUnbiasedExp f a b = D := by
      dsimp [FDivV1.specUnbiasedExp, D]
      rw [ite_eq_left hBA']
    rw [hspec]
    have hlo : (f.eMin : Int) ≤ D := by
      rcases hdom'.1 with h | ⟨h, _⟩ <;> omega
    have hhi : D ≤ (f.eMax : Int) := by
      rcases hdom'.2 with h | ⟨h, hlt⟩
      · omega
      · have : ¬ A < B := by omega
        omega
    rw [hemin] at hlo
    rw [hemax] at hhi
    constructor
    · omega
    · have hsum : D + (f.bias : Int) ≤ 2 * (f.bias : Int) := by omega
      rw [hbias] at hsum
      exact hsum
  · have hAB : A < B := by omega
    have hBA' : ¬ FDivV1.significand f b ≤ FDivV1.significand f a := by
      simpa [A, B] using hBA
    have hspec : FDivV1.specUnbiasedExp f a b = D - 1 := by
      dsimp [FDivV1.specUnbiasedExp, D]
      rw [ite_eq_right hBA']
    rw [hspec]
    have hlo : (f.eMin : Int) < D := by
      rcases hdom'.1 with h | ⟨h, hle⟩
      · exact h
      · have : ¬ B ≤ A := hBA
        omega
    have hhi : D - 1 ≤ (f.eMax : Int) := by
      rcases hdom'.2 with h | ⟨h, hlt⟩
      · omega
      · omega
    rw [hemin] at hlo
    rw [hemax] at hhi
    constructor
    · omega
    · have hsum : D - 1 + (f.bias : Int) ≤ 2 * (f.bias : Int) := by omega
      rw [hbias] at hsum
      exact hsum

/-- The computed biased exponent field equals the specification's exponent
field under the normal-result domain condition. -/
theorem FDivV1.resExpOf_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isPosNormal a) (hb : f.isPosNormal b)
    (hdom : FDivV1.inNormalDomain f a b) :
    FDivV1.resExpOf f a b =
      BitVec.ofNat f.eBits
        (FDivV1.specUnbiasedExp f a b + (f.bias : Int)).toNat := by
  let A := FDivV1.significand f a
  let B := FDivV1.significand f b
  let D : Int :=
    ((f.expField a).toNat : Int) - ((f.expField b).toNat : Int)
  let E : Int := FDivV1.specUnbiasedExp f a b + (f.bias : Int)
  let F : Nat := E.toNat
  have ha1 : 1 ≤ (f.expField a).toNat := ha.2.1
  have ha2 : (f.expField a).toNat ≤ 2 ^ f.eBits - 2 := ha.2.2
  have hb1 : 1 ≤ (f.expField b).toNat := hb.2.1
  have hb2 : (f.expField b).toNat ≤ 2 ^ f.eBits - 2 := hb.2.2
  have hbounds := FDivV1.specExp_field_bounds f hf a b hdom
  have hE_nonneg : 0 ≤ E := by
    dsimp [E]
    omega
  have hFcast : (F : Int) = E := by
    dsimp [F]
    exact Int.toNat_of_nonneg hE_nonneg
  have hF_lt_int : (F : Int) < ((2 ^ f.eBits : Nat) : Int) := by
    have h := hbounds.2
    omega
  have hF_lt : F < 2 ^ f.eBits := by
    exact_mod_cast hF_lt_int
  have hdiff := FDivV1.expDiff_toInt f hf (f.expField a) (f.expField b)
    ha1 ha2 hb1 hb2
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF_lt]
  apply toNat_eq_of_toInt_bmod (d := F) hF_lt
  by_cases hBA : B ≤ A
  · have hBA_sign : FDivV1.significand f b
        ≤ FDivV1.significand f a := by
      simpa [A, B] using hBA
    have hmsb_true : FDivV1.msb f a b = true := by
      have h := FDivV1.quotient_msb_eq f hf a b
      rw [h]
      exact decide_eq_true hBA_sign
    have hresExp : FDivV1.resExpOf f a b =
        FDivV1.expDiffOf f a b + BitVec.ofNat f.eBits f.bias := by
      unfold FDivV1.resExpOf FDivV1.expAdjOf
      simp [hmsb_true]
    have hspec : FDivV1.specUnbiasedExp f a b = D := by
      dsimp [FDivV1.specUnbiasedExp, D]
      rw [ite_eq_left hBA_sign]
    have hFE : (F : Int) = D + (f.bias : Int) := by
      rw [hFcast]
      dsimp [E]
      rw [hspec]
    rw [hresExp, BitVec.toInt_add, FDivV1.expDiffOf, hdiff,
      ofNat_bias_toInt f hf, Int.bmod_add_bmod]
    change Int.bmod (D + (f.bias : Int)) (2 ^ f.eBits) =
      Int.bmod (F : Int) (2 ^ f.eBits)
    rw [hFE]
  · have hBA_neg : ¬ FDivV1.significand f b
        ≤ FDivV1.significand f a := by
      simpa [A, B] using hBA
    have hmsb_false : FDivV1.msb f a b = false := by
      have h := FDivV1.quotient_msb_eq f hf a b
      rw [h]
      exact decide_eq_false hBA_neg
    have hresExp : FDivV1.resExpOf f a b =
        (FDivV1.expDiffOf f a b - BitVec.ofNat f.eBits 1)
          + BitVec.ofNat f.eBits f.bias := by
      unfold FDivV1.resExpOf FDivV1.expAdjOf
      simp [hmsb_false]
    have hspec : FDivV1.specUnbiasedExp f a b = D - 1 := by
      dsimp [FDivV1.specUnbiasedExp, D]
      rw [ite_eq_right hBA_neg]
    have hFE : (F : Int) = (D - 1) + (f.bias : Int) := by
      rw [hFcast]
      dsimp [E]
      rw [hspec]
    rw [hresExp, BitVec.toInt_add, BitVec.toInt_sub, FDivV1.expDiffOf,
      hdiff, ofNat_one_toInt f hf, ofNat_bias_toInt f hf,
      Int.bmod_sub_bmod, Int.bmod_add_bmod]
    change Int.bmod ((D - 1) + (f.bias : Int)) (2 ^ f.eBits) =
      Int.bmod (F : Int) (2 ^ f.eBits)
    rw [hFE]

/-- FDivV1 computes the truncated normal quotient of two positive normal
operands on its supported domain, and leaves all exception flags clear. -/
theorem FDivV1_correct : FDivV1_correct_statement := by
  unfold FDivV1_correct_statement
  intro f hf a b rm tm ha hb hdom
  have hman := FDivV1.resManOf_eq_spec f hf a b
  have hexp := FDivV1.resExpOf_eq_spec f hf a b ha hb hdom
  unfold FDivV1 FDivV1.spec
  rw [hman, hexp]

end Fpu
