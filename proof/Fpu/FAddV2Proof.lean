import Fpu.FAddV2
import Fpu.FAddV2Spec
import Fpu.FAddV1Proof
import Fpu.BasicLemmas
import Lean.Elab.Tactic.Omega

/-!
# Correctness of FAddV2

This file contains the supporting lemmas and the final correctness theorem.
The bit-accurate implementation lives in `Fpu.FAddV2` and the mathematical
specification in `Fpu.FAddV2Spec`.
-/

namespace Fpu

/-- `roundBitOf` is the bit at position `d-1` of Y, equivalently the high bit
of `Y % 2^d`. -/
theorem FAddV2.roundBitOf_eq (f : Format) (my : BitVec f.mBits)
    (d : BitVec f.eBits) :
    FAddV2.roundBitOf f my d =
      decide (2 ^ (d.toNat - 1) ≤ (f.manWithOne my).toNat % 2 ^ d.toNat) := by
  let Y := (f.manWithOne my).toNat
  let dn := d.toNat
  unfold FAddV2.roundBitOf
  change (if dn = 0 then false else (Y / 2 ^ (dn - 1)) % 2 = 1) =
    decide (2 ^ (dn - 1) ≤ Y % 2 ^ dn)
  by_cases h0 : dn = 0
  · simp [h0, Y, Nat.mod_one]
  · have hdn : 1 ≤ dn := Nat.pos_of_ne_zero h0
    have hRlt : Y % 2 ^ dn < 2 ^ dn := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : (Y % 2 ^ dn).testBit (dn - 1) = Y.testBit (dn - 1) := by
      rw [Nat.testBit_mod_two_pow]
      simp [show dn - 1 < dn by omega]
    have h3 : (Y % 2 ^ dn).testBit (dn - 1) =
        decide (2 ^ (dn - 1) ≤ Y % 2 ^ dn) := by
      by_cases hle : 2 ^ (dn - 1) ≤ Y % 2 ^ dn
      · have hlt : Y % 2 ^ dn < 2 ^ ((dn - 1) + 1) := by
          have : (dn - 1) + 1 = dn := by omega
          rw [this]
          exact hRlt
        have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hle hlt
        simp [hle, ht]
      · have hlt : Y % 2 ^ dn < 2 ^ (dn - 1) := by omega
        have ht := Nat.testBit_lt_two_pow hlt
        simp [hle, ht]
    have hbit : decide ((Y / 2 ^ (dn - 1)) % 2 = 1) =
        decide (2 ^ (dn - 1) ≤ Y % 2 ^ dn) := by
      rw [← Nat.testBit_eq_decide_div_mod_eq]
      rw [← h2]
      exact h3
    simp only [h0, ite_false]
    exact hbit

end Fpu

namespace Fpu

private theorem mod_pow_min (Y m dn : Nat) (hY : Y < 2 ^ (m + 1)) :
    Y % 2 ^ Nat.min (m + 1) (dn - 1) = Y % 2 ^ (dn - 1) := by
  by_cases h : dn - 1 ≤ m + 1
  · have hk : Nat.min (m + 1) (dn - 1) = dn - 1 := Nat.min_eq_right h
    rw [hk]
  · have hgt : m + 1 < dn - 1 := by omega
    have hk : Nat.min (m + 1) (dn - 1) = m + 1 := Nat.min_eq_left (by omega)
    rw [hk]
    have h1 : Y % 2 ^ (m + 1) = Y := Nat.mod_eq_of_lt hY
    have h2 : Y % 2 ^ (dn - 1) = Y := by
      apply Nat.mod_eq_of_lt
      have hle : 2 ^ (m + 1) ≤ 2 ^ (dn - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [h1, h2]

/-- `stickyBitOf` is the OR of all bits strictly below the round bit,
equivalently whether the remainder modulo `2^(d-1)` is nonzero. -/
theorem FAddV2.stickyBitOf_eq (f : Format) (my : BitVec f.mBits)
    (d : BitVec f.eBits) :
    FAddV2.stickyBitOf f my d =
      decide (((f.manWithOne my).toNat % 2 ^ d.toNat)
        % 2 ^ (d.toNat - 1) ≠ 0) := by
  let Y := (f.manWithOne my).toNat
  let dn := d.toNat
  unfold FAddV2.stickyBitOf
  change decide (Y % 2 ^ Nat.min (f.mBits + 1) (dn - 1) ≠ 0) =
    decide ((Y % 2 ^ dn) % 2 ^ (dn - 1) ≠ 0)
  by_cases h0 : dn = 0
  · simp [h0, Y, Nat.mod_one]
  · have hdn : 1 ≤ dn := Nat.pos_of_ne_zero h0
    have hYlt : Y < 2 ^ (f.mBits + 1) := by
      dsimp [Y]
      exact (f.manWithOne my).isLt
    have hmodk : Y % 2 ^ Nat.min (f.mBits + 1) (dn - 1) = Y % 2 ^ (dn - 1) :=
      mod_pow_min Y f.mBits dn hYlt
    have hmod : (Y % 2 ^ dn) % 2 ^ (dn - 1) = Y % 2 ^ (dn - 1) := by
      rw [Nat.mod_mod_of_dvd Y (Nat.pow_dvd_pow 2 (show dn - 1 ≤ dn by omega))]
    rw [hmodk, hmod]

end Fpu

namespace Fpu

/-- Boolean simplification of the hardware rounding logic. -/
theorem FAddV2.roundingLogic_eq (rm : RoundingMode) (sign roundBit stickyBit lsb : Bool) :
    FAddV2.roundingLogic rm sign roundBit stickyBit lsb =
      match rm with
      | .RNE => roundBit && (stickyBit || lsb)
      | .RTZ => false
      | .RUP => (!sign) && (roundBit || stickyBit)
      | .RDN => sign && (roundBit || stickyBit)
      | .RNA => roundBit := by
  cases rm <;> cases sign <;> cases roundBit <;> cases stickyBit <;> cases lsb <;>
    simp [FAddV2.roundingLogic]

/-- The positive-sign specialization of the rounding logic. -/
theorem FAddV2.roundingLogic_positive (rm : RoundingMode)
    (roundBit stickyBit lsb : Bool) :
    FAddV2.roundingLogic rm false roundBit stickyBit lsb =
      match rm with
      | .RNE => roundBit && (stickyBit || lsb)
      | .RTZ => false
      | .RUP => roundBit || stickyBit
      | .RDN => false
      | .RNA => roundBit := by
  rw [FAddV2.roundingLogic_eq]
  cases rm <;> simp

end Fpu

namespace Fpu

/-- For a remainder `r < 2h`, being at or above half and having a nonzero
lower part is the same as being strictly above half. -/
theorem half_le_and_mod_ne_iff_lt (h r : Nat) (_hpos : 0 < h) (hr : r < 2 * h) :
    (h ≤ r ∧ r % h ≠ 0) ↔ h < r := by
  by_cases hle : h ≤ r
  · have hdiv : r / h = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have hmod : r % h = r - h := by
      rw [Nat.mod_eq_sub, hdiv, Nat.mul_one]
    constructor
    · rintro ⟨_, hne⟩
      rw [hmod] at hne
      omega
    · intro hlt
      exact ⟨hle, by rw [hmod]; omega⟩
  · have hlt : r < h := by omega
    constructor
    · rintro ⟨hle', _⟩; exact absurd hle' hle
    · intro hlt'
      exact absurd (by omega : h ≤ r) hle

/-- For a remainder `r < 2h`, being at or above half or having a nonzero lower
part is the same as being nonzero. -/
theorem half_le_or_mod_ne_iff_pos (h r : Nat) (_hpos : 0 < h) (hr : r < 2 * h) :
    (h ≤ r ∨ r % h ≠ 0) ↔ 0 < r := by
  by_cases hle : h ≤ r
  · constructor
    · intro _; omega
    · intro _; left; exact hle
  · have hlt : r < h := by omega
    have hmod : r % h = r := Nat.mod_eq_of_lt hlt
    constructor
    · intro hor
      rcases hor with hle' | hne
      · exact absurd hle' hle
      · rw [hmod] at hne; omega
    · intro hrpos
      right
      rw [hmod]
      omega

/-- For a remainder `r < 2h`, being at or above half with a nonzero lower
part or an odd kept significand is the same as being above half or exactly at
half with an odd kept significand. -/
theorem half_le_and_mod_ne_or_odd_iff (h r q : Nat) (_hpos : 0 < h)
    (hr : r < 2 * h) :
    (h ≤ r ∧ (r % h ≠ 0 ∨ q % 2 = 1))
      ↔ (h < r ∨ (r = h ∧ q % 2 = 1)) := by
  by_cases hle : h ≤ r
  · have hdiv : r / h = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have hmod : r % h = r - h := by
      rw [Nat.mod_eq_sub, hdiv, Nat.mul_one]
    constructor
    · rintro ⟨_, hmodne | hq⟩
      · left
        rw [hmod] at hmodne
        omega
      · by_cases hlt : h < r
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, hq⟩
    · intro hor
      rcases hor with hlt | ⟨heq, hq⟩
      · exact ⟨hle, Or.inl (by rw [hmod]; omega)⟩
      · exact ⟨hle, Or.inr hq⟩
  · have hlt : r < h := by omega
    constructor
    · rintro ⟨hle', _⟩
      exact absurd hle' hle
    · intro hor
      rcases hor with hlt' | ⟨heq, _⟩
      · omega
      · omega

/-- The guard/sticky rounding logic agrees with exact-remainder rounding for
positive operands. -/
theorem FAddV2.roundingLogic_grs (rm : RoundingMode) (q r u : Nat)
    (hu : 1 ≤ u) (hr : r < 2 ^ u) :
    FAddV2.roundingLogic rm false
        (decide (2 ^ (u - 1) ≤ r))
        (decide (r % 2 ^ (u - 1) ≠ 0))
        (decide (q % 2 = 1))
      = FAddV2.roundIncrementBool rm q r u := by
  let h := 2 ^ (u - 1)
  have hpos : 0 < h := Nat.two_pow_pos _
  have hpow : 2 ^ u = 2 * h := by
    dsimp [h]
    have h2 : 2 ^ ((u - 1) + 1) = 2 ^ u := by
      rw [show (u - 1) + 1 = u by omega]
    rw [← h2, Nat.pow_succ, Nat.mul_comm]
  have hr' : r < 2 * h := by simpa [hpow] using hr
  rw [FAddV2.roundingLogic_positive]
  cases rm with
  | RNE =>
    dsimp [FAddV2.roundIncrementBool]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact half_le_and_mod_ne_or_odd_iff h r q hpos hr'
  | RNA => rfl
  | RUP =>
    dsimp [FAddV2.roundIncrementBool]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact half_le_or_mod_ne_iff_pos h r hpos hr'
  | RTZ => rfl
  | RDN => rfl

end Fpu

namespace Fpu

/-- The leading-bit position of the exact sum, after subtracting the mantissa
width, is the normalized exponent position of the aligned sum. -/
theorem FAddV2.u_eq (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) :
    Nat.log2 (FAddV1.exactSumXY f ex ey mx my) - f.mBits =
      ex.toNat - 1 +
        (if (FAddV1.align f ex ey mx my).getLsbD (f.mBits + 1) then 1 else 0) := by
  let s := FAddV1.align f ex ey mx my
  let V := FAddV1.exactSumXY f ex ey mx my
  let X := 2 ^ f.mBits + mx.toNat
  let Y := 2 ^ f.mBits + my.toNat
  let d := ex.toNat - ey.toNat
  let S := s.toNat
  let Rtail := Y % 2 ^ d
  let R' := Rtail * 2 ^ (ey.toNat - 1)
  change Nat.log2 V - f.mBits =
    ex.toNat - 1 + (if s.getLsbD (f.mBits + 1) then 1 else 0)
  have hS : S = X + Y / 2 ^ d :=
    FAddV1.align_toNat f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hXlo : 2 ^ f.mBits ≤ X := by dsimp [X]; omega
  have hYlo : 2 ^ f.mBits ≤ Y := by dsimp [Y]; omega
  have hXhi : X < 2 ^ (f.mBits + 1) := by
    dsimp [X]
    have h := mx.isLt
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hYhi : Y < 2 ^ (f.mBits + 1) := by
    dsimp [Y]
    have h := my.isLt
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hSlo : 2 ^ f.mBits ≤ S := by
    rw [hS]
    have hz : 0 ≤ Y / 2 ^ d := Nat.zero_le _
    omega
  have hShi : S < 2 ^ (f.mBits + 2) := by
    rw [hS]
    have hdiv : Y / 2 ^ d ≤ Y := Nat.div_le_self _ _
    have hp : 2 ^ (f.mBits + 2) = 2 ^ (f.mBits + 1) * 2 := by
      rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
    omega
  have hcarry : s.getLsbD (f.mBits + 1) = true ↔ 2 ^ (f.mBits + 1) ≤ S := by
    have hh : s.toNat < 2 ^ ((f.mBits + 1) + 1) := by
      have h : 2 ^ ((f.mBits + 1) + 1) = 2 ^ (f.mBits + 2) := by
        rw [show (f.mBits + 1) + 1 = f.mBits + 2 by omega]
      rw [h]
      exact hShi
    have h := getLsbD_eq_true_iff_two_pow_le s (f.mBits + 1) hh
    simpa [S] using h
  have hVeq : V = S * 2 ^ (ex.toNat - 1) + R' := by
    dsimp [V, S, s, R']
    simpa [X, Y, d, Rtail] using
      FAddV1.exactSumXY_decomp f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hRtail_lt : Rtail < 2 ^ d := by
    dsimp [Rtail]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow_ex : 2 ^ (ex.toNat - 1) = 2 ^ d * 2 ^ (ey.toNat - 1) := by
    have hex : ex.toNat = ey.toNat + d := by dsimp [d]; omega
    rw [hex]
    have hsub : ey.toNat + d - 1 = d + (ey.toNat - 1) := by omega
    rw [hsub, Nat.pow_add]
  have hR'lt : R' < 2 ^ (ex.toNat - 1) := by
    dsimp [R']
    rw [hpow_ex]
    exact Nat.mul_lt_mul_of_pos_right hRtail_lt (Nat.two_pow_pos _)
  by_cases hc : s.getLsbD (f.mBits + 1) = true
  · have hSlo2 : 2 ^ (f.mBits + 1) ≤ S := hcarry.mp hc
    have hShi2 : S < 2 ^ ((f.mBits + 1) + 1) := by
      have h : 2 ^ ((f.mBits + 1) + 1) = 2 ^ (f.mBits + 2) := by
        rw [show (f.mBits + 1) + 1 = f.mBits + 2 by omega]
      rw [h]
      exact hShi
    have hK := log2_scaled S R' (ex.toNat - 1) (f.mBits + 1) hSlo2 hShi2 hR'lt
    have hK' : Nat.log2 V = (f.mBits + 1) + (ex.toNat - 1) := by
      rw [hVeq]
      exact hK
    simp only [hc, ite_true]
    rw [hK']
    omega
  · have hcf : s.getLsbD (f.mBits + 1) = false := by
      cases h : s.getLsbD (f.mBits + 1) with
      | false => rfl
      | true => exact absurd h hc
    have hSlt : S < 2 ^ (f.mBits + 1) := by
      have hnot : ¬ 2 ^ (f.mBits + 1) ≤ S := fun hle => hc (hcarry.mpr hle)
      omega
    have hK := log2_scaled S R' (ex.toNat - 1) f.mBits hSlo hSlt hR'lt
    have hK' : Nat.log2 V = f.mBits + (ex.toNat - 1) := by
      rw [hVeq]
      exact hK
    simp only [hcf, Bool.false_eq_true, ite_false]
    rw [hK']
    omega

end Fpu

namespace Fpu

/-- Taking the remainder at the lower scale `2^(ex-1)` drops the aligned high
part. -/
theorem mod_scaled (S R ex : Nat) (hR : R < 2 ^ (ex - 1)) :
    (S * 2 ^ (ex - 1) + R) % 2 ^ (ex - 1) = R := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR]

/-- Removing one normalization bit from `S` leaves `S % 2` at the new scale. -/
theorem mod_add_scaled (S R ex : Nat) (hex : 1 ≤ ex) (hR : R < 2 ^ (ex - 1)) :
    (S * 2 ^ (ex - 1) + R) % 2 ^ ex =
      (S % 2) * 2 ^ (ex - 1) + R := by
  let q := S / 2
  let r := S % 2
  have hSdecomp : S = 2 * q + r := by
    dsimp [q, r]
    exact (Nat.div_add_mod S 2).symm
  have hpow : 2 ^ (ex - 1) * 2 = 2 ^ ex := by
    have h1 : 2 ^ ((ex - 1) + 1) = 2 ^ (ex - 1) * 2 := Nat.pow_succ _ _
    have h2 : (ex - 1) + 1 = ex := by omega
    rw [h2] at h1
    exact h1.symm
  have hdouble : (2 * q) * 2 ^ (ex - 1) = q * 2 ^ ex := by
    calc
      (2 * q) * 2 ^ (ex - 1) = 2 * (q * 2 ^ (ex - 1)) := by rw [Nat.mul_assoc]
      _ = (q * 2 ^ (ex - 1)) * 2 := by rw [Nat.mul_comm]
      _ = q * (2 ^ (ex - 1) * 2) := by rw [Nat.mul_assoc]
      _ = q * 2 ^ ex := by rw [hpow]
  have hVeq : S * 2 ^ (ex - 1) + R = q * 2 ^ ex + (r * 2 ^ (ex - 1) + R) := by
    change S * 2 ^ (ex - 1) + R = q * 2 ^ ex + (r * 2 ^ (ex - 1) + R)
    rw [hSdecomp, Nat.add_mul, hdouble]
    ac_rfl
  have hXlt : r * 2 ^ (ex - 1) + R < 2 ^ ex := by
    have hsmod : r < 2 := by
      dsimp [r]
      exact Nat.mod_lt _ (by omega)
    have hsle : r ≤ 1 := by omega
    have hmul : r * 2 ^ (ex - 1) ≤ 2 ^ (ex - 1) := by
      simpa using Nat.mul_le_mul_right (2 ^ (ex - 1)) hsle
    rw [← hpow]
    omega
  change (S * 2 ^ (ex - 1) + R) % 2 ^ ex = r * 2 ^ (ex - 1) + R
  calc
    (S * 2 ^ (ex - 1) + R) % 2 ^ ex =
        (q * 2 ^ ex + (r * 2 ^ (ex - 1) + R)) % 2 ^ ex := by
      rw [hVeq]
    _ = ((r * 2 ^ (ex - 1) + R) + q * 2 ^ ex) % 2 ^ ex := by
      rw [Nat.add_comm]
    _ = (r * 2 ^ (ex - 1) + R) % 2 ^ ex := by
      rw [Nat.add_mul_mod_self_right]
    _ = r * 2 ^ (ex - 1) + R := Nat.mod_eq_of_lt hXlt

end Fpu

namespace Fpu

/-- The exact remainder after truncation is the low part of the aligned sum,
with an extra bit only when normalization carried. -/
theorem FAddV2.rem_eq (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) :
    let s := FAddV1.align f ex ey mx my
    let V := FAddV1.exactSumXY f ex ey mx my
    let u := Nat.log2 V - f.mBits
    V % 2 ^ u =
      if s.getLsbD (f.mBits + 1) then
        (s.toNat % 2) * 2 ^ (ex.toNat - 1)
          + ((2 ^ f.mBits + my.toNat) % 2 ^ (ex.toNat - ey.toNat))
            * 2 ^ (ey.toNat - 1)
      else
        ((2 ^ f.mBits + my.toNat) % 2 ^ (ex.toNat - ey.toNat))
          * 2 ^ (ey.toNat - 1) := by
  let s := FAddV1.align f ex ey mx my
  let V := FAddV1.exactSumXY f ex ey mx my
  let u := Nat.log2 V - f.mBits
  let d := ex.toNat - ey.toNat
  let S := s.toNat
  let Rtail := (2 ^ f.mBits + my.toNat) % 2 ^ d
  let R' := Rtail * 2 ^ (ey.toNat - 1)
  change V % 2 ^ u =
    if s.getLsbD (f.mBits + 1) then
      (S % 2) * 2 ^ (ex.toNat - 1) + R'
    else R'
  have hVeq : V = S * 2 ^ (ex.toNat - 1) + R' := by
    dsimp [V, S, s, R', Rtail, d]
    simpa using
      FAddV1.exactSumXY_decomp f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hRtail_lt : Rtail < 2 ^ d := by
    dsimp [Rtail]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow_ex : 2 ^ (ex.toNat - 1) = 2 ^ d * 2 ^ (ey.toNat - 1) := by
    have hex : ex.toNat = ey.toNat + d := by dsimp [d]; omega
    rw [hex]
    have hsub : ey.toNat + d - 1 = d + (ey.toNat - 1) := by omega
    rw [hsub, Nat.pow_add]
  have hR'lt : R' < 2 ^ (ex.toNat - 1) := by
    dsimp [R']
    rw [hpow_ex]
    exact Nat.mul_lt_mul_of_pos_right hRtail_lt (Nat.two_pow_pos _)
  have hu := FAddV2.u_eq f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hu_s : u = ex.toNat - 1 + (if s.getLsbD (f.mBits + 1) then 1 else 0) := by
    dsimp [u]
    rw [hu]
  by_cases hc : s.getLsbD (f.mBits + 1) = true
  · have hu' : u = ex.toNat := by
      rw [hu_s]
      have hif : (if s.getLsbD (f.mBits + 1) then 1 else 0) = 1 := by
        rw [hc]
        simp
      rw [hif]
      omega
    have hmod := mod_add_scaled S R' ex.toNat hx1 hR'lt
    simp only [hc, ite_true]
    rw [hu', hVeq]
    exact hmod
  · have hcf : s.getLsbD (f.mBits + 1) = false := by
      cases h : s.getLsbD (f.mBits + 1) with
      | false => rfl
      | true => exact absurd h hc
    have hu' : u = ex.toNat - 1 := by
      rw [hu_s]
      have hif : (if s.getLsbD (f.mBits + 1) then 1 else 0) = 0 := by
        rw [hcf]
        simp
      rw [hif]
      simp
    have hmod := mod_scaled S R' ex.toNat hR'lt
    simp only [hcf, Bool.false_eq_true, ite_false]
    rw [hu', hVeq]
    exact hmod

end Fpu

namespace Fpu

/-- The least significant bit of a bit vector is the parity of its natural
value. -/
theorem getLsbD_zero_decide (x : BitVec w) :
    x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_zero x.toNat

/-- Comparing a bit at the half value in a two-bit significand. -/
theorem decide_half_le_add (s r H : Nat) (hs : s < 2) (hr : r < H) :
    decide (H ≤ s * H + r) = decide (s = 1) := by
  have hs' : s = 0 ∨ s = 1 := by omega
  rcases hs' with h | h
  · subst s
    have hnot : ¬ H ≤ r := by omega
    simp [hnot]
  · subst s
    simp

theorem mul_le_mul_iff_right (a b T : Nat) (hT : 0 < T) :
    a * T ≤ b * T ↔ a ≤ b := by
  constructor
  · intro h
    exact Nat.le_of_mul_le_mul_right h hT
  · intro h
    exact Nat.mul_le_mul_right T h

theorem mul_mod_mul_ne_zero_iff (a b T : Nat) (hT : 0 < T) :
    (a * T % (b * T) ≠ 0) ↔ (a % b ≠ 0) := by
  rw [Nat.mul_mod_mul_right T a b]
  constructor
  · intro h h0
    apply h
    rw [h0, Nat.zero_mul]
  · intro h h0
    rcases Nat.mul_eq_zero.mp h0 with h1 | h1
    · exact h h1
    · omega

theorem or_decide_eq_decide_or (P Q : Prop) [Decidable P] [Decidable Q] :
    (decide P || decide Q) = decide (P ∨ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

end Fpu

namespace Fpu

theorem mod_ne_or_half_le_iff_ne_zero (h r : Nat) (hpos : 0 < h) (hr : r < 2 * h) :
    (r % h ≠ 0 ∨ h ≤ r) ↔ r ≠ 0 := by
  have h1 := half_le_or_mod_ne_iff_pos h r hpos hr
  rw [or_comm]
  exact h1.trans Nat.pos_iff_ne_zero

theorem mul_ne_zero_iff_right (a T : Nat) (hT : 0 < T) :
    a * T ≠ 0 ↔ a ≠ 0 := by
  constructor
  · intro h h0
    apply h
    rw [h0, Nat.zero_mul]
  · intro h h0
    rcases Nat.mul_eq_zero.mp h0 with h1 | h1
    · exact h h1
    · omega

end Fpu

namespace Fpu

/-- The guard and sticky bits computed by the FAddV2 alignment are exactly the
bits of the exact remainder after truncation. -/
theorem FAddV2.grs_eq (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) :
    let s := FAddV1.align f ex ey mx my
    let V := FAddV1.exactSumXY f ex ey mx my
    let u := Nat.log2 V - f.mBits
    let R := V % 2 ^ u
    let rd := f.expActual ex - f.expActual ey
    (if s.getLsbD (f.mBits + 1) then s.getLsbD 0
        else FAddV2.roundBitOf f my rd) = decide (2 ^ (u - 1) ≤ R) ∧
    (if s.getLsbD (f.mBits + 1) then
        (FAddV2.stickyBitOf f my rd || FAddV2.roundBitOf f my rd)
      else FAddV2.stickyBitOf f my rd) = decide (R % 2 ^ (u - 1) ≠ 0) := by
  let s := FAddV1.align f ex ey mx my
  let V := FAddV1.exactSumXY f ex ey mx my
  let u := Nat.log2 V - f.mBits
  let R := V % 2 ^ u
  let rd := f.expActual ex - f.expActual ey
  let d := ex.toNat - ey.toNat
  let S := s.toNat
  let T := 2 ^ (ey.toNat - 1)
  let Rtail := (2 ^ f.mBits + my.toNat) % 2 ^ d
  let R' := Rtail * T
  change
    (if s.getLsbD (f.mBits + 1) then s.getLsbD 0
        else FAddV2.roundBitOf f my rd) = decide (2 ^ (u - 1) ≤ R) ∧
    (if s.getLsbD (f.mBits + 1) then
        (FAddV2.stickyBitOf f my rd || FAddV2.roundBitOf f my rd)
      else FAddV2.stickyBitOf f my rd) = decide (R % 2 ^ (u - 1) ≠ 0)
  have hY : (f.manWithOne my).toNat = 2 ^ f.mBits + my.toNat :=
    manWithOne_toNat f hf my
  have hrd : rd.toNat = d :=
    expActual_sub_toNat f hf ex ey hx1 hx2 hy1 hy2 hge
  have hT : 0 < T := Nat.two_pow_pos _
  have hRtail_lt : Rtail < 2 ^ d := by
    dsimp [Rtail]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow_ex : 2 ^ (ex.toNat - 1) = 2 ^ d * T := by
    have hex : ex.toNat = ey.toNat + d := by dsimp [d]; omega
    rw [hex]
    have hsub : ey.toNat + d - 1 = d + (ey.toNat - 1) := by omega
    rw [hsub, Nat.pow_add]
  have hR'lt : R' < 2 ^ (ex.toNat - 1) := by
    dsimp [R']
    rw [hpow_ex]
    exact Nat.mul_lt_mul_of_pos_right hRtail_lt hT
  have hrem : R =
      if s.getLsbD (f.mBits + 1) then
        (S % 2) * 2 ^ (ex.toNat - 1) + R'
      else R' := by
    dsimp [R, u, V, s, S, R', Rtail, T, d]
    simpa [Rtail, R', T, d] using
      FAddV2.rem_eq f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hu := FAddV2.u_eq f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hu_s : u = ex.toNat - 1 + (if s.getLsbD (f.mBits + 1) then 1 else 0) := by
    dsimp [u]
    rw [hu]
  have hrd_eq : FAddV2.roundBitOf f my rd = decide (2 ^ (d - 1) ≤ Rtail) := by
    have h := FAddV2.roundBitOf_eq f my rd
    rw [hrd, hY] at h
    simpa [Rtail] using h
  have hstk_eq : FAddV2.stickyBitOf f my rd =
      decide (Rtail % 2 ^ (d - 1) ≠ 0) := by
    have h := FAddV2.stickyBitOf_eq f my rd
    rw [hrd, hY] at h
    simpa [Rtail] using h
  by_cases hc : s.getLsbD (f.mBits + 1) = true
  · have hu' : u = ex.toNat := by
      rw [hu_s]
      have hif : (if s.getLsbD (f.mBits + 1) then 1 else 0) = 1 := by
        rw [hc]; simp
      rw [hif]
      omega
    have hRtm : R = (S % 2) * 2 ^ (ex.toNat - 1) + R' := by
      rw [hrem]
      simp only [hc, ite_true]
    have hlsb : s.getLsbD 0 = decide (S % 2 = 1) := by
      dsimp [S]
      exact getLsbD_zero_decide s
    have hround : s.getLsbD 0 = decide (2 ^ (u - 1) ≤ R) := by
      rw [hu', hlsb, hRtm]
      exact (decide_half_le_add (S % 2) R' (2 ^ (ex.toNat - 1))
        (Nat.mod_lt _ (by omega)) hR'lt).symm
    have hRmod : R % 2 ^ (ex.toNat - 1) = R' := by
      rw [hRtm]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR'lt]
    have hRtail_lt2 : Rtail < 2 * 2 ^ (d - 1) := by
      by_cases hd0 : d = 0
      · have hlt1 : Rtail < 1 := by simpa [hd0] using hRtail_lt
        simp [hd0]
        omega
      · have hdpos : 1 ≤ d := by omega
        have hp : 2 ^ d = 2 * 2 ^ (d - 1) := by
          have h1 : 2 ^ ((d - 1) + 1) = 2 ^ d := by
            rw [show (d - 1) + 1 = d by omega]
          rw [← h1, Nat.pow_succ, Nat.mul_comm]
        simpa [hp] using hRtail_lt
    have hor : (decide (Rtail % 2 ^ (d - 1) ≠ 0) || decide (2 ^ (d - 1) ≤ Rtail)) =
        decide (Rtail ≠ 0) := by
      rw [or_decide_eq_decide_or]
      exact decide_eq_decide.mpr
        (mod_ne_or_half_le_iff_ne_zero (2 ^ (d - 1)) Rtail
          (Nat.two_pow_pos _) hRtail_lt2)
    have hsticky : (FAddV2.stickyBitOf f my rd || FAddV2.roundBitOf f my rd) =
        decide (R % 2 ^ (u - 1) ≠ 0) := by
      rw [hu', hstk_eq, hrd_eq, hor]
      apply decide_eq_decide.mpr
      rw [hRmod]
      simpa [R'] using (mul_ne_zero_iff_right Rtail T hT).symm
    rw [hc]
    exact ⟨hround, hsticky⟩
  · have hcf : s.getLsbD (f.mBits + 1) = false := by
      cases h : s.getLsbD (f.mBits + 1) with
      | false => rfl
      | true => exact absurd h hc
    have hu' : u = ex.toNat - 1 := by
      rw [hu_s]
      have hif : (if s.getLsbD (f.mBits + 1) then 1 else 0) = 0 := by
        rw [hcf]; simp
      rw [hif]
      simp
    have hR : R = R' := by
      rw [hrem]
      simp only [hcf, Bool.false_eq_true, ite_false]
    by_cases hd0 : d = 0
    · have hRtail0 : Rtail = 0 := by
        dsimp [Rtail]
        rw [hd0]
        change (2 ^ f.mBits + my.toNat) % 1 = 0
        rw [Nat.mod_one]
      have hR'0 : R' = 0 := by
        dsimp [R']
        rw [hRtail0, Nat.zero_mul]
      have hR0 : R = 0 := by rw [hR, hR'0]
      have hHd1 : 2 ^ (d - 1) = 1 := by
        simp [hd0]
      have hround : FAddV2.roundBitOf f my rd = decide (2 ^ (u - 1) ≤ R) := by
        rw [hrd_eq, hHd1, hRtail0, hR0]
        have hpos : 0 < 2 ^ (u - 1) := Nat.two_pow_pos _
        have hnot : ¬ 2 ^ (u - 1) ≤ 0 := by omega
        simp [hnot]
      have hsticky : FAddV2.stickyBitOf f my rd = decide (R % 2 ^ (u - 1) ≠ 0) := by
        rw [hstk_eq, hHd1, hRtail0, hR0]
        simp
      rw [hcf]
      exact ⟨hround, hsticky⟩
    · have hdpos : 1 ≤ d := by omega
      have hpow_u : 2 ^ (u - 1) = 2 ^ (d - 1) * T := by
        have hu_minus : u - 1 = (d - 1) + (ey.toNat - 1) := by
          rw [hu']
          omega
        rw [hu_minus, Nat.pow_add]
      have hround : FAddV2.roundBitOf f my rd = decide (2 ^ (u - 1) ≤ R) := by
        rw [hrd_eq, hR, hpow_u]
        apply decide_eq_decide.mpr
        exact (mul_le_mul_iff_right (2 ^ (d - 1)) Rtail T hT).symm
      have hsticky : FAddV2.stickyBitOf f my rd = decide (R % 2 ^ (u - 1) ≠ 0) := by
        rw [hstk_eq, hR, hpow_u]
        apply decide_eq_decide.mpr
        exact (mul_mod_mul_ne_zero_iff Rtail (2 ^ (d - 1)) T hT).symm
      rw [hcf]
      exact ⟨hround, hsticky⟩

end Fpu

namespace Fpu

/-- The truncated significand `specQXY` is a normal `(mBits+1)`-bit
significand. -/
theorem FAddV2.specQ_bounds (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) (_hx1 : 1 ≤ ex.toNat) (_hy1 : 1 ≤ ey.toNat) :
    2 ^ f.mBits ≤ FAddV2.specQXY f ex ey mx my ∧
      FAddV2.specQXY f ex ey mx my < 2 ^ (f.mBits + 1) := by
  let V := FAddV1.exactSumXY f ex ey mx my
  let K := Nat.log2 V
  let u := K - f.mBits
  let Q := V / 2 ^ u
  change 2 ^ f.mBits ≤ Q ∧ Q < 2 ^ (f.mBits + 1)
  have hterm1 : 2 ^ f.mBits ≤ (2 ^ f.mBits + mx.toNat) * 2 ^ (ex.toNat - 1) := by
    calc
      2 ^ f.mBits = 2 ^ f.mBits * 1 := (Nat.mul_one _).symm
      _ ≤ (2 ^ f.mBits + mx.toNat) * 2 ^ (ex.toNat - 1) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.one_le_two_pow)
  have hterm2 : 2 ^ f.mBits ≤ (2 ^ f.mBits + my.toNat) * 2 ^ (ey.toNat - 1) := by
    calc
      2 ^ f.mBits = 2 ^ f.mBits * 1 := (Nat.mul_one _).symm
      _ ≤ (2 ^ f.mBits + my.toNat) * 2 ^ (ey.toNat - 1) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.one_le_two_pow)
  have hVlo : 2 ^ (f.mBits + 1) ≤ V := by
    have hts := Nat.add_le_add hterm1 hterm2
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits + 2 ^ f.mBits := by
      rw [Nat.pow_succ]
      omega
    rw [hp]
    simpa [V, FAddV1.exactSumXY] using hts
  have hVne : V ≠ 0 := by
    have hp : 0 < 2 ^ (f.mBits + 1) := Nat.two_pow_pos _
    omega
  have hK : f.mBits + 1 ≤ K := (Nat.le_log2 hVne).2 hVlo
  have hKd : K = f.mBits + u := by dsimp [u]; omega
  have hQlo : 2 ^ f.mBits ≤ Q := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos u)]
    have hlog : 2 ^ K ≤ V := Nat.log2_self_le hVne
    have hpow : 2 ^ f.mBits * 2 ^ u = 2 ^ K := by
      rw [← Nat.pow_add, hKd]
    rw [hpow]
    exact hlog
  have hQhi : Q < 2 ^ (f.mBits + 1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos u)]
    have hVlt : V < 2 ^ (K + 1) := Nat.lt_log2_self
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ u = 2 ^ (K + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow]
    exact hVlt
  exact ⟨hQlo, hQhi⟩

/-- The truncated significand is the aligned sum `S`, except that on a carry
it is `S / 2`. -/
theorem FAddV2.specQ_eq (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) :
    FAddV2.specQXY f ex ey mx my =
      if (FAddV1.align f ex ey mx my).getLsbD (f.mBits + 1) then
        (FAddV1.align f ex ey mx my).toNat / 2
      else (FAddV1.align f ex ey mx my).toNat := by
  let s := FAddV1.align f ex ey mx my
  let V := FAddV1.exactSumXY f ex ey mx my
  let u := Nat.log2 V - f.mBits
  let Q := V / 2 ^ u
  let d := ex.toNat - ey.toNat
  let S := s.toNat
  let T := 2 ^ (ey.toNat - 1)
  let Rtail := (2 ^ f.mBits + my.toNat) % 2 ^ d
  let R' := Rtail * T
  change Q = if s.getLsbD (f.mBits + 1) then S / 2 else S
  have hVeq : V = S * 2 ^ (ex.toNat - 1) + R' := by
    dsimp [V, S, s, R', Rtail, T, d]
    simpa using
      FAddV1.exactSumXY_decomp f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hRtail_lt : Rtail < 2 ^ d := by
    dsimp [Rtail]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow_ex : 2 ^ (ex.toNat - 1) = 2 ^ d * T := by
    have hex : ex.toNat = ey.toNat + d := by dsimp [d]; omega
    rw [hex]
    have hsub : ey.toNat + d - 1 = d + (ey.toNat - 1) := by omega
    rw [hsub, Nat.pow_add]
  have hR'lt : R' < 2 ^ (ex.toNat - 1) := by
    dsimp [R']
    rw [hpow_ex]
    exact Nat.mul_lt_mul_of_pos_right hRtail_lt (Nat.two_pow_pos _)
  have hu_s : u = ex.toNat - 1 + (if s.getLsbD (f.mBits + 1) then 1 else 0) := by
    dsimp [u]
    rw [FAddV2.u_eq f hf ex ey mx my hx1 hx2 hy1 hy2 hge]
  by_cases hc : s.getLsbD (f.mBits + 1) = true
  · have hu' : u = ex.toNat := by
      rw [hu_s]
      have hif : (if s.getLsbD (f.mBits + 1) then 1 else 0) = 1 := by
        rw [hc]; simp
      rw [hif]
      omega
    have hmod := div_scaled_two S R' (ex.toNat - 1) hR'lt
    have hsub : (ex.toNat - 1) + 1 = ex.toNat := by omega
    rw [hsub, ← hVeq] at hmod
    rw [hc]
    simpa [Q, hu'] using hmod
  · have hcf : s.getLsbD (f.mBits + 1) = false := by
      cases h : s.getLsbD (f.mBits + 1) with
      | false => rfl
      | true => exact absurd h hc
    have hu' : u = ex.toNat - 1 := by
      rw [hu_s]
      have hif : (if s.getLsbD (f.mBits + 1) then 1 else 0) = 0 := by
        rw [hcf]; simp
      rw [hif]
      simp
    have hmod := div_scaled S R' (ex.toNat - 1) hR'lt
    rw [← hVeq] at hmod
    rw [hcf]
    simpa [Q, hu'] using hmod

end Fpu

namespace Fpu

theorem FAddV2.exactSumXY_ge (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) :
    2 ^ (f.mBits + 1) ≤ FAddV1.exactSumXY f ex ey mx my := by
  have hterm1 : 2 ^ f.mBits ≤ (2 ^ f.mBits + mx.toNat) * 2 ^ (ex.toNat - 1) := by
    calc
      2 ^ f.mBits = 2 ^ f.mBits * 1 := (Nat.mul_one _).symm
      _ ≤ (2 ^ f.mBits + mx.toNat) * 2 ^ (ex.toNat - 1) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.one_le_two_pow)
  have hterm2 : 2 ^ f.mBits ≤ (2 ^ f.mBits + my.toNat) * 2 ^ (ey.toNat - 1) := by
    calc
      2 ^ f.mBits = 2 ^ f.mBits * 1 := (Nat.mul_one _).symm
      _ ≤ (2 ^ f.mBits + my.toNat) * 2 ^ (ey.toNat - 1) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.one_le_two_pow)
  have hts := Nat.add_le_add hterm1 hterm2
  have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits + 2 ^ f.mBits := by
    rw [Nat.pow_succ]
    omega
  rw [hp]
  exact hts

theorem FAddV2.specU_pos (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) :
    1 ≤ FAddV2.specUXY f ex ey mx my := by
  let V := FAddV1.exactSumXY f ex ey mx my
  have hVlo : 2 ^ (f.mBits + 1) ≤ V := FAddV2.exactSumXY_ge f ex ey mx my
  have hVne : V ≠ 0 := by
    have hpos : 0 < 2 ^ (f.mBits + 1) := Nat.two_pow_pos _
    omega
  have hK : f.mBits + 1 ≤ Nat.log2 V := (Nat.le_log2 hVne).2 hVlo
  dsimp [FAddV2.specUXY]
  change 1 ≤ Nat.log2 V - f.mBits
  omega

theorem FAddV2.roundIncrement_zero (rm : RoundingMode) (q u : Nat) :
    FAddV2.roundIncrement rm q 0 u = 0 := by
  have hpos : 0 < 2 ^ (u - 1) := Nat.two_pow_pos _
  have hlt : ¬ 2 ^ (u - 1) < 0 := by omega
  have hle : ¬ 2 ^ (u - 1) ≤ 0 := by omega
  have hne : (0 : Nat) ≠ 2 ^ (u - 1) := by omega
  unfold FAddV2.roundIncrement FAddV2.roundIncrementBool
  cases rm <;> simp [hlt, hle, hne]

end Fpu

namespace Fpu

/-- The aligned significand sum always lies below twice the normal maximum
significand. -/
theorem FAddV2.alignS_le (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) :
    (FAddV1.align f ex ey mx my).toNat ≤ 2 ^ (f.mBits + 2) - 2 := by
  let s := FAddV1.align f ex ey mx my
  let X := 2 ^ f.mBits + mx.toNat
  let Y := 2 ^ f.mBits + my.toNat
  let d := ex.toNat - ey.toNat
  let S := s.toNat
  have hS : S = X + Y / 2 ^ d :=
    FAddV1.align_toNat f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hXhi : X < 2 ^ (f.mBits + 1) := by
    dsimp [X]
    have h := mx.isLt
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hYhi : Y < 2 ^ (f.mBits + 1) := by
    dsimp [Y]
    have h := my.isLt
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hXle : X ≤ 2 ^ (f.mBits + 1) - 1 := by omega
  have hYle : Y ≤ 2 ^ (f.mBits + 1) - 1 := by omega
  have hdiv : Y / 2 ^ d ≤ Y := Nat.div_le_self _ _
  have hp2 : 2 ^ (f.mBits + 2) = 2 * 2 ^ (f.mBits + 1) := by
    have h1 : 2 ^ ((f.mBits + 1) + 1) = 2 ^ (f.mBits + 2) := by
      rw [show (f.mBits + 1) + 1 = f.mBits + 2 by omega]
    rw [← h1, Nat.pow_succ, Nat.mul_comm]
  change S ≤ 2 ^ (f.mBits + 2) - 2
  rw [hS]
  omega

/-- When the exponent difference is positive, the aligned sum is even smaller. -/
theorem FAddV2.alignS_le_d_pos (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) (hd : 1 ≤ ex.toNat - ey.toNat) :
    (FAddV1.align f ex ey mx my).toNat ≤ 3 * 2 ^ f.mBits - 2 := by
  let s := FAddV1.align f ex ey mx my
  let X := 2 ^ f.mBits + mx.toNat
  let Y := 2 ^ f.mBits + my.toNat
  let d := ex.toNat - ey.toNat
  let S := s.toNat
  have hS : S = X + Y / 2 ^ d :=
    FAddV1.align_toNat f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hXhi : X < 2 ^ (f.mBits + 1) := by
    dsimp [X]
    have h := mx.isLt
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hYhi : Y < 2 ^ (f.mBits + 1) := by
    dsimp [Y]
    have h := my.isLt
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hXle : X ≤ 2 ^ (f.mBits + 1) - 1 := by omega
  have hYdiv : Y / 2 ^ d < 2 ^ f.mBits := by
    have hpowd : 0 < 2 ^ d := Nat.two_pow_pos _
    rw [Nat.div_lt_iff_lt_mul hpowd]
    have hpow : 2 ^ f.mBits * 2 ^ d = 2 ^ (f.mBits + d) := (Nat.pow_add 2 f.mBits d).symm
    have hle : 2 ^ (f.mBits + 1) ≤ 2 ^ (f.mBits + d) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [hpow]
    omega
  change S ≤ 3 * 2 ^ f.mBits - 2
  rw [hS]
  omega

end Fpu

namespace Fpu

/-- Moving one normalization bit across the scaling factor. -/
theorem two_mul_shift (Q ex : Nat) (hex : 1 ≤ ex) :
    (2 * Q) * 2 ^ (ex - 1) = Q * 2 ^ ex := by
  have hpow : 2 ^ (ex - 1) * 2 = 2 ^ ex := by
    have h1 : 2 ^ ((ex - 1) + 1) = 2 ^ ex := by
      rw [show (ex - 1) + 1 = ex by omega]
    rw [← h1, Nat.pow_succ, Nat.mul_comm]
  calc
    (2 * Q) * 2 ^ (ex - 1) = 2 * (Q * 2 ^ (ex - 1)) := by rw [Nat.mul_assoc]
    _ = (Q * 2 ^ (ex - 1)) * 2 := by rw [Nat.mul_comm]
    _ = Q * (2 ^ (ex - 1) * 2) := by rw [Nat.mul_assoc]
    _ = Q * 2 ^ ex := by rw [hpow]

/-- If the aligned sum carried, then rounding cannot carry the significand
again.  This is exactly the fact that `carry || carryAfterPlus` may be treated
as a single normalization step. -/
theorem FAddV2.carry_imp_q_lt (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) (rm : RoundingMode) :
    (FAddV1.align f ex ey mx my).getLsbD (f.mBits + 1) = true →
      let u := FAddV2.specUXY f ex ey mx my
      let Q := FAddV2.specQXY f ex ey mx my
      let R := FAddV2.specRXY f ex ey mx my
      Q + FAddV2.roundIncrement rm Q R u < 2 ^ (f.mBits + 1) := by
  intro hc
  let s := FAddV1.align f ex ey mx my
  let V := FAddV1.exactSumXY f ex ey mx my
  let u := Nat.log2 V - f.mBits
  let Q := V / 2 ^ u
  let R := V % 2 ^ u
  let d := ex.toNat - ey.toNat
  let S := s.toNat
  change Q + FAddV2.roundIncrement rm Q R u < 2 ^ (f.mBits + 1)
  have hQeq : Q = S / 2 := by
    have h := FAddV2.specQ_eq f hf ex ey mx my hx1 hx2 hy1 hy2 hge
    rw [hc] at h
    have hQspec : Q = FAddV2.specQXY f ex ey mx my := rfl
    rw [hQspec]
    simpa [S, s] using h
  have hinc_le : FAddV2.roundIncrement rm Q R u ≤ 1 := by
    unfold FAddV2.roundIncrement
    by_cases h : FAddV2.roundIncrementBool rm Q R u
    · simp [h]
    · simp [h]
  have hSle : S ≤ 2 ^ (f.mBits + 2) - 2 :=
    FAddV2.alignS_le f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hSdecomp : S = 2 * Q + S % 2 := by
    rw [hQeq]
    exact (Nat.div_add_mod S 2).symm
  have hp2 : 2 * 2 ^ (f.mBits + 1) = 2 ^ (f.mBits + 2) := by
    have h1 : 2 ^ (f.mBits + 2) = 2 ^ (f.mBits + 1) * 2 := by
      rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
    rw [h1]
    exact Nat.mul_comm _ _
  by_cases hqge : 2 ^ (f.mBits + 1) ≤ Q + FAddV2.roundIncrement rm Q R u
  · have hQge : 2 ^ (f.mBits + 1) - 1 ≤ Q := by omega
    have hSge : 2 ^ (f.mBits + 2) - 2 ≤ S := by
      rw [hSdecomp]
      omega
    by_cases hd0 : d = 0
    · have hdpos : ¬ 1 ≤ d := by omega
      have hSle' : S ≤ 2 ^ (f.mBits + 2) - 2 := hSle
      have hSval : S = 2 ^ (f.mBits + 2) - 2 := by omega
      have hQmax : Q = 2 ^ (f.mBits + 1) - 1 := by
        rw [hQeq, hSval]
        have hnum : 2 ^ (f.mBits + 2) - 2 = 2 * (2 ^ (f.mBits + 1) - 1) := by
          rw [← hp2]
          omega
        rw [hnum, Nat.mul_div_right _ (by omega : 0 < 2)]
      have hS2Q : S = 2 * Q := by
        rw [hSval, hQmax]
        rw [← hp2]
        have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
        omega
      have hd0' : ex.toNat - ey.toNat = 0 := by simpa [d] using hd0
      have hVeq : V = S * 2 ^ (ex.toNat - 1) := by
        have h := FAddV1.exactSumXY_decomp f hf ex ey mx my hx1 hx2 hy1 hy2 hge
        rw [hd0'] at h
        simpa [V, S, s, Nat.mod_one] using h
      have hu_eq := FAddV2.u_eq f hf ex ey mx my hx1 hx2 hy1 hy2 hge
      have hu' : u = ex.toNat := by
        dsimp [u]
        rw [hu_eq]
        have hif : (if (FAddV1.align f ex ey mx my).getLsbD (f.mBits + 1)
            then 1 else 0) = 1 := by
          rw [hc]
          simp
        rw [hif]
        omega
      have hV2 : V = Q * 2 ^ u := by
        rw [hVeq, hS2Q, hu']
        exact two_mul_shift Q ex.toNat hx1
      have hR0 : R = 0 := by
        dsimp [R]
        rw [hV2, Nat.mul_comm Q (2 ^ u), Nat.mul_mod_right]
      have hinc0 : FAddV2.roundIncrement rm Q R u = 0 := by
        rw [hR0]
        exact FAddV2.roundIncrement_zero rm Q u
      rw [hinc0] at hqge
      omega
    · have hd1 : 1 ≤ d := by omega
      have hd1' : 1 ≤ ex.toNat - ey.toNat := by simpa [d] using hd1
      have hSle1 : S ≤ 3 * 2 ^ f.mBits - 2 :=
        FAddV2.alignS_le_d_pos f hf ex ey mx my hx1 hx2 hy1 hy2 hge hd1'
      have hp4 : 2 ^ (f.mBits + 2) = 4 * 2 ^ f.mBits := by
        rw [Nat.pow_add, Nat.mul_comm]
      have hlt : 3 * 2 ^ f.mBits - 2 < 2 ^ (f.mBits + 2) - 2 := by
        rw [hp4]
        have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
        omega
      omega
  · omega

end Fpu

namespace Fpu

/-- The LSB of `ofNat (Q - 2^mBits)` is the parity of `Q`. -/
theorem FAddV2.ofNat_sub_getLsb_zero (f : Format) (hf : f.Valid) (q : Nat)
    (hlo : 2 ^ f.mBits ≤ q) (hhi : q < 2 ^ (f.mBits + 1)) :
    (BitVec.ofNat f.mBits (q - 2 ^ f.mBits)).getLsbD 0 =
      decide (q % 2 = 1) := by
  have hpow : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
  have hdiff_lt : q - 2 ^ f.mBits < 2 ^ f.mBits := by omega
  rw [getLsbD_zero_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt]
  have hmpos : 1 ≤ f.mBits := hf.2
  have hpow_even : 2 ^ f.mBits % 2 = 0 := by
    have h : 2 ^ f.mBits = 2 * 2 ^ (f.mBits - 1) := by
      have h1 : 2 ^ ((f.mBits - 1) + 1) = 2 ^ f.mBits := by
        rw [show (f.mBits - 1) + 1 = f.mBits by omega]
      rw [← h1, Nat.pow_succ, Nat.mul_comm]
    rw [h, Nat.mul_mod_right]
  have hqeq : q = (q - 2 ^ f.mBits) + 2 ^ f.mBits := by omega
  have hmod : (q - 2 ^ f.mBits) % 2 = q % 2 := by
    rw [hqeq, Nat.add_mod, hpow_even]
    simp
  rw [hmod]

end Fpu

/-!
# Correctness of FAddV2

The theorem below is the contract for the FAddV2 proof.  It states that the
bit-accurate model agrees with the mathematical exact-sum rounding
specification for all positive normal inputs, all formats, all five rounding
modes, and all non-overflowing rounded results.
-/

namespace Fpu

/-- Core correctness of the post-alignment part of FAddV2. -/
theorem FAddV2.finish_correct (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) (rm : RoundingMode)
    (hno : FAddV2.specExpXY f ex ey mx my rm ≤ 2 ^ f.eBits - 2) :
    FAddV2.finish f false ex ey mx my rm = FAddV2.specXY f ex ey mx my rm := by
  let s := FAddV1.align f ex ey mx my
  let V := FAddV1.exactSumXY f ex ey mx my
  let K := Nat.log2 V
  let u := K - f.mBits
  let Q := V / 2 ^ u
  let R := V % 2 ^ u
  let rd := f.expActual ex - f.expActual ey
  let rightShift := f.expActual ex - f.expActual ey
  let sum := FAddV1.align f ex ey mx my
  let carry := sum.getLsbD (f.mBits + 1)
  let resMan := FAddV1.resManOf f sum
  let alignRound := FAddV2.roundBitOf f my rightShift
  let alignSticky := FAddV2.stickyBitOf f my rightShift
  let roundBit := if carry then sum.getLsbD 0 else alignRound
  let stickyBit :=
    if carry then (alignSticky || alignRound) else alignSticky
  let increment := FAddV2.roundingLogic rm false
    roundBit stickyBit (resMan.getLsbD 0)
  let incNat := if increment then 1 else 0
  let resManAfterPlus :=
    BitVec.zeroExtend (f.mBits + 1) resMan
      + BitVec.ofNat (f.mBits + 1) incNat
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  let expAdj :=
    if carry || carryAfterPlus then
      f.expActual ex + BitVec.ofNat f.eBits 1
    else f.expActual ex
  let resExp := expAdj + BitVec.ofNat f.eBits f.bias
  have hfinish : FAddV2.finish f false ex ey mx my rm =
      f.pack (BitVec.ofNat 1 0) resExp resManFinal := rfl
  have hm1 : 1 ≤ f.mBits := hf.2
  have hQb := FAddV2.specQ_bounds f ex ey mx my hx1 hy1
  have hQlo : 2 ^ f.mBits ≤ Q := hQb.1
  have hQhi : Q < 2 ^ (f.mBits + 1) := hQb.2
  have hle : u + 1 ≤ FAddV2.specExpXY f ex ey mx my rm := by
    dsimp [FAddV2.specExpXY]
    exact Nat.le_add_right _ _
  have hnoV1 : Nat.log2 V - f.mBits + 1 ≤ 2 ^ f.eBits - 2 := by omega
  have hV1 := FAddV1_core f hf ex ey mx my hx1 hx2 hy1 hy2 hge hnoV1
  have hresManEq : resMan =
      BitVec.ofNat f.mBits (Q - 2 ^ f.mBits) := by
    have h := hV1.2
    simpa [resMan, sum, s, Q, u, K, V] using h
  have hpow2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
  have hQdiff_lt : Q - 2 ^ f.mBits < 2 ^ f.mBits := by omega
  have hresManToNat : resMan.toNat = Q - 2 ^ f.mBits := by
    rw [hresManEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hQdiff_lt]
  have hlsb : resMan.getLsbD 0 = decide (Q % 2 = 1) := by
    rw [hresManEq]
    exact FAddV2.ofNat_sub_getLsb_zero f hf Q hQlo hQhi
  have hQspec : Q = FAddV2.specQXY f ex ey mx my := rfl
  have hRspec : R = FAddV2.specRXY f ex ey mx my := rfl
  have huspec : u = FAddV2.specUXY f ex ey mx my := rfl
  have hgr := FAddV2.grs_eq f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hroundBit : roundBit = decide (2 ^ (u - 1) ≤ R) := by
    simpa [roundBit, carry, alignRound, sum, s, rightShift, rd, u, R, V, K]
      using hgr.1
  have hstickyBit : stickyBit = decide (R % 2 ^ (u - 1) ≠ 0) := by
    simpa [stickyBit, carry, alignRound, alignSticky, sum, s, rightShift, rd,
      u, R, V, K] using hgr.2
  have hu_pos : 1 ≤ u := FAddV2.specU_pos f ex ey mx my
  have hRlt : R < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hincB : increment = FAddV2.roundIncrementBool rm Q R u := by
    dsimp [increment]
    rw [hroundBit, hstickyBit, hlsb]
    exact FAddV2.roundingLogic_grs rm Q R u hu_pos hRlt
  have hincNat : incNat = FAddV2.roundIncrement rm Q R u := by
    dsimp [incNat]
    rw [hincB]
    rfl
  let q' := Q + FAddV2.roundIncrement rm Q R u
  let carryAfterNat := if q' = 2 ^ (f.mBits + 1) then 1 else 0
  let specMant := if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits
  let specExp := u + 1 + carryAfterNat
  have hq' : q' = Q + incNat := by
    dsimp [q']
    rw [hincNat]
  have hincNat_le : incNat ≤ 1 := by
    dsimp [incNat]
    by_cases h : increment
    · simp [h]
    · simp [h]
  have hzeroExt : (BitVec.zeroExtend (f.mBits + 1) resMan).toNat =
      resMan.toNat := by
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hreslt : resMan.toNat < 2 ^ f.mBits := by
      rw [hresManToNat]
      exact hQdiff_lt
    have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
    rw [hpow2]
    omega
  have hofNat : (BitVec.ofNat (f.mBits + 1) incNat).toNat = incNat := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have hpowbig : 2 ≤ 2 ^ (f.mBits + 1) :=
      pow_two_ge_two (f.mBits + 1) (by omega)
    omega
  have hsumAfterLt : (BitVec.zeroExtend (f.mBits + 1) resMan).toNat +
      (BitVec.ofNat (f.mBits + 1) incNat).toNat < 2 ^ (f.mBits + 1) := by
    rw [hzeroExt, hofNat, hresManToNat]
    have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
    rw [hpow2]
    omega
  have hresManAfterToNat : resManAfterPlus.toNat =
      (Q - 2 ^ f.mBits) + incNat := by
    have hdef : resManAfterPlus =
        BitVec.zeroExtend (f.mBits + 1) resMan
          + BitVec.ofNat (f.mBits + 1) incNat := rfl
    rw [hdef, BitVec.toNat_add_of_lt hsumAfterLt, hzeroExt, hofNat, hresManToNat]
  have hcarryBit : carryAfterPlus = true ↔
      2 ^ f.mBits ≤ resManAfterPlus.toNat := by
    exact getLsbD_eq_true_iff_two_pow_le resManAfterPlus f.mBits
      resManAfterPlus.isLt
  have hq'le : q' ≤ 2 ^ (f.mBits + 1) := by
    rw [hq']
    have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
    omega
  have hcarryAfterIff : carryAfterPlus = true ↔
      q' = 2 ^ (f.mBits + 1) := by
    rw [hcarryBit, hresManAfterToNat]
    constructor
    · intro hle
      omega
    · intro heq
      omega
  have hcarryAfterDecide : carryAfterPlus =
      decide (q' = 2 ^ (f.mBits + 1)) := by
    apply Bool.eq_iff_iff.mpr
    simpa [decide_eq_true_eq] using hcarryAfterIff
  have hnotBoth : ¬ (carry = true ∧ carryAfterPlus = true) := by
    intro hboth
    have hci := FAddV2.carry_imp_q_lt f hf ex ey mx my hx1 hx2 hy1 hy2 hge rm
      (by simpa [carry, sum, s] using hboth.1)
    have hci' : Q + FAddV2.roundIncrement rm Q R u < 2 ^ (f.mBits + 1) := by
      rw [hQspec, hRspec, huspec]
      exact hci
    have hq'lt : q' < 2 ^ (f.mBits + 1) := by
      simpa [q'] using hci'
    have hqeq := hcarryAfterIff.mp hboth.2
    omega
  have hspecMant_XY : FAddV2.specMantXY f ex ey mx my rm = specMant := by
    rfl
  have hspecExp_XY : FAddV2.specExpXY f ex ey mx my rm = specExp := by
    rfl
  have hq'ge : 2 ^ f.mBits ≤ q' := by
    rw [hq']
    omega
  have hspecMant_lt : specMant < 2 ^ f.mBits := by
    dsimp [specMant]
    by_cases hq : q' = 2 ^ (f.mBits + 1)
    · rw [ite_eq_left hq]
      exact Nat.two_pow_pos _
    · rw [ite_eq_right hq]
      have hqlt : q' < 2 ^ (f.mBits + 1) := by omega
      omega
  have hresManFinalToNat : resManFinal.toNat = specMant := by
    by_cases hq : q' = 2 ^ (f.mBits + 1)
    · have hca : carryAfterPlus = true := hcarryAfterIff.mpr hq
      have hspec : specMant = 0 := by
        dsimp [specMant]
        simp [hq]
      rw [hspec]
      simp [resManFinal, hca]
    · have hca : carryAfterPlus = false := by
        rw [hcarryAfterDecide]
        simp [hq]
      have hspec : specMant = q' - 2 ^ f.mBits := by
        dsimp [specMant]
        simp [hq]
      rw [hspec]
      dsimp [resManFinal]
      simp only [hca, Bool.false_eq_true, ite_false]
      rw [BitVec.extractLsb'_toNat]
      simp only [Nat.shiftRight_zero]
      rw [hresManAfterToNat]
      have hval : (Q - 2 ^ f.mBits) + incNat = q' - 2 ^ f.mBits := by omega
      rw [hval]
      apply Nat.mod_eq_of_lt
      have hqlt : q' < 2 ^ (f.mBits + 1) := by omega
      omega
  have hManEq : resManFinal =
      BitVec.ofNat f.mBits (FAddV2.specMantXY f ex ey mx my rm) := by
    rw [hspecMant_XY]
    apply BitVec.toNat_inj.mp
    rw [hresManFinalToNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hspecMant_lt]

  have hifAfter : (if carryAfterPlus then (1 : Nat) else 0) =
      (if q' = 2 ^ (f.mBits + 1) then 1 else 0) := by
    rw [hcarryAfterDecide]
    by_cases hq : q' = 2 ^ (f.mBits + 1) <;> simp [hq]
  have hu1 : u + 1 = ex.toNat + (if carry then 1 else 0) := by
    have h := FAddV2.u_eq f hf ex ey mx my hx1 hx2 hy1 hy2 hge
    have h' : u = ex.toNat - 1 + (if carry then 1 else 0) := by
      simpa [u, K, V, carry, sum, s] using h
    rw [h']
    by_cases hc : carry = true
    · simp [hc]
      omega
    · have hcf : carry = false := by
        cases h : carry with
        | false => rfl
        | true => exact absurd h hc
      simp [hcf]
      omega
  have hcOR : (if (carry || carryAfterPlus) then (1 : Nat) else 0) =
      (if carry then 1 else 0) + (if carryAfterPlus then 1 else 0) := by
    by_cases hc : carry = true <;> by_cases hca : carryAfterPlus = true
    · exact absurd ⟨hc, hca⟩ hnotBoth
    · simp [hc, hca]
    · simp [hc, hca]
    · simp [hc, hca]
  have hEqExp : ex.toNat + (if (carry || carryAfterPlus) then 1 else 0) =
      specExp := by
    calc
      ex.toNat + (if (carry || carryAfterPlus) then 1 else 0)
          = ex.toNat + ((if carry then 1 else 0) +
              (if carryAfterPlus then 1 else 0)) := by rw [hcOR]
      _ = ex.toNat + ((if carry then 1 else 0) +
              (if q' = 2 ^ (f.mBits + 1) then 1 else 0)) := by rw [hifAfter]
      _ = (ex.toNat + (if carry then 1 else 0)) +
            (if q' = 2 ^ (f.mBits + 1) then 1 else 0) := (Nat.add_assoc _ _ _).symm
      _ = (u + 1) + (if q' = 2 ^ (f.mBits + 1) then 1 else 0) := by rw [← hu1]
      _ = specExp := by
        dsimp [specExp, carryAfterNat, q']
  have hspecExp_le : specExp ≤ 2 ^ f.eBits - 2 := by
    rw [← hspecExp_XY]
    exact hno
  have hnoC : ex.toNat + (if (carry || carryAfterPlus) then 1 else 0)
      ≤ 2 ^ f.eBits - 2 := by
    rw [hEqExp]
    exact hspecExp_le
  have hExpToNat : resExp.toNat =
      ex.toNat + (if (carry || carryAfterPlus) then 1 else 0) := by
    have h := resExp_toNat f hf ex (carry || carryAfterPlus)
      hx1 hx2 hnoC
    simpa [resExp, expAdj] using h
  have hspecExp_lt : specExp < 2 ^ f.eBits := by
    have hpowbig : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hf.1
    omega
  have hExpEq : resExp = BitVec.ofNat f.eBits specExp := by
    apply BitVec.toNat_inj.mp
    rw [hExpToNat, hEqExp, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hspecExp_lt]
  rw [hfinish, hExpEq, hManEq]
  unfold FAddV2.specXY
  rw [hspecExp_XY, hspecMant_XY]

/-- FAddV2 computes the exact sum rounded to the format in the selected
rounding mode, for positive normal inputs and non-overflowing results. -/
theorem FAddV2_correct (f : Format) (hf : f.Valid) :
    ∀ (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
      f.isPosNormal a →
      f.isPosNormal b →
      FAddV2.specExp f a b rm ≤ 2 ^ f.eBits - 2 →
      FAddV2 f a b rm tm = (FAddV2.spec f a b rm, Flags.zero) := by
  intro a b rm tm ha hb hno
  let expA := f.expField a
  let expB := f.expField b
  let manA := f.manField a
  let manB := f.manField b
  have hA1 : 1 ≤ expA.toNat := ha.2.1
  have hA2 : expA.toNat ≤ 2 ^ f.eBits - 2 := ha.2.2
  have hB1 : 1 ≤ expB.toNat := hb.2.1
  have hB2 : expB.toNat ≤ 2 ^ f.eBits - 2 := hb.2.2
  have hsign : (f.signField a).getLsbD 0 = false := by
    rw [ha.1]
    rfl
  by_cases hlt : expA < expB
  · have hge : expA.toNat ≤ expB.toNat := Nat.le_of_lt (BitVec.lt_def.mp hlt)
    have hltRaw : f.expField a < f.expField b := hlt
    have hnoSwap : FAddV2.specExpXY f expB expA manB manA rm ≤ 2 ^ f.eBits - 2 := by
      have h0 : FAddV2.specExpXY f expA expB manA manB rm ≤ 2 ^ f.eBits - 2 := by
        simpa [FAddV2.specExp, expA, expB, manA, manB] using hno
      simpa [FAddV2.specExpXY_swap f expA expB manA manB rm] using h0
    have hfin := FAddV2.finish_correct f hf expB expA manB manA
      hB1 hB2 hA1 hA2 hge rm hnoSwap
    have hmodel : FAddV2 f a b rm tm =
        (FAddV2.finish f false expB expA manB manA rm, Flags.zero) := by
      simp only [FAddV2, expA, expB, manA, manB]
      rw [hsign]
      simp [hltRaw]
    rw [hmodel, hfin]
    have hspec_eq : FAddV2.specXY f expB expA manB manA rm = FAddV2.spec f a b rm := by
      rw [FAddV2.specXY_swap f expB expA manB manA rm]
      rfl
    rw [hspec_eq]
  · have hnot : ¬ expA.toNat < expB.toNat := by
      intro h
      exact hlt (BitVec.lt_def.mpr h)
    have hge : expB.toNat ≤ expA.toNat := by omega
    have hnotRaw : ¬ (f.expField a < f.expField b) := hlt
    have hnoSame : FAddV2.specExpXY f expA expB manA manB rm ≤ 2 ^ f.eBits - 2 := by
      simpa [FAddV2.specExp, expA, expB, manA, manB] using hno
    have hfin := FAddV2.finish_correct f hf expA expB manA manB
      hA1 hA2 hB1 hB2 hge rm hnoSame
    have hmodel : FAddV2 f a b rm tm =
        (FAddV2.finish f false expA expB manA manB rm, Flags.zero) := by
      simp only [FAddV2, expA, expB, manA, manB]
      rw [hsign]
      simp [hnotRaw]
    rw [hmodel, hfin]
    rfl

end Fpu
