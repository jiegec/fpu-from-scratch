import Fpu.FAddV2
import Fpu.FAddV1Correct
import Lean.Elab.Tactic.Omega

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
