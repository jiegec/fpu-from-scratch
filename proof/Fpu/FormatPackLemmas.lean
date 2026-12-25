import Fpu.BasicLemmas

/-!
# Packing field lemmas

Generic lemmas about the raw encoding `Format.pack` and its sign, exponent,
and mantissa fields.  These are independent of any particular FP operation.
-/

namespace Fpu
namespace Pack

/-- Value of a packed encoding as a natural number. -/
theorem pack_toNat (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    (f.pack s e m).toNat =
      s.toNat * 2 ^ (f.eBits + f.mBits + f.pad) +
        e.toNat * 2 ^ (f.mBits + f.pad) + m.toNat * 2 ^ f.pad := by
  let W := f.eBits + f.mBits + f.pad
  let A := 2 ^ W
  let B := 2 ^ (f.mBits + f.pad)
  let C := 2 ^ f.pad
  have hs : s.toNat < 2 := by simpa using s.isLt
  have he : e.toNat < 2 ^ f.eBits := e.isLt
  have hm : m.toNat < 2 ^ f.mBits := m.isLt
  have hA : A = 2 ^ f.eBits * B := by
    dsimp [A, B, W]
    rw [show f.eBits + f.mBits + f.pad = f.eBits + (f.mBits + f.pad) by omega,
      Nat.pow_add]
  have hB : B = 2 ^ f.mBits * C := by
    dsimp [B, C]
    rw [Nat.pow_add]
  have hterm1 : s.toNat * A ≤ A := by
    have hs1 : s.toNat ≤ 1 := by omega
    simpa using Nat.mul_le_mul_right A hs1
  have hterm2 : e.toNat * B ≤ A - B := by
    have hle : e.toNat * B ≤ (2 ^ f.eBits - 1) * B :=
      Nat.mul_le_mul_right _ (by omega)
    have heq : (2 ^ f.eBits - 1) * B = A - B := by
      rw [Nat.sub_mul, Nat.one_mul, ← hA]
    omega
  have hterm3 : m.toNat * C ≤ B - C := by
    have hle : m.toNat * C ≤ (2 ^ f.mBits - 1) * C :=
      Nat.mul_le_mul_right _ (by omega)
    have heq : (2 ^ f.mBits - 1) * C = B - C := by
      rw [Nat.sub_mul, Nat.one_mul, ← hB]
    omega
  have hCpos : 1 ≤ C := Nat.two_pow_pos f.pad
  have hbound : s.toNat * A + e.toNat * B + m.toNat * C < 2 ^ f.width := by
    have hwidth : f.width = W + 1 := by
      unfold Format.width
      dsimp [W]
      omega
    have h2A : 2 ^ (W + 1) = A + A := by
      dsimp [A]
      rw [Nat.pow_succ]
      omega
    rw [hwidth, h2A]
    have hBleA : B ≤ A := by
      rw [hA]
      exact Nat.le_mul_of_pos_left B (Nat.two_pow_pos _)
    have hrem : e.toNat * B + m.toNat * C < A := by
      have hCpos' : 1 ≤ C := Nat.two_pow_pos _
      have hBpos : 0 < B := Nat.two_pow_pos _
      have hBC : C ≤ B := by
        rw [hB]
        exact Nat.le_mul_of_pos_left C (Nat.two_pow_pos _)
      have hle : e.toNat * B + m.toNat * C ≤ (A - B) + (B - C) :=
        Nat.add_le_add hterm2 hterm3
      have hlt : (A - B) + (B - C) < A := by omega
      omega
    have hlt : s.toNat * A + e.toNat * B + m.toNat * C < A + A := by
      omega
    exact hlt
  have hbound' : s.toNat * 2 ^ (f.eBits + f.mBits + f.pad) +
      e.toNat * 2 ^ (f.mBits + f.pad) + m.toNat * 2 ^ f.pad < 2 ^ f.width := by
    simpa [A, B, C, W] using hbound
  unfold Format.pack
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound']

/-- The mantissa field is a right shift followed by truncation. -/
theorem manField_toNat_eq (f : Format) (x : BitVec f.width) :
    (f.manField x).toNat = x.toNat >>> f.pad % 2 ^ f.mBits := by
  unfold Format.manField
  rw [BitVec.extractLsb'_toNat]

/-- The exponent field is a right shift followed by truncation. -/
theorem expField_toNat_eq (f : Format) (x : BitVec f.width) :
    (f.expField x).toNat =
      x.toNat >>> (f.mBits + f.pad) % 2 ^ f.eBits := by
  unfold Format.expField
  rw [BitVec.extractLsb'_toNat]

/-- Factor the padding shift out of a packed value. -/
theorem pack_sum_factor (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    s.toNat * 2 ^ (f.eBits + f.mBits + f.pad) +
        e.toNat * 2 ^ (f.mBits + f.pad) + m.toNat * 2 ^ f.pad =
      (s.toNat * 2 ^ (f.eBits + f.mBits) +
        e.toNat * 2 ^ f.mBits + m.toNat) * 2 ^ f.pad := by
  have h1 : s.toNat * 2 ^ (f.eBits + f.mBits + f.pad) =
      (s.toNat * 2 ^ (f.eBits + f.mBits)) * 2 ^ f.pad := by
    rw [show f.eBits + f.mBits + f.pad = (f.eBits + f.mBits) + f.pad by omega,
      Nat.pow_add, Nat.mul_assoc]
  have h2 : e.toNat * 2 ^ (f.mBits + f.pad) =
      (e.toNat * 2 ^ f.mBits) * 2 ^ f.pad := by
    rw [Nat.pow_add, Nat.mul_assoc]
  rw [h1, h2]
  rw [Nat.add_mul, Nat.add_mul]

/-- Extracting the mantissa after packing recovers the input mantissa. -/
theorem manField_pack (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    (f.manField (f.pack s e m)).toNat = m.toNat := by
  rw [manField_toNat_eq, pack_toNat, pack_sum_factor]
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_left _ (Nat.two_pow_pos _)]
  have h1 : s.toNat * 2 ^ (f.eBits + f.mBits) =
      (s.toNat * 2 ^ f.eBits) * 2 ^ f.mBits := by
    rw [Nat.pow_add, Nat.mul_assoc]
  have h2 : (s.toNat * 2 ^ f.eBits) * 2 ^ f.mBits +
      e.toNat * 2 ^ f.mBits + m.toNat =
      m.toNat + (s.toNat * 2 ^ f.eBits + e.toNat) * 2 ^ f.mBits := by
    rw [Nat.add_mul]
    ac_rfl
  rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.isLt]

/-- Extracting the exponent after packing recovers the input exponent. -/
theorem expField_pack (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    (f.expField (f.pack s e m)).toNat = e.toNat := by
  rw [expField_toNat_eq, pack_toNat, Nat.shiftRight_eq_div_pow, pack_sum_factor]
  have hinner : s.toNat * 2 ^ (f.eBits + f.mBits) +
      e.toNat * 2 ^ f.mBits + m.toNat =
      (s.toNat * 2 ^ f.eBits + e.toNat) * 2 ^ f.mBits + m.toNat := by
    have h1 : s.toNat * 2 ^ (f.eBits + f.mBits) =
        (s.toNat * 2 ^ f.eBits) * 2 ^ f.mBits := by
      rw [Nat.pow_add, Nat.mul_assoc]
    rw [Nat.add_mul, h1]
  rw [hinner]
  rw [show 2 ^ (f.mBits + f.pad) = 2 ^ f.mBits * 2 ^ f.pad by rw [Nat.pow_add]]
  let X := (s.toNat * 2 ^ f.eBits + e.toNat) * 2 ^ f.mBits + m.toNat
  change X * 2 ^ f.pad / (2 ^ f.mBits * 2 ^ f.pad) % 2 ^ f.eBits = e.toNat
  rw [Nat.mul_div_mul_right X (2 ^ f.mBits) (Nat.two_pow_pos f.pad)]
  have hX : X = m.toNat + (s.toNat * 2 ^ f.eBits + e.toNat) * 2 ^ f.mBits := by
    dsimp [X]
    omega
  rw [hX, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt m.isLt]
  simp only [Nat.zero_add]
  have hY : s.toNat * 2 ^ f.eBits + e.toNat =
      e.toNat + s.toNat * 2 ^ f.eBits := by
    omega
  rw [hY, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt e.isLt]

/-- Packing then extracting the mantissa is the identity. -/
theorem manField_pack_eq (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    f.manField (f.pack s e m) = m := by
  apply BitVec.toNat_inj.mp
  rw [manField_pack]

/-- Packing then extracting the exponent is the identity. -/
theorem expField_pack_eq (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    f.expField (f.pack s e m) = e := by
  apply BitVec.toNat_inj.mp
  rw [expField_pack]

/-- Extracting the low bits is truncation to the requested width. -/
theorem extractLsb'_zero_eq_setWidth {w v : Nat} (x : BitVec w) :
    x.extractLsb' 0 v = BitVec.setWidth v x := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth]

end Pack
end Fpu
