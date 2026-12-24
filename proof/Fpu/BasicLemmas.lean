import Fpu.Format
import Lean.Elab.Tactic.Omega

/-!
# Basic arithmetic lemmas

Small bit-vector and integer lemmas used by the adder correctness proofs.
Everything here is independent of any particular operation; the lemmas are
generic over the format parameters.
-/


namespace Fpu

/-- For `w ≥ 1`, `2^w = 2 * 2^(w-1)`. -/
theorem two_pow_eq_mul (w : Nat) (hw : 1 ≤ w) : 2^w = 2 * 2^(w-1) := by
  have hw' : w = (w-1)+1 := by omega
  rw [hw']
  have hwsub : (w-1)+1-1 = w-1 := by omega
  rw [hwsub, Nat.pow_succ]
  exact Nat.mul_comm _ _

/-- For `w ≥ 2`, `2 ≤ 2^w`. -/
theorem pow_two_ge_two (w : Nat) (hw : 2 ≤ w) : 2 ≤ 2^w := by
  have h : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by omega) (by omega)
  simpa using h

theorem manField_toNat_lt (f : Format) (x : BitVec f.width) :
    (f.manField x).toNat < 2 ^ f.mBits := by
  rw [Format.manField, BitVec.extractLsb'_toNat]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem expField_toNat_lt (f : Format) (x : BitVec f.width) :
    (f.expField x).toNat < 2 ^ f.eBits := by
  rw [Format.expField, BitVec.extractLsb'_toNat]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The signed value of the exponent after subtracting the bias.

For a normal exponent field `E` (in `[1, 2^w - 2]`), subtracting the bias
`2^(w-1) - 1` gives `E - bias` in the representable signed range, even though
the bit-level subtraction is modulo `2^w`. -/
theorem expActual_toInt (f : Format) (hf : f.Valid) (e : BitVec f.eBits)
    (hx : 1 ≤ e.toNat) (hx2 : e.toNat ≤ 2 ^ f.eBits - 2) :
    (f.expActual e).toInt = (e.toNat : Int) - (f.bias : Int) := by
  let w := f.eBits
  let b := f.bias
  have hw : 2 ≤ w := hf.1
  have hw1 : 1 ≤ w := by omega
  have hpow : (2 : Int) ^ w = 2 * (2 : Int) ^ (w-1) := by
    exact_mod_cast two_pow_eq_mul w hw1
  have hpowI : ((2^w : Nat) : Int) = 2 * (2 : Int) ^ (w-1) := by
    rw [Int.natCast_pow]
    exact hpow
  have hK : (1 : Int) ≤ (2 : Int) ^ (w-1) := by
    have h := Nat.one_le_two_pow (n := w-1)
    have : (1 : Int) ≤ ((2^(w-1) : Nat) : Int) := by exact_mod_cast h
    simpa [Int.natCast_pow] using this
  have hb : b = 2 ^ (w-1) - 1 := by unfold b Format.bias; rfl
  have hbI : (b : Int) = (2 : Int) ^ (w-1) - 1 := by
    rw [hb]
    rw [Int.ofNat_sub (Nat.one_le_two_pow (n := w-1))]
    simp [Int.natCast_pow]
  have hbInt : (BitVec.ofNat w b).toInt = (b : Int) := by
    rw [BitVec.toInt_ofNat']
    apply Int.bmod_eq_of_le_mul_two
    · rw [hbI, hpowI]; omega
    · rw [hbI, hpowI]; omega
  have he : e.toInt = Int.bmod (e.toNat : Int) (2 ^ w) := by
    rw [BitVec.toInt_eq_toNat_bmod]
  have hxN : 1 ≤ e.toNat := hx
  have hx2N : e.toNat ≤ 2 ^ w - 2 := by simpa [w] using hx2
  have hxI : (1 : Int) ≤ (e.toNat : Int) := by exact_mod_cast hxN
  have hx2I : (e.toNat : Int) ≤ (2 : Int) ^ w - 2 := by
    have h : ((e.toNat : Nat) : Int) ≤ ((2^w - 2 : Nat) : Int) := by exact_mod_cast hx2N
    have h2 : 2 ≤ 2^w := pow_two_ge_two w hw
    rw [Int.ofNat_sub h2] at h
    simpa [Int.natCast_pow] using h
  have hx2I' : (e.toNat : Int) ≤ 2 * (2 : Int) ^ (w-1) - 2 := by
    simpa [hpow] using hx2I
  calc
    (e - BitVec.ofNat w b).toInt
        = (e.toInt - (BitVec.ofNat w b).toInt).bmod (2 ^ w) := by
          rw [BitVec.toInt_sub]
    _ = (e.toInt - (b : Int)).bmod (2 ^ w) := by rw [hbInt]
    _ = (Int.bmod (e.toNat : Int) (2 ^ w) - (b : Int)).bmod (2 ^ w) := by rw [he]
    _ = ((e.toNat : Int) - (b : Int)).bmod (2 ^ w) := by rw [Int.bmod_sub_bmod]
    _ = (e.toNat : Int) - (b : Int) := by
          apply Int.bmod_eq_of_le_mul_two
          · rw [hbI, hpowI]; omega
          · rw [hbI, hpowI]
            omega

/-- If a bit vector's signed value is `d` reduced into the symmetric range
modulo `2^w`, and `0 ≤ d < 2^w`, then its unsigned value is exactly `d`. -/
theorem toNat_eq_of_toInt_bmod {w : Nat} {x : BitVec w} {d : Nat}
    (hd : d < 2^w) (h : x.toInt = Int.bmod (d : Int) (2^w)) : x.toNat = d := by
  have hy : (BitVec.ofNat w d).toInt = Int.bmod (d : Int) (2^w) := BitVec.toInt_ofNat' d
  have hx : x = BitVec.ofNat w d := BitVec.eq_of_toInt_eq (by rw [h, hy])
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]

/-- The restored significand of a mantissa field is `2^mBits + mantissa`,
computed at width `mBits + 1`. -/
theorem manWithOne_toNat (f : Format) (hf : f.Valid) (m : BitVec f.mBits) :
    (f.manWithOne m).toNat = 2 ^ f.mBits + m.toNat := by
  unfold Format.manWithOne
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hman : m.toNat < 2 ^ f.mBits := m.isLt
  have hm : 1 ≤ f.mBits := hf.2
  have hpow : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
  have h1 : m.toNat % 2 ^ (f.mBits + 1) = m.toNat := by
    apply Nat.mod_eq_of_lt
    omega
  have h2 : 2 ^ f.mBits % 2 ^ (f.mBits + 1) = 2 ^ f.mBits := by
    apply Nat.mod_eq_of_lt
    omega
  rw [h1, h2, Nat.add_comm]
  apply Nat.mod_eq_of_lt
  omega

end Fpu
