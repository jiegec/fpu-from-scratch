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

/-- Right shift by a bit-vector amount is division by the corresponding power
of two. -/
theorem toNat_shiftRight_bv {w v : Nat} (x : BitVec w) (s : BitVec v) :
    (x >>> s).toNat = x.toNat / 2 ^ s.toNat := by
  rw [show x >>> s = x >>> s.toNat from rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

/-- The actual-exponent difference of two normal exponent fields is computed
correctly by the bit-level subtract/sign-extend sequence. -/
theorem expActual_sub_toNat (f : Format) (hf : f.Valid) (ex ey : BitVec f.eBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) :
    (f.expActual ex - f.expActual ey).toNat = ex.toNat - ey.toNat := by
  apply toNat_eq_of_toInt_bmod (x := f.expActual ex - f.expActual ey)
    (d := ex.toNat - ey.toNat)
  · omega
  · have hx := expActual_toInt f hf ex hx1 hx2
    have hy := expActual_toInt f hf ey hy1 hy2
    have hcast : ((ex.toNat - ey.toNat : Nat) : Int) =
        (ex.toNat : Int) - (ey.toNat : Int) := Int.ofNat_sub hge
    rw [BitVec.toInt_sub, hx, hy, hcast]
    have hsub : ((ex.toNat : Int) - (f.bias : Int)) -
        ((ey.toNat : Int) - (f.bias : Int)) =
        (ex.toNat : Int) - (ey.toNat : Int) := by omega
    rw [hsub]

/-- Right-shifting the restored Y significand by `s` is floor division by
`2^(s.toNat)`. -/
theorem manWithOne_shift_toNat (f : Format) (hf : f.Valid) (m : BitVec f.mBits)
    (s : BitVec f.eBits) :
    ((f.manWithOne m) >>> s).toNat =
      (2 ^ f.mBits + m.toNat) / 2 ^ s.toNat := by
  rw [toNat_shiftRight_bv, manWithOne_toNat f hf]

/-- The bit-width-`mBits+2` sum of the two aligned significands has the
expected natural-number value. -/
theorem sum_toNat (f : Format) (hf : f.Valid) (mx my : BitVec f.mBits)
    (s : BitVec f.eBits) :
    (BitVec.zeroExtend (f.mBits + 2) (f.manWithOne mx)
      + BitVec.zeroExtend (f.mBits + 2) ((f.manWithOne my) >>> s)).toNat
      = (2 ^ f.mBits + mx.toNat)
        + (2 ^ f.mBits + my.toNat) / 2 ^ s.toNat := by
  have hm : 1 ≤ f.mBits := hf.2
  have hxlt : (f.manWithOne mx).toNat < 2 ^ (f.mBits + 1) := by
    rw [manWithOne_toNat f hf]
    have := mx.isLt
    have hpow : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hylt : (f.manWithOne my).toNat < 2 ^ (f.mBits + 1) := by
    rw [manWithOne_toNat f hf]
    have := my.isLt
    have hpow : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hshiftlt : ((f.manWithOne my) >>> s).toNat < 2 ^ (f.mBits + 1) := by
    rw [manWithOne_shift_toNat f hf]
    have hdiv : (2 ^ f.mBits + my.toNat) / 2 ^ s.toNat ≤
        2 ^ f.mBits + my.toNat := Nat.div_le_self _ _
    omega
  have hxext : (BitVec.zeroExtend (f.mBits + 2) (f.manWithOne mx)).toNat =
      (f.manWithOne mx).toNat := by
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hle : 2 ^ (f.mBits + 1) ≤ 2 ^ (f.mBits + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hyext : (BitVec.zeroExtend (f.mBits + 2)
      ((f.manWithOne my) >>> s)).toNat =
      ((f.manWithOne my) >>> s).toNat := by
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hle : 2 ^ (f.mBits + 1) ≤ 2 ^ (f.mBits + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsumlt :
      (BitVec.zeroExtend (f.mBits + 2) (f.manWithOne mx)).toNat +
      (BitVec.zeroExtend (f.mBits + 2) ((f.manWithOne my) >>> s)).toNat
        < 2 ^ (f.mBits + 2) := by
    rw [hxext, hyext]
    have hpow : 2 ^ (f.mBits + 2) = 2 ^ (f.mBits + 1) * 2 := by
      rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
    omega
  rw [BitVec.toNat_add_of_lt hsumlt, hxext, hyext]
  rw [manWithOne_toNat f hf, manWithOne_shift_toNat f hf]

/-- The integer cast of `2^w`, for `w ≥ 1`, as twice a smaller power of two. -/
theorem two_pow_intCast_eq_mul (w : Nat) (hw : 1 ≤ w) :
    ((2^w : Nat) : Int) = 2 * (2 : Int) ^ (w-1) := by
  rw [Int.natCast_pow]
  exact_mod_cast two_pow_eq_mul w hw

/-- The biased exponent as an integer. -/
theorem bias_intCast (f : Format) :
    (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := by
  unfold Format.bias
  rw [Int.ofNat_sub (Nat.one_le_two_pow (n := f.eBits - 1))]
  simp [Int.natCast_pow]

theorem one_le_two_pow_int (w : Nat) : (1 : Int) ≤ (2 : Int) ^ w := by
  have h := Nat.one_le_two_pow (n := w)
  have : (1 : Int) ≤ ((2^w : Nat) : Int) := by exact_mod_cast h
  simpa [Int.natCast_pow] using this

/-- A bit at position `i` is set exactly when the number is at least `2^i`. -/
theorem getLsbD_eq_true_iff_two_pow_le {w : Nat} (x : BitVec w) (i : Nat)
    (h : x.toNat < 2 ^ (i + 1)) : x.getLsbD i = true ↔ 2 ^ i ≤ x.toNat := by
  constructor
  · intro hb
    by_cases hlt : x.toNat < 2 ^ i
    · exfalso
      have ht : x.toNat.testBit i = false := Nat.testBit_lt_two_pow hlt
      change x.toNat.testBit i = true at hb
      rw [ht] at hb
      cases hb
    · omega
  · intro hle
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hle h

/-- Normalization of the midpath carry: the extracted mantissa is `S` below
the carry threshold and `S / 2` above it, with the implicit bit removed. -/
theorem resMan_extract_toNat (f : Format) (hf : f.Valid)
    (sum : BitVec (f.mBits + 2)) (S : Nat) (hS : sum.toNat = S)
    (hlo : 2 ^ f.mBits ≤ S) (hhi : S < 2 ^ (f.mBits + 2)) :
    (if sum.getLsbD (f.mBits + 1)
       then sum.extractLsb' 1 f.mBits
       else sum.extractLsb' 0 f.mBits).toNat
      = if sum.getLsbD (f.mBits + 1)
          then S / 2 - 2 ^ f.mBits
          else S - 2 ^ f.mBits := by
  have hm : 1 ≤ f.mBits := hf.2
  have hiff : sum.getLsbD (f.mBits + 1) = true ↔
      2 ^ (f.mBits + 1) ≤ S := by
    have hh : sum.toNat < 2 ^ ((f.mBits + 1) + 1) := by
      rw [hS]
      have h : (f.mBits + 1) + 1 = f.mBits + 2 := by omega
      rw [h]
      exact hhi
    simpa [hS] using getLsbD_eq_true_iff_two_pow_le sum (f.mBits + 1) hh
  have hqdiv : ∀ q : Nat, 2 ^ f.mBits ≤ q → q < 2 ^ (f.mBits + 1) →
      q % 2 ^ f.mBits = q - 2 ^ f.mBits := by
    intro q hqlo hqhi
    have hdiv : q / 2 ^ f.mBits = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using hqlo
      · have h2 : (1 + 1) * 2 ^ f.mBits = 2 ^ (f.mBits + 1) := by
          rw [show f.mBits + 1 = f.mBits + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
        omega
    rw [Nat.mod_eq_sub, hdiv]
    omega
  by_cases hc : sum.getLsbD (f.mBits + 1) = true
  · have hle : 2 ^ (f.mBits + 1) ≤ S := (hiff.mp hc)
    simp only [hc, ite_true]
    rw [BitVec.extractLsb'_toNat, hS, Nat.shiftRight_eq_div_pow]
    change (S / 2) % 2 ^ f.mBits = S / 2 - 2 ^ f.mBits
    apply hqdiv
    · omega
    · have hpow : 2 ^ (f.mBits + 2) = 2 ^ (f.mBits + 1) * 2 := by
        rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
      omega
  · have hcf : sum.getLsbD (f.mBits + 1) = false := by
      cases h : sum.getLsbD (f.mBits + 1) with
      | false => rfl
      | true => exfalso; exact hc h
    have hcf' : ¬ (sum.getLsbD (f.mBits + 1) = true) := by rw [hcf]; simp
    have hlt : S < 2 ^ (f.mBits + 1) := by
      have hnot : ¬ 2 ^ (f.mBits + 1) ≤ S := fun hle => hcf' (hiff.mpr hle)
      omega
    simp only [hcf, Bool.false_eq_true, ite_false]
    rw [BitVec.extractLsb'_toNat, hS]
    simp only [Nat.shiftRight_zero]
    apply hqdiv
    · exact hlo
    · exact hlt

/-- Converting the bias literal to `Int`.  The bias is less than `2^(w-1)`, so
it maps to the same nonnegative integer. -/
theorem ofNat_bias_toInt (f : Format) (hf : f.Valid) :
    (BitVec.ofNat f.eBits f.bias).toInt = (f.bias : Int) := by
  have hw : 2 ≤ f.eBits := hf.1
  have hw1 : 1 ≤ f.eBits := by omega
  have hbI : (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := bias_intCast f
  have hpowI : ((2^f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) :=
    two_pow_intCast_eq_mul f.eBits hw1
  have hK := one_le_two_pow_int (f.eBits - 1)
  rw [BitVec.toInt_ofNat']
  apply Int.bmod_eq_of_le_mul_two
  · rw [hbI, hpowI]; omega
  · rw [hbI, hpowI]; omega

/-- The one literal is represented correctly at any width at least two. -/
theorem ofNat_one_toInt (f : Format) (hf : f.Valid) :
    (BitVec.ofNat f.eBits 1).toInt = 1 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hw1 : 1 ≤ f.eBits := by omega
  have hpowI : ((2^f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) :=
    two_pow_intCast_eq_mul f.eBits hw1
  have hK := one_le_two_pow_int (f.eBits - 1)
  rw [BitVec.toInt_ofNat']
  apply Int.bmod_eq_of_le_mul_two
  · rw [hpowI]; omega
  · rw [hpowI]
    have hK2 : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
      have hNat : 2 ≤ 2 ^ (f.eBits - 1) := by
        have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
          (show 1 ≤ f.eBits - 1 by omega)
        simpa using h
      exact_mod_cast hNat
    have h := Int.mul_lt_mul_of_pos_left
      (show (1 : Int) < (2 : Int) ^ (f.eBits - 1) by omega) (by omega : (0 : Int) < 2)
    simpa using h

/-- Adding one to an actual exponent, under the no-overflow bound, corresponds
to adding one to its integer value. -/
theorem expActual_add_one_toInt (f : Format) (hf : f.Valid) (ex : BitVec f.eBits)
    (hx1 : 1 ≤ ex.toNat) (hno : ex.toNat + 1 ≤ 2 ^ f.eBits - 2) :
    (f.expActual ex + BitVec.ofNat f.eBits 1).toInt
      = (ex.toNat : Int) - (f.bias : Int) + 1 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hw1 : 1 ≤ f.eBits := by omega
  have hx2 : ex.toNat ≤ 2 ^ f.eBits - 2 := by omega
  have hx := expActual_toInt f hf ex hx1 hx2
  have h1 := ofNat_one_toInt f hf
  rw [BitVec.toInt_add, hx, h1]
  apply Int.bmod_eq_of_le_mul_two
  · have hbI := bias_intCast f
    have hpowI := two_pow_intCast_eq_mul f.eBits hw1
    have hK := one_le_two_pow_int (f.eBits - 1)
    have hx1I : (1 : Int) ≤ ex.toNat := by exact_mod_cast hx1
    rw [hbI, hpowI]
    omega
  · have hbI := bias_intCast f
    have hpowI := two_pow_intCast_eq_mul f.eBits hw1
    have hK := one_le_two_pow_int (f.eBits - 1)
    have hnoI : (ex.toNat : Int) + 1 ≤ 2 * (2 : Int) ^ (f.eBits - 1) - 2 := by
      have h : ((ex.toNat + 1 : Nat) : Int) ≤ ((2^f.eBits - 2 : Nat) : Int) := by
        exact_mod_cast hno
      have h2 : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hw
      rw [Int.ofNat_sub h2] at h
      have hcast : ((ex.toNat + 1 : Nat) : Int) = (ex.toNat : Int) + 1 := by simp
      rw [hcast, hpowI] at h
      exact h
    rw [hbI, hpowI]
    omega

/-- The final exponent-field adjustment: adding the bias back after one optional
normalization increment.  Under the no-overflow bound, this produces exactly
`ex.toNat + c` in the exponent field. -/
theorem resExp_toNat (f : Format) (hf : f.Valid) (ex : BitVec f.eBits) (c : Bool)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hno : ex.toNat + (if c then 1 else 0) ≤ 2 ^ f.eBits - 2) :
    ((if c then f.expActual ex + BitVec.ofNat f.eBits 1 else f.expActual ex)
        + BitVec.ofNat f.eBits f.bias).toNat
      = ex.toNat + (if c then 1 else 0) := by
  have hw : 2 ≤ f.eBits := hf.1
  have hM : ex.toNat < 2 ^ f.eBits := by omega
  have hbInt := ofNat_bias_toInt f hf
  cases c
  · -- no normalization increment
    have hno' : ex.toNat ≤ 2 ^ f.eBits - 2 := by simpa using hno
    apply toNat_eq_of_toInt_bmod (x := f.expActual ex + BitVec.ofNat f.eBits f.bias) (d := ex.toNat)
    · simpa using hM
    · rw [BitVec.toInt_add, expActual_toInt f hf ex hx1 hx2, hbInt]
      have hsum : (ex.toNat : Int) - (f.bias : Int) + (f.bias : Int) = (ex.toNat : Int) := by omega
      rw [hsum]
  · -- normalization increment
    have hno' : ex.toNat + 1 ≤ 2 ^ f.eBits - 2 := by simpa using hno
    apply toNat_eq_of_toInt_bmod
      (x := (f.expActual ex + BitVec.ofNat f.eBits 1) + BitVec.ofNat f.eBits f.bias)
      (d := ex.toNat + 1)
    · have : ex.toNat + 1 < 2 ^ f.eBits := by omega
      simpa using this
    · have hadd := expActual_add_one_toInt f hf ex hx1 hno'
      rw [BitVec.toInt_add, hadd, hbInt]
      have hsum : (ex.toNat : Int) - (f.bias : Int) + 1 + (f.bias : Int) =
          (ex.toNat : Int) + 1 := by omega
      rw [hsum]
      have hcast : ((ex.toNat + 1 : Nat) : Int) = (ex.toNat : Int) + 1 := by simp
      rw [hcast]

/-- Dividing `S*2^i + R` by `2^i` recovers `S` when `R < 2^i`. -/
theorem div_scaled (S R i : Nat) (hR : R < 2^i) :
    (S * 2^i + R) / 2^i = S := by
  apply Nat.div_eq_of_lt_le
  · omega
  · have hdist : (S + 1) * 2^i = S * 2^i + 2^i := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hdist]
    omega

/-- The leading-bit position of `S*2^i + R` when `S` has leading-bit
position `k` and `R < 2^i`. -/
theorem log2_scaled (S R i k : Nat) (hSlo : 2^k ≤ S) (hShi : S < 2^(k+1))
    (hR : R < 2^i) : Nat.log2 (S * 2^i + R) = k + i := by
  have hpow : (2 : Nat)^(k+i) = 2^k * 2^i := Nat.pow_add 2 k i
  have hpow' : 2^(k+i+1) = 2^(k+1) * 2^i := by
    rw [show k+i+1 = (k+1)+i by omega, Nat.pow_add]
  have hlower : 2^(k+i) ≤ S * 2^i + R := by
    rw [hpow]
    exact Nat.le_trans (Nat.mul_le_mul_right (2^i) hSlo) (Nat.le_add_right _ _)
  have hS1 : S + 1 ≤ 2^(k+1) := by omega
  have hupper : S * 2^i + R < 2^(k+i+1) := by
    rw [hpow']
    have hmul : (S + 1) * 2^i ≤ 2^(k+1) * 2^i := Nat.mul_le_mul_right _ hS1
    have hdist : (S + 1) * 2^i = S * 2^i + 2^i := by
      rw [Nat.add_mul, Nat.one_mul]
    have hlt : S * 2^i + R < (S + 1) * 2^i := by
      rw [hdist]; omega
    exact Nat.lt_of_lt_of_le hlt hmul
  have hne : S * 2^i + R ≠ 0 := by
    intro h
    have hpos : 0 < 2^(k+i) := Nat.two_pow_pos _
    omega
  exact (Nat.log2_eq_iff hne).2 ⟨hlower, hupper⟩

/-- The same scaling shifted one more bit: `(S*2^i+R)/2^(i+1) = S/2`. -/
theorem div_scaled_two (S R i : Nat) (hR : R < 2^i) :
    (S * 2^i + R) / 2^(i+1) = S / 2 := by
  have h := div_scaled S R i hR
  rw [show 2^(i+1) = 2^i * 2 by rw [Nat.pow_succ]]
  rw [← Nat.div_div_eq_div_mul, h]

theorem bitvec_neg_add_self {w : Nat} (x : BitVec w) : -x + x = 0#w := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_add, BitVec.toNat_neg]
  by_cases hx0 : x.toNat = 0
  · simp [hx0]
  · have hxlt := x.isLt
    have hsub : (2 ^ w - x.toNat) % 2 ^ w = 2 ^ w - x.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hsub]
    have hsum : 2 ^ w - x.toNat + x.toNat = 2 ^ w := by omega
    rw [hsum]
    exact Nat.mod_self _

/-- A bit of a bit-vector is determined by the corresponding bit of its low
`i+1` bits. -/
theorem getLsbD_eq_decide_mod {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = decide (2 ^ i ≤ x.toNat % 2 ^ (i + 1)) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
  have hdivmod : x.toNat % 2 ^ (i + 1) / 2 ^ i = x.toNat / 2 ^ i % 2 := by
    rw [hpow]
    exact Nat.mod_mul_right_div_self _ _ _
  have hlt : x.toNat % 2 ^ (i + 1) < 2 ^ (i + 1) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hcond : (x.toNat / 2 ^ i % 2 = 1) ↔
      (2 ^ i ≤ x.toNat % 2 ^ (i + 1)) := by
    rw [← hdivmod]
    constructor
    · intro h
      have hle := Nat.div_mul_le_self (x.toNat % 2 ^ (i + 1)) (2 ^ i)
      rw [h] at hle
      simpa using hle
    · intro hle
      apply Nat.div_eq_of_lt_le
      · simpa using hle
      · rw [hpow] at hlt
        omega
  exact decide_eq_decide.mpr hcond

/-- Arithmetic right shift by one is floor division by two. -/
theorem int_shiftRight_one (x : Int) : x >>> 1 = x / 2 := by
  cases x with
  | ofNat n =>
    change Int.ofNat (n >>> 1) = Int.ofNat n / 2
    rw [Nat.shiftRight_eq_div_pow]
    simp
  | negSucc n =>
    change Int.negSucc (n >>> 1) = Int.negSucc n / 2
    rw [Int.negSucc_ediv n (by omega : (0 : Int) < 2)]
    rw [Nat.shiftRight_eq_div_pow]
    simp [Int.negSucc_eq, Int.natCast_ediv n 2]
    rfl

/-- Arithmetic right shift is floor division by the corresponding power of
two. -/
theorem int_shiftRight_eq_ediv (x : Int) (d : Nat) :
    x >>> d = x / ((2 ^ d : Nat) : Int) := by
  induction d with
  | zero => simp [Int.shiftRight_zero]
  | succ d ih =>
    rw [Int.shiftRight_add x d 1, ih, int_shiftRight_one]
    rw [Int.ediv_ediv]
    have hnotneg : ¬ ((2 ^ d : Nat) : Int) < 0 := by
      have := Nat.two_pow_pos d
      have : (0 : Int) < ((2 ^ d : Nat) : Int) := by exact_mod_cast this
      omega
    simp only [hnotneg, false_and, ite_false]
    have hpow : ((2 ^ d : Nat) : Int) * 2 = ((2 ^ (d + 1) : Nat) : Int) := by
      rw [Nat.pow_succ]
      simp
    rw [hpow]
    simp

/-- Zero-extending a bit-vector by one bit does not change its signed value. -/
theorem zeroExtend_toInt {w : Nat} (x : BitVec w) :
    (BitVec.zeroExtend (w + 1) x).toInt = x.toNat := by
  have hz : (BitVec.zeroExtend (w + 1) x).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hlt := x.isLt
    have hpow : 2 ^ w < 2 ^ (w + 1) := by
      have h2 : 2 ^ (w + 1) = 2 ^ w * 2 := by rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
      omega
    omega
  have hlt2 : 2 * x.toNat < 2 ^ (w + 1) := by
    have hlt := x.isLt
    have h2 : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
    omega
  simp [BitVec.toInt, hz, hlt2]

/-- A bit-vector's unsigned value is its signed value reduced modulo `2^w`. -/
theorem bitvec_toNat_eq_mod_toInt {w : Nat} (x : BitVec w) :
    x.toNat = (x.toInt % ((2 ^ w : Nat) : Int)).toNat := by
  have h : BitVec.ofInt w x.toInt = x := BitVec.ofInt_toInt
  have h2 : (BitVec.ofInt w x.toInt).toNat = x.toNat := by rw [h]
  rw [← h2, BitVec.toNat_ofInt]


/-- `2^w = 2 * 2^(w-1)` for positive `w`. -/
theorem pow_two_eq_two_mul_pred (w : Nat) (hw : 1 ≤ w) :
    2 ^ w = 2 * 2 ^ (w - 1) := by
  calc
    2 ^ w = 2 ^ ((w - 1) + 1) := by
      rw [show (w - 1) + 1 = w by omega]
    _ = 2 ^ (w - 1) * 2 := by rw [Nat.pow_succ]
    _ = 2 * 2 ^ (w - 1) := by rw [Nat.mul_comm]

/-- Sign extension preserves the signed integer value. -/
theorem toInt_signExtend_of_le {w v : Nat} (hw : 1 ≤ w) (h : w ≤ v)
    (x : BitVec w) :
    (BitVec.signExtend v x).toInt = x.toInt := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := pow_two_eq_two_mul_pred w hw
  have hpowI : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    calc
      (2 : Int) ^ w = (2 : Int) ^ ((w - 1) + 1) :=
        congrArg (fun n : Nat => (2 : Int) ^ n) (by omega)
      _ = (2 : Int) ^ (w - 1) * 2 := by rw [Int.pow_succ]
      _ = 2 * (2 : Int) ^ (w - 1) := by rw [Int.mul_comm]
  have hcast : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := Int.natCast_pow 2 w
  rw [BitVec.toInt_signExtend, Nat.min_eq_right h]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ w)
  · rw [hcast, hpowI]
    have hle := x.le_toInt
    omega
  · rw [hcast, hpowI]
    have hlt := x.toInt_lt
    omega

/-- The top bit of a bit-vector is the sign of its signed value. -/
theorem getLsbD_last_eq_decide_toInt_neg (w : Nat) (hw : 1 ≤ w)
    (x : BitVec w) :
    x.getLsbD (w - 1) = decide (x.toInt < 0) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := pow_two_eq_two_mul_pred w hw
  rw [BitVec.getLsbD_last]
  apply decide_eq_decide.mpr
  unfold BitVec.toInt
  have hx := x.isLt
  have hxI : (x.toNat : Int) < ((2 ^ w : Nat) : Int) := by exact_mod_cast hx
  by_cases h : 2 * x.toNat < 2 ^ w
  · simp only [h, ite_true]
    have hnot : ¬ 2 ^ (w - 1) ≤ x.toNat := by omega
    constructor
    · intro hge; exact absurd hge hnot
    · intro hneg
      have hnonneg : (0 : Int) ≤ (x.toNat : Int) := Int.natCast_nonneg _
      omega
  · simp only [h, ite_false]
    have hle : 2 ^ (w - 1) ≤ x.toNat := by omega
    have hneg : (x.toNat : Int) - ((2 ^ w : Nat) : Int) < 0 := by omega
    constructor
    · intro _; exact hneg
    · intro _; exact hle


/-- Zero-extending by at least one bit preserves the unsigned value as a
nonnegative signed value. -/
theorem zeroExtend_toInt_of_lt {w v : Nat} (h : w < v) (x : BitVec w) :
    (BitVec.zeroExtend v x).toInt = x.toNat := by
  have hlt : x.toNat < 2 ^ w := x.isLt
  have hlepow : 2 ^ w ≤ 2 ^ v :=
    Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : w ≤ v)
  have hyNat : (BitVec.zeroExtend v x).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (x := BitVec.zeroExtend v x)]
  · exact_mod_cast hyNat
  · -- 2 * (zeroExtend v x).toNat < 2^v
    rw [hyNat]
    have hpow : 2 ^ v = 2 * 2 ^ (v - 1) := pow_two_eq_two_mul_pred v (by omega)
    have hlehalf : 2 ^ w ≤ 2 ^ (v - 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : w ≤ v - 1)
    omega


/-- Truncating to a narrower width preserves the signed value when that value
already lies in the narrower signed range. -/
theorem toInt_setWidth_eq {w v : Nat} (hv : 1 ≤ v) (hvw : v ≤ w)
    (x : BitVec w)
    (hlo : -((2 ^ (v - 1) : Nat) : Int) ≤ x.toInt)
    (hhi : x.toInt < ((2 ^ (v - 1) : Nat) : Int)) :
    (BitVec.setWidth v x).toInt = x.toInt := by
  rw [BitVec.toInt_setWidth]
  have hx := BitVec.toInt_eq_toNat_bmod x
  have hdvNat : 2 ^ v ∣ 2 ^ w := Nat.pow_dvd_pow 2 hvw
  have hdv : ((2 ^ v : Nat) : Int) ∣ ((2 ^ w : Nat) : Int) :=
    Int.natCast_dvd_natCast.mpr hdvNat
  have hpow : ((2 ^ v : Nat) : Int) = 2 * ((2 ^ (v - 1) : Nat) : Int) := by
    exact_mod_cast pow_two_eq_two_mul_pred v hv
  have h2w : x.toInt % ((2 ^ w : Nat) : Int) =
      ((x.toNat : Nat) : Int) % ((2 ^ w : Nat) : Int) := by
    have h := Int.bmod_emod (x := ((x.toNat : Nat) : Int)) (m := 2 ^ w)
    rw [← hx] at h
    exact h
  have hmod : ((x.toNat : Nat) : Int) % ((2 ^ v : Nat) : Int) =
      x.toInt % ((2 ^ v : Nat) : Int) := by
    have h3 : ((x.toNat : Nat) : Int) % ((2 ^ w : Nat) : Int) %
        ((2 ^ v : Nat) : Int) =
        ((x.toNat : Nat) : Int) % ((2 ^ v : Nat) : Int) :=
      Int.emod_emod_of_dvd ((x.toNat : Nat) : Int) hdv
    have h4 : x.toInt % ((2 ^ w : Nat) : Int) % ((2 ^ v : Nat) : Int) =
        x.toInt % ((2 ^ v : Nat) : Int) :=
      Int.emod_emod_of_dvd x.toInt hdv
    calc
      ((x.toNat : Nat) : Int) % ((2 ^ v : Nat) : Int)
          = ((x.toNat : Nat) : Int) % ((2 ^ w : Nat) : Int) %
              ((2 ^ v : Nat) : Int) := h3.symm
      _ = (x.toInt % ((2 ^ w : Nat) : Int)) % ((2 ^ v : Nat) : Int) := by
        rw [← h2w]
      _ = x.toInt % ((2 ^ v : Nat) : Int) := h4
  have hbmod : x.toInt.bmod (2 ^ v) = x.toInt := by
    apply Int.bmod_eq_of_le_mul_two (y := 2 ^ v)
    · rw [hpow]
      omega
    · rw [hpow]
      omega
  calc
    ((x.toNat : Nat) : Int).bmod (2 ^ v)
        = (((x.toNat : Nat) : Int) % ((2 ^ v : Nat) : Int)).bmod (2 ^ v) :=
          (Int.emod_bmod ((x.toNat : Nat) : Int) (2 ^ v)).symm
    _ = (x.toInt % ((2 ^ v : Nat) : Int)).bmod (2 ^ v) := by rw [hmod]
    _ = x.toInt.bmod (2 ^ v) := Int.emod_bmod x.toInt (2 ^ v)
    _ = x.toInt := hbmod


/-- Reducing a number that lies in one half-step of `h` subtracts `h`. -/
theorem mod_eq_sub_of_half_le (q h : Nat) (hlo : h ≤ q) (hhi : q < 2 * h) :
    q % h = q - h := by
  have hdiv : q / h = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using hlo
    · simpa [Nat.mul_comm] using hhi
  rw [Nat.mod_eq_sub, hdiv, Nat.mul_one]


theorem Format.isFiniteNonzeroB_eq_true_iff (f : Format) (x : BitVec f.width) :
    f.isFiniteNonzeroB x = true ↔ f.isFiniteNonzero x := by
  unfold isFiniteNonzeroB isFiniteNonzero isZero isInf isNaN
  by_cases he : (f.expField x).toNat = 2 ^ f.eBits - 1
  · by_cases hm : (f.manField x).toNat = 0
    · simp [he, hm]
    · simp [he, hm]
  · by_cases he0 : (f.expField x).toNat = 0
    · by_cases hm : (f.manField x).toNat = 0
      · simp [he0, hm]
      · simp [he0, hm]
    · by_cases hm : (f.manField x).toNat = 0
      · simp [he, he0, hm]
      · simp [he, he0, hm]

end Fpu
