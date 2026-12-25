import Fpu.FAddV4
import Fpu.FAddV4Spec
import Fpu.FAddV3Proof
import Fpu.BasicLemmas
import Lean.Elab.Tactic.Omega

/-!
# FAddV4 correctness

The finite-path proof is built from the V3 exact-sum and rounding lemmas.
The special-value selector is shared by the implementation and specification;
for inputs that are not both finite nonzero, its result is independent of the
finite-path fallback.
-/

namespace Fpu

/-- A non-special operand (not zero, infinity, or NaN) is finite nonzero. -/
theorem FAddV4.finiteNonzero_of_not_special (f : Format) (x : BitVec f.width)
    (hzero : f.isZero x = false) (hinf : f.isInf x = false)
    (hnan : f.isNaN x = false) : f.isFiniteNonzero x := by
  unfold Format.isFiniteNonzero
  constructor
  · intro hmaxe
    by_cases hm : (f.manField x).toNat = 0
    · have h : f.isInf x = true := by
        unfold Format.isInf
        simp [hmaxe, hm]
      rw [hinf] at h
      cases h
    · have h : f.isNaN x = true := by
        unfold Format.isNaN
        simp [hmaxe, hm]
      rw [hnan] at h
      cases h
  · by_cases he : (f.expField x).toNat = 0
    · have hm : (f.manField x).toNat ≠ 0 := by
        intro hm
        have h : f.isZero x = true := by
          unfold Format.isZero
          simp [he, hm]
        rw [hzero] at h
        cases h
      right
      exact hm
    · left
      exact he

/-- For special inputs the fallback argument of `select` is never reached. -/
theorem FAddV4.select_congr_of_not_finite (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (x y : BitVec f.width)
    (hnot : ¬ (f.isFiniteNonzero a ∧ f.isFiniteNonzero b)) :
    FAddV4.select f a b rm x = FAddV4.select f a b rm y := by
  unfold FAddV4.select
  by_cases hNaN : f.isNaN a || f.isNaN b
  · simp [hNaN]
  · have hNa : f.isNaN a = false := by
      cases ha : f.isNaN a <;> cases hb : f.isNaN b <;> simp_all
    have hNb : f.isNaN b = false := by
      cases ha : f.isNaN a <;> cases hb : f.isNaN b <;> simp_all
    by_cases hIa : f.isInf a
    · by_cases hIb : f.isInf b
      · simp [hNaN, hIa, hIb]
      · simp [hNaN, hIa, hIb]
    · by_cases hIb : f.isInf b
      · simp [hNaN, hIa, hIb]
      · by_cases hZa : f.isZero a
        · by_cases hZb : f.isZero b
          · simp [hNaN, hIa, hIb, hZa, hZb]
          · simp [hNaN, hIa, hIb, hZa, hZb]
        · by_cases hZb : f.isZero b
          · simp [hNaN, hIa, hIb, hZa, hZb]
          · have hIaf : f.isInf a = false := by
              cases h : f.isInf a <;> simp_all
            have hIbf : f.isInf b = false := by
              cases h : f.isInf b <;> simp_all
            have hZaf : f.isZero a = false := by
              cases h : f.isZero a <;> simp_all
            have hZbf : f.isZero b = false := by
              cases h : f.isZero b <;> simp_all
            simp [hNaN, hIaf, hIbf, hZaf, hZbf]
            exfalso
            apply hnot
            constructor
            · exact FAddV4.finiteNonzero_of_not_special f a hZaf hIaf hNa
            · exact FAddV4.finiteNonzero_of_not_special f b hZbf hIbf hNb

/-- The carry out of the rounded mantissa is exactly the condition that the
truncated significand rounds up to the next power of two. -/
theorem FAddV4.roundCarry_iff (f : Format) (hf : f.Valid)
    (u : FAddV3.Unrounded f) (rm : RoundingMode)
    (U R q : Nat)
    (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + u.man.toNat)
    (hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R))
    (hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0)) :
    FAddV4.roundCarry f rm u = true ↔
      q + FAddV3.roundIncrement rm u.sign q R U = 2 ^ (f.mBits + 1) := by
  let increment := FAddV4.roundIncrement f rm u
  let incNat := if increment then 1 else 0
  let resManAfterPlus :=
    BitVec.zeroExtend (f.mBits + 1) u.man
      + BitVec.ofNat (f.mBits + 1) incNat
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  change carryAfterPlus = true ↔
    q + FAddV3.roundIncrement rm u.sign q R U = 2 ^ (f.mBits + 1)
  have hm1 : 1 ≤ f.mBits := hf.2
  have hman_lt : u.man.toNat < 2 ^ f.mBits := u.man.isLt
  have hqlo : 2 ^ f.mBits ≤ q := by rw [hq]; omega
  have hqhi : q < 2 ^ (f.mBits + 1) := by
    rw [hq]
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hpowU : 1 ≤ 2 ^ U := Nat.one_le_two_pow
  let q' := q + FAddV3.roundIncrement rm u.sign q R U
  have hq' : q' = q + incNat := by
    dsimp [q']
    have hincNat : incNat = FAddV3.roundIncrement rm u.sign q R U := by
      dsimp [incNat]
      unfold FAddV3.roundIncrement
      have hincB : increment = FAddV3.roundIncrementBool rm u.sign q R U := by
        dsimp [increment]
        unfold FAddV4.roundIncrement
        by_cases hU0 : U = 0
        · have hR0 : R = 0 := by
            have hlt : R < 1 := by simpa [hU0] using hR
            omega
          have hrb0 : u.roundBit = false := by
            rw [hrb, hU0, hR0]
            simp
          have hsb0 : u.stickyBit = false := by
            rw [hsb, hU0, hR0]
            simp
          have hlogic : FAddV2.roundingLogic rm u.sign false false
              (u.man.getLsbD 0) = false := by
            rw [FAddV2.roundingLogic_eq]
            cases rm <;> simp
          have hbool : FAddV3.roundIncrementBool rm u.sign q 0 0 = false := by
            cases rm <;> simp [FAddV3.roundIncrementBool]
          rw [hR0, hU0, hrb0, hsb0, hlogic, hbool]
        · have hUpos : 1 ≤ U := by omega
          rw [hrb, hsb]
          have hlsb : u.man.getLsbD 0 = decide (q % 2 = 1) := by
            have hman : u.man = BitVec.ofNat f.mBits (q - 2 ^ f.mBits) := by
              apply BitVec.toNat_inj.mp
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [hq]
              omega
            rw [hman]
            exact FAddV2.ofNat_sub_getLsb_zero f hf q hqlo hqhi
          rw [hlsb]
          exact FAddV2.roundingLogic_grs_signed rm u.sign q R U hUpos hR
      rw [hincB]
    rw [hincNat]
  have hcarryAfterBit : carryAfterPlus = true ↔ 2 ^ f.mBits ≤ resManAfterPlus.toNat :=
    getLsbD_eq_true_iff_two_pow_le resManAfterPlus f.mBits resManAfterPlus.isLt
  have hresManAfterToNat : resManAfterPlus.toNat = u.man.toNat + incNat := by
    have hzero : (BitVec.zeroExtend (f.mBits + 1) u.man).toNat = u.man.toNat := by
      rw [BitVec.toNat_setWidth]
      apply Nat.mod_eq_of_lt
      have hp : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
        have h2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
        have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
        omega
      omega
    have hof : (BitVec.ofNat (f.mBits + 1) incNat).toNat = incNat := by
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      have h2 : 2 ≤ 2 ^ (f.mBits + 1) := pow_two_ge_two (f.mBits + 1) (by omega)
      have hinc : incNat ≤ 1 := by
        dsimp [incNat]
        by_cases h : increment <;> simp [h]
      omega
    have hsumlt : (BitVec.zeroExtend (f.mBits + 1) u.man).toNat
        + (BitVec.ofNat (f.mBits + 1) incNat).toNat < 2 ^ (f.mBits + 1) := by
      rw [hzero, hof]
      have hinc : incNat ≤ 1 := by
        dsimp [incNat]
        by_cases h : increment <;> simp [h]
      have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      omega
    have hdef : resManAfterPlus =
        BitVec.zeroExtend (f.mBits + 1) u.man
          + BitVec.ofNat (f.mBits + 1) incNat := rfl
    rw [hdef, BitVec.toNat_add_of_lt hsumlt, hzero, hof]
  have hq'eq : q' = 2 ^ f.mBits + (u.man.toNat + incNat) := by
    rw [hq']
    omega
  have hcarryAfterIff : carryAfterPlus = true ↔ q' = 2 ^ (f.mBits + 1) := by
    rw [hcarryAfterBit, hresManAfterToNat]
    constructor
    · intro hle
      have hle' : 2 ^ f.mBits ≤ u.man.toNat + incNat := hle
      have hinc : incNat ≤ 1 := by
        dsimp [incNat]
        by_cases h : increment <;> simp [h]
      have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      omega
    · intro heq
      omega
  change carryAfterPlus = true ↔ q' = 2 ^ (f.mBits + 1)
  exact hcarryAfterIff

end Fpu
