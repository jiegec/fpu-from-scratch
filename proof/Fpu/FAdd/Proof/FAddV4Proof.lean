import Fpu.FAdd.Impl.FAddV4
import Fpu.FAdd.Spec.FAddV4Spec
import Fpu.FAdd.Proof.FAddV3Proof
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


/-- Sign-extending an actual exponent to `eBits+1` preserves its integer value. -/
theorem FAddV4.wideExp_toInt (f : Format) (hf : f.Valid) (x : BitVec f.eBits) :
    (FAddV4.wideExp f x).toInt = x.toInt := by
  have hw : 2 ≤ f.eBits := hf.1
  dsimp [FAddV4.wideExp]
  exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits)
    (by omega : f.eBits ≤ f.eBits + 1) x

theorem FAddV4.ofNat_one_toInt (w : Nat) (hw : 2 ≤ w) :
    (BitVec.ofNat w 1).toInt = 1 := by
  have hnat : (BitVec.ofNat w 1).toNat = 1 := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have h := pow_two_ge_two w hw
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (x := BitVec.ofNat w 1)]
  · exact_mod_cast hnat
  · rw [hnat]
    have h4 : 4 ≤ 2 ^ w := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) hw
      simpa using h
    omega

theorem FAddV4.wideExp_add_one_toInt (f : Format) (hf : f.Valid) (x : BitVec f.eBits)
    (hlo : f.eMin ≤ x.toInt) (hhi : x.toInt ≤ f.eMax) :
    (FAddV4.wideExp f x + BitVec.ofNat (f.eBits + 1) 1).toInt = x.toInt + 1 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hse : (FAddV4.wideExp f x).toInt = x.toInt := by
    dsimp [FAddV4.wideExp]
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) (by omega : f.eBits ≤ f.eBits + 1) x
  have hof : (BitVec.ofNat (f.eBits + 1) 1).toInt = 1 :=
    FAddV4.ofNat_one_toInt (f.eBits + 1) (by omega)
  have hpow : 2 ^ (f.eBits + 1) = 2 * 2 ^ f.eBits := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpowI : ((2 ^ (f.eBits + 1) : Nat) : Int) = 2 * ((2 ^ f.eBits : Nat) : Int) := by
    exact_mod_cast hpow
  have hpowE : ((2 ^ f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) := by
    have h : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) :=
      pow_two_eq_two_mul_pred f.eBits (by omega)
    exact_mod_cast h
  have hbI := bias_intCast f
  rw [BitVec.toInt_add, hse, hof]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 1))
  · rw [hpowI, hpowE]
    have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    omega
  · rw [hpowI, hpowE]
    have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    omega

theorem FAddV4.wideExp_sub_one_toInt (f : Format) (hf : f.Valid) (x : BitVec f.eBits)
    (hlo : f.eMin + 1 ≤ x.toInt) (hhi : x.toInt ≤ f.eMax) :
    (FAddV4.wideExp f x - BitVec.ofNat (f.eBits + 1) 1).toInt = x.toInt - 1 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hse : (FAddV4.wideExp f x).toInt = x.toInt := by
    dsimp [FAddV4.wideExp]
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) (by omega : f.eBits ≤ f.eBits + 1) x
  have hof : (BitVec.ofNat (f.eBits + 1) 1).toInt = 1 :=
    FAddV4.ofNat_one_toInt (f.eBits + 1) (by omega)
  have hpow : 2 ^ (f.eBits + 1) = 2 * 2 ^ f.eBits := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpowI : ((2 ^ (f.eBits + 1) : Nat) : Int) = 2 * ((2 ^ f.eBits : Nat) : Int) := by
    exact_mod_cast hpow
  have hpowE : ((2 ^ f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) := by
    have h : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) :=
      pow_two_eq_two_mul_pred f.eBits (by omega)
    exact_mod_cast h
  have hbI := bias_intCast f
  rw [BitVec.toInt_sub, hse, hof]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 1))
  · rw [hpowI, hpowE]
    have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    omega
  · rw [hpowI, hpowE]
    have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    omega

theorem FAddV4.wideExp_add_two_toInt (f : Format) (hf : f.Valid) (x : BitVec f.eBits)
    (hlo : f.eMin ≤ x.toInt) (hhi : x.toInt ≤ f.eMax) :
    (FAddV4.wideExp f x + BitVec.ofNat (f.eBits + 1) 2).toInt = x.toInt + 2 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hse : (FAddV4.wideExp f x).toInt = x.toInt := by
    dsimp [FAddV4.wideExp]
    exact toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) (by omega : f.eBits ≤ f.eBits + 1) x
  have h2 : (BitVec.ofNat (f.eBits + 1) 2).toInt = 2 := by
    have hnat : (BitVec.ofNat (f.eBits + 1) 2).toNat = 2 := by
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      have h4 : 4 ≤ 2 ^ (f.eBits + 1) := by
        have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 2 ≤ f.eBits + 1)
        simpa using h
      omega
    rw [BitVec.toInt_eq_toNat_of_lt (x := BitVec.ofNat (f.eBits + 1) 2)]
    · exact_mod_cast hnat
    · rw [hnat]
      have h8 : 8 ≤ 2 ^ (f.eBits + 1) := by
        have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 3 ≤ f.eBits + 1)
        simpa using h
      omega
  have hpow : 2 ^ (f.eBits + 1) = 2 * 2 ^ f.eBits := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpowI : ((2 ^ (f.eBits + 1) : Nat) : Int) = 2 * ((2 ^ f.eBits : Nat) : Int) := by
    exact_mod_cast hpow
  have hpowE : ((2 ^ f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) := by
    have h : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) :=
      pow_two_eq_two_mul_pred f.eBits (by omega)
    exact_mod_cast h
  have hbI := bias_intCast f
  rw [BitVec.toInt_add, hse, h2]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 1))
  · rw [hpowI, hpowE]
    have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    omega
  · rw [hpowI, hpowE]
    have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    omega

theorem FAddV4.far_state_wide (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    let s := FAddV3.sortOperands f a b
    let u := FAddV3.far f s.signX s.subtract s.expX s.manX s.manY s.d
    let w := FAddV4.farWide f s.signX s.subtract s.expX s.manX s.manY s.d
    ∃ U R q : Nat,
      w.sign = FAddV3.resultSign f a b rm ∧
      1 ≤ U ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + u.man.toNat ∧
      w.exp.toInt = (U : Int) + f.eMin ∧
      u.roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by

  intro s u w
  have hsign : w.sign = FAddV3.resultSign f a b rm := by
    have hu_sign : u.sign = s.signX := by
      dsimp only [u]
      unfold FAddV3.far
      rfl
    have hw_sign : w.sign = u.sign := by
      dsimp only [w]
      unfold FAddV4.farWide
      rfl
    have h := FAddV3.far_resultSign_eq f hf a b ha hb hfar rm
    have h' : FAddV3.resultSign f a b rm = s.signX := by simpa [s] using h
    exact (hw_sign.trans hu_sign).trans h'.symm
  let sum := FAddV3.farSum f s.manX s.manY s.subtract s.d
  let A := sum.toNat
  let rem := FAddV3.remOf (FAddV3.manYSigned f s.manY s.subtract) s.d
  let scaleX := FAddV3.scaleActual f s.expX
  let scaleY := FAddV3.scaleActual f s.expY
  let V := A * 2 ^ scaleX + rem * 2 ^ scaleY
  have hfar' : 2 ≤ s.d := hfar
  have hm1 : 1 ≤ f.mBits := hf.2
  have hw : 2 ≤ f.eBits := hf.1
  have hXnormal : 2 ^ f.mBits ≤ s.manX.toNat := by
    have h := FAddV3.sortOperands_far_X_normal f hf a b ha hb hfar
    simpa [s] using h
  have hbounds0 := FAddV3.far_sum_bounds f hf s.manX s.manY s.subtract hfar hXnormal
  have hbounds : 2 ^ (f.mBits - 1) ≤ A ∧ A < 2 ^ (f.mBits + 2) := by
    simpa [A, sum, FAddV3.farSum, FAddV3.manYAfterShift, FAddV3.manYSigned] using hbounds0
  have hMag0 := FAddV3.far_magnitude_eq f hf a b ha hb hfar
  have hMagV : FAddV3.resultMagnitude f a b = V := by
    simpa [s, V, A, rem, scaleX, scaleY, sum, FAddV3.farSum, FAddV3.manYAfterShift,
      FAddV3.manYSigned] using hMag0
  have hSign0 := FAddV3.far_resultSign_eq f hf a b ha hb hfar rm
  have hSignV : FAddV3.resultSign f a b rm = s.signX := by
    simpa [s] using hSign0
  have hremlt : rem < 2 ^ s.d := by
    dsimp [rem]
    exact FAddV3.remOf_lt (FAddV3.manYSigned f s.manY s.subtract) s.d
  have hscale : scaleX = scaleY + s.d := by
    dsimp [scaleX, scaleY]
    exact FAddV3.sortOperands_scale_diff f hf a b ha hb
  have hRsmall : rem * 2 ^ scaleY < 2 ^ scaleX := by
    have hmul := Nat.mul_lt_mul_of_pos_right hremlt (Nat.two_pow_pos scaleY)
    have hpow : 2 ^ s.d * 2 ^ scaleY = 2 ^ scaleX := by
      rw [hscale, Nat.pow_add, Nat.mul_comm]
    simpa [hpow] using hmul
  have hscaleXge2 : 2 ≤ scaleX := by omega
  have hXge : f.eMin ≤ s.expX.toInt := by
    have h := FAddV3.sortOperands_expX_ge_eMin f hf a b ha hb
    simpa [s] using h
  have hXmax : s.expX.toInt ≤ f.eMax := by
    have h := FAddV3.sortOperands_expX_le_eMax f hf a b ha hb
    simpa [s] using h
  have hhTop : A < 2 ^ ((f.mBits + 1) + 1) := by
    simpa [show (f.mBits + 1) + 1 = f.mBits + 2 by omega] using hbounds.2
  have hbitTop : sum.getLsbD (f.mBits + 1) = true ↔ 2 ^ (f.mBits + 1) ≤ A := by
    simpa [A] using getLsbD_eq_true_iff_two_pow_le sum (f.mBits + 1) hhTop
  by_cases h1 : sum.getLsbD (f.mBits + 1) = true
  · have h1' : (FAddV3.farSum f s.manX s.manY s.subtract s.d).getLsbD
        (f.mBits + 1) = true := by
      simpa [sum] using h1
    have hAlo : 2 ^ (f.mBits + 1) ≤ A := hbitTop.mp h1
    have hAhi : A < 2 ^ (f.mBits + 2) := hbounds.2
    have hu_man : u.man = sum.extractLsb' 1 f.mBits := by
      dsimp only [u]
      unfold FAddV3.far
      simp only [h1'] <;> dsimp
    have hu_exp : u.exp = s.expX + BitVec.ofNat f.eBits 1 := by
      dsimp only [u]
      unfold FAddV3.far
      simp only [h1'] <;> dsimp
    have hu_round : u.roundBit = sum.getLsbD 0 := by
      dsimp only [u]
      unfold FAddV3.far
      simp only [h1'] <;> dsimp
    have hu_sticky : u.stickyBit =
        (FAddV3.farStickyBit f (FAddV3.manYSigned f s.manY s.subtract) s.d ||
          FAddV3.farRoundBit f (FAddV3.manYSigned f s.manY s.subtract) s.d ||
          FAddV3.farGuardBit f (FAddV3.manYSigned f s.manY s.subtract) s.d) := by
      dsimp only [u]
      unfold FAddV3.far
      simp only [h1'] <;> dsimp
    let U := scaleX + 1
    let R := (A % 2) * 2 ^ scaleX + rem * 2 ^ scaleY
    let q := A / 2
    have hU : 1 ≤ U := by dsimp [U]; omega
    have hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R := by
      rw [hMagV]
      dsimp [V, q, U, R]
      rw [FAddV3.mul_two_pow_eq_div_two A scaleX]
      ac_rfl
    have hparlt : A % 2 < 2 := Nat.mod_lt A (by omega)
    have hparle : A % 2 ≤ 1 := by omega
    have hparmul : (A % 2) * 2 ^ scaleX ≤ 2 ^ scaleX := by
      simpa using Nat.mul_le_mul_right (2 ^ scaleX) hparle
    have hRlt0 := Nat.add_lt_add_of_le_of_lt hparmul hRsmall
    have hR : R < 2 ^ U := by
      dsimp [R, U]
      simpa [Nat.pow_succ, Nat.mul_two] using hRlt0
    have hAm : 2 ^ f.mBits ≤ A := by
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < 2)
        (by omega : f.mBits ≤ f.mBits + 1)) hAlo
    have hres := resMan_extract_toNat f hf sum A rfl hAm hAhi
    simp only [h1, ite_true] at hres
    have hu_man_toNat : u.man.toNat = A / 2 - 2 ^ f.mBits := by
      rw [hu_man]
      exact hres
    have hdiv : 2 ^ f.mBits ≤ A / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
      have hp : 2 ^ f.mBits * 2 = 2 ^ (f.mBits + 1) := (Nat.pow_succ 2 f.mBits).symm
      rw [hp]
      exact hAlo
    have hq : q = 2 ^ f.mBits + u.man.toNat := by
      dsimp [q]
      rw [hu_man_toNat]
      omega
    have hXeq : s.expX.toInt = (scaleX : Int) + f.eMin := by
      have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expX hXge
      simpa [scaleX] using h
    have hXplus : s.expX.toInt + 1 = (U : Int) + f.eMin := by
      dsimp [U]
      omega
    have hw_exp : w.exp = FAddV4.wideExp f s.expX +
        BitVec.ofNat (f.eBits + 1) 1 := by
      dsimp only [w]
      unfold FAddV4.farWide
      simp only [h1'] <;> dsimp
    have hadd := FAddV4.wideExp_add_one_toInt f hf s.expX hXge hXmax
    have hexp : w.exp.toInt = (U : Int) + f.eMin := by
      rw [hw_exp, hadd]
      exact hXplus
    have hbit0 : sum.getLsbD 0 = decide (A % 2 = 1) := by
      have h := getLsbD_zero_decide sum
      simpa [A] using h
    have hdec := decide_half_le_add (A % 2) (rem * 2 ^ scaleY) (2 ^ scaleX)
      hparlt hRsmall
    have hUminus : U - 1 = scaleX := by dsimp [U]
    have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by
      rw [hu_round, hbit0]
      rw [hUminus]
      dsimp [R]
      exact hdec.symm
    have hg := FAddV3.farGuardBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
      (by omega : 1 ≤ s.d)
    have hr := FAddV3.farRoundBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
      (by omega : 2 ≤ s.d)
    have hs := FAddV3.farStickyBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
      (by omega : 2 ≤ s.d)
    have hsg := FAddV3.sticky_round_guard_eq_decide (2 ^ (s.d - 2)) rem
      (Nat.two_pow_pos _)
    have hs' : FAddV3.farStickyBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
        decide (rem % 2 ^ (s.d - 2) ≠ 0) := by
      simpa [rem] using hs
    have hr' : FAddV3.farRoundBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
        decide (2 ^ (s.d - 2) ≤ rem % 2 ^ (s.d - 1)) := by
      simpa [rem] using hr
    have hg' : FAddV3.farGuardBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
        decide (2 ^ (s.d - 1) ≤ rem) := by
      simpa [rem] using hg
    have hsticky_guard : u.stickyBit = decide (rem ≠ 0) := by
      rw [hu_sticky, hs', hr', hg']
      simpa [show 2 * 2 ^ (s.d - 2) = 2 ^ (s.d - 1) by
        rw [show s.d - 1 = (s.d - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]] using hsg
    have hmodR : R % 2 ^ scaleX = rem * 2 ^ scaleY := by
      dsimp [R]
      rw [Nat.mul_add_mod_self_right]
      exact Nat.mod_eq_of_lt hRsmall
    have hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
      rw [hsticky_guard, hUminus, hmodR]
      apply decide_eq_decide.mpr
      exact (mul_ne_zero_iff_right rem (2 ^ scaleY) (Nat.two_pow_pos scaleY)).symm
    exact ⟨U, R, q, hsign, hU, hV, hR, hq, hexp, hrb, hsb⟩
  · have h1f : sum.getLsbD (f.mBits + 1) = false := by
      cases hc : sum.getLsbD (f.mBits + 1) with
      | false => rfl
      | true => exact absurd hc h1
    have h1f' : (FAddV3.farSum f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 1) = false := by
      simpa [sum] using h1f
    have hA_lt_m1 : A < 2 ^ (f.mBits + 1) := by
      have hnot : ¬ 2 ^ (f.mBits + 1) ≤ A := fun hle => h1 (hbitTop.mpr hle)
      omega
    have hbitM : sum.getLsbD f.mBits = true ↔ 2 ^ f.mBits ≤ A := by
      simpa [A] using getLsbD_eq_true_iff_two_pow_le sum f.mBits hA_lt_m1
    by_cases h2 : sum.getLsbD f.mBits = true
    · have h2' : (FAddV3.farSum f s.manX s.manY s.subtract s.d).getLsbD f.mBits = true := by
        simpa [sum] using h2
      have hAlo : 2 ^ f.mBits ≤ A := hbitM.mp h2
      have hu_man : u.man = sum.extractLsb' 0 f.mBits := by
        dsimp only [u]
        unfold FAddV3.far
        simp only [h1f', h2'] <;> dsimp
      have hu_exp : u.exp = s.expX := by
        dsimp only [u]
        unfold FAddV3.far
        simp only [h1f', h2'] <;> dsimp
      have hu_round : u.roundBit =
          FAddV3.farGuardBit f (FAddV3.manYSigned f s.manY s.subtract) s.d := by
        dsimp only [u]
        unfold FAddV3.far
        simp only [h1f', h2'] <;> dsimp
      have hu_sticky : u.stickyBit =
          (FAddV3.farStickyBit f (FAddV3.manYSigned f s.manY s.subtract) s.d ||
            FAddV3.farRoundBit f (FAddV3.manYSigned f s.manY s.subtract) s.d) := by
        dsimp only [u]
        unfold FAddV3.far
        simp only [h1f', h2'] <;> dsimp
      let U := scaleX
      let R := rem * 2 ^ scaleY
      let q := A
      have hU : 1 ≤ U := by dsimp [U]; omega
      have hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R := by
        simpa [V, q, U, R] using hMagV
      have hR : R < 2 ^ U := by
        dsimp [R, U]
        exact hRsmall
      have hres := resMan_extract_toNat f hf sum A rfl hAlo hbounds.2
      simp only [h1f, Bool.false_eq_true, ite_false] at hres
      have hu_man_toNat : u.man.toNat = A - 2 ^ f.mBits := by
        rw [hu_man]
        exact hres
      have hq : q = 2 ^ f.mBits + u.man.toNat := by
        dsimp [q]
        rw [hu_man_toNat]
        omega
      have hw_exp : w.exp = FAddV4.wideExp f s.expX := by
        dsimp only [w]
        unfold FAddV4.farWide
        simp only [h1f', h2'] <;> dsimp
      have hexp : w.exp.toInt = (U : Int) + f.eMin := by
        rw [hw_exp, FAddV4.wideExp_toInt f hf s.expX]
        have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expX hXge
        simpa [U, scaleX] using h
      have hg := FAddV3.farGuardBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
        (by omega : 1 ≤ s.d)
      have hr := FAddV3.farRoundBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
        (by omega : 2 ≤ s.d)
      have hs := FAddV3.farStickyBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
        (by omega : 2 ≤ s.d)
      have hpowU : 2 ^ (U - 1) = 2 ^ (s.d - 1) * 2 ^ scaleY := by
        have hsub : U - 1 = (s.d - 1) + scaleY := by dsimp [U]; omega
        rw [hsub, Nat.pow_add]
      have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by
        rw [hu_round]
        have hg' : FAddV3.farGuardBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
            decide (2 ^ (s.d - 1) ≤ rem) := by
          simpa [rem] using hg
        rw [hg']
        apply decide_eq_decide.mpr
        dsimp [R]
        rw [hpowU]
        exact (mul_le_mul_iff_right (2 ^ (s.d - 1)) rem (2 ^ scaleY)
          (Nat.two_pow_pos _)).symm
      have hsround := FAddV3.sticky_round_eq_decide (2 ^ (s.d - 2)) rem
        (Nat.two_pow_pos _)
      have hsticky_eq : u.stickyBit = decide (rem % 2 ^ (s.d - 1) ≠ 0) := by
        rw [hu_sticky]
        have hs' : FAddV3.farStickyBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
            decide (rem % 2 ^ (s.d - 2) ≠ 0) := by
          simpa [rem] using hs
        have hr' : FAddV3.farRoundBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
            decide (2 ^ (s.d - 2) ≤ rem % 2 ^ (s.d - 1)) := by
          simpa [rem] using hr
        rw [hs', hr']
        simpa [show 2 * 2 ^ (s.d - 2) = 2 ^ (s.d - 1) by
          rw [show s.d - 1 = (s.d - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]] using hsround
      have hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
        rw [hsticky_eq]
        apply decide_eq_decide.mpr
        dsimp [R]
        rw [hpowU]
        exact (mul_mod_mul_ne_zero_iff rem (2 ^ (s.d - 1)) (2 ^ scaleY)
          (Nat.two_pow_pos _)).symm
      exact ⟨U, R, q, hsign, hU, hV, hR, hq, hexp, hrb, hsb⟩
    · have h2f : sum.getLsbD f.mBits = false := by
        cases hc : sum.getLsbD f.mBits with
        | false => rfl
        | true => exact absurd hc h2
      have h2f' : (FAddV3.farSum f s.manX s.manY s.subtract s.d).getLsbD f.mBits = false := by
        simpa [sum] using h2f
      rcases FAddV3.far_state_branch3 f hf a b ha hb hfar h1f' h2f' with
        ⟨U, R, q, hU, hV, hR, hq, huexp, hrb, hsb⟩
      have hu_exp3 : u.exp = s.expX - BitVec.ofNat f.eBits 1 := by
        dsimp only [u]
        unfold FAddV3.far
        simp only [h1f', h2f'] <;> dsimp
      have hw_exp3 : w.exp = FAddV4.wideExp f s.expX -
          BitVec.ofNat (f.eBits + 1) 1 := by
        dsimp only [w]
        unfold FAddV4.farWide
        simp only [h1f', h2f'] <;> dsimp
      have hXlo : f.eMin + 1 ≤ s.expX.toInt := by
        have h0 := FAddV3.sortOperands_far_expX_ge_eMin_two f hf a b ha hb hfar
        have h0' : f.eMin + 2 ≤ s.expX.toInt := by simpa [s] using h0
        omega
      have hsub := FAddV3.actualExp_sub_one_toInt f hf s.expX hXlo hXmax
      have hw_toInt : w.exp.toInt = s.expX.toInt - 1 := by
        rw [hw_exp3, FAddV4.wideExp_sub_one_toInt f hf s.expX hXlo hXmax]
      have hue_toInt : u.exp.toInt = s.expX.toInt - 1 := by
        rw [hu_exp3, hsub]
      rw [hue_toInt] at huexp
      have hwexp : w.exp.toInt = (U : Int) + f.eMin := by
        rw [hw_toInt]
        exact huexp
      exact ⟨U, R, q, hsign, hU, hV, hR, hq, hwexp, hrb, hsb⟩

theorem FAddV4.close_top2_state_wide (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode) :
    let s := FAddV3.sortOperands f a b
    let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
    let u := FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d
    let w := FAddV4.closeWide f rm s.signX s.subtract s.expY s.manX s.manY s.d
    sumAbs.getLsbD (f.mBits + 2) = true →
    ∃ U R q : Nat,
      u.sign = FAddV3.resultSign f a b rm ∧
      1 ≤ U ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + u.man.toNat ∧
      w.exp.toInt = (U : Int) + f.eMin ∧
      u.roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by

  intro s sumAbs u w hbit2
  have hw : 2 ≤ f.eBits := hf.1
  let A := sumAbs.toNat
  let scaleY := FAddV3.scaleActual f s.expY
  have hA_lt : A < 2 ^ (f.mBits + 3) := by
    dsimp [A, sumAbs]
    exact FAddV3.closeSumAbsolute_lt f s.manX s.manY s.subtract s.d hle
  have hAlo : 2 ^ (f.mBits + 2) ≤ A := by
    have h := getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 2)
      (by simpa [A] using hA_lt)
    have hb := h.mp hbit2
    simpa [A] using hb
  have hApos : 0 < A := by
    have h2 : 0 < 2 ^ (f.mBits + 2) := Nat.two_pow_pos _
    omega
  let U := scaleY + 2
  let R := (A % 4) * 2 ^ scaleY
  let q := A / 4
  have hYlo : f.eMin ≤ s.expY.toInt := by
    simpa [s] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s.expY.toInt ≤ f.eMax := by
    simpa [s] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hYeq : s.expY.toInt = (scaleY : Int) + f.eMin := by
    have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expY hYlo
    simpa [scaleY] using h
  have hAlo4 : 2 ^ f.mBits ≤ A / 4 := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 4)]
    have hpow4 : 2 ^ f.mBits * 4 = 2 ^ (f.mBits + 2) := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
    rw [hpow4]
    exact hAlo
  have hVge : 2 ^ f.mBits ≤ A * 2 ^ scaleY := by
    have hpowle : 2 ^ f.mBits ≤ 2 ^ (f.mBits + 2) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    have hAle : 2 ^ (f.mBits + 2) ≤ A := hAlo
    have hAtoV : A ≤ A * 2 ^ scaleY := by
      simpa using Nat.mul_le_mul_left A (Nat.one_le_two_pow (n := scaleY))
    exact Nat.le_trans (Nat.le_trans hpowle hAle) hAtoV
  have hlog : Nat.log2 (A * 2 ^ scaleY) = f.mBits + U := by
    have hlog0 : Nat.log2 (A * 2 ^ scaleY) = f.mBits + 2 + scaleY := by
      have h := log2_scaled A 0 scaleY (f.mBits + 2) hAlo hA_lt
        (Nat.two_pow_pos scaleY)
      simpa using h
    dsimp [U]
    omega
  have hzfalse : ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0 with
    | false => rfl
    | true =>
      have hz : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = 0 := by
        simpa using h
      have hzA : A = 0 := by simpa [A, sumAbs] using hz
      omega
  have hbit2Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 2) = true := by
    simpa [sumAbs] using hbit2
  have hfields : u.sign =
        (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) ∧
      u.exp = s.expY + BitVec.ofNat f.eBits 2 ∧
      u.man = sumAbs.extractLsb' 2 f.mBits ∧
      u.roundBit = sumAbs.getLsbD 1 ∧
      u.stickyBit = sumAbs.getLsbD 0 := by
    dsimp only [u]
    unfold FAddV3.close
    simp only [hzfalse, hbit2Raw]
    dsimp
    simp [sumAbs]
  rcases hfields with ⟨hu_sign, hu_exp, hu_man, hu_round, hu_sticky⟩
  have hSignSpec : FAddV3.resultSign f a b rm =
      (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) := by
    have h := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
    simpa [s, hzfalse] using h
  have hsign : FAddV3.resultSign f a b rm = u.sign := hSignSpec.trans hu_sign.symm
  have hMag : FAddV3.resultMagnitude f a b = A * 2 ^ scaleY := by
    have h := FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
    simpa [s, sumAbs, A, scaleY] using h
  have hman : u.man.toNat = A / 4 - 2 ^ f.mBits := by
    rw [hu_man]
    exact FAddV3.close_extract_top2 f sumAbs A (by dsimp [A]) hbit2 hA_lt
  have hq : q = 2 ^ f.mBits + u.man.toNat := by
    dsimp [q]
    rw [hman]
    omega
  have hV : A * 2 ^ scaleY = q * 2 ^ U + R := by
    dsimp [q, R, U]
    exact FAddV3.mul_two_pow_eq_div_four A scaleY
  have hRlt : R < 2 ^ U := by
    dsimp [R, U]
    have hmodlt : A % 4 < 4 := Nat.mod_lt _ (by omega : 0 < 4)
    have hmul := Nat.mul_lt_mul_of_pos_right hmodlt (Nat.two_pow_pos scaleY)
    have hpow : 2 ^ (scaleY + 2) = 4 * 2 ^ scaleY := by
      rw [Nat.pow_add]
      rw [show (2 : Nat) ^ 2 = 4 by rfl]
      ac_rfl
    rw [hpow]
    exact hmul
  have hYplus : s.expY.toInt + 2 = (U : Int) + f.eMin := by
    dsimp [U]
    omega
  have hw_exp : w.exp = FAddV4.wideExp f s.expY +
      BitVec.ofNat (f.eBits + 1) 2 := by
    dsimp only [w]
    unfold FAddV4.closeWide
    simp only [hzfalse, hbit2Raw]
    dsimp
  have hexp : w.exp.toInt = (U : Int) + f.eMin := by
    rw [hw_exp, FAddV4.wideExp_add_two_toInt f hf s.expY hYlo hYhi]
    exact hYplus
  have hUminus : U - 1 = scaleY + 1 := by dsimp [U]
  have hbit1dec : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD 1 =
      decide (2 ≤ A % 4) := by
    have h := getLsbD_eq_decide_mod (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d) 1
    simpa [A, sumAbs] using h
  have hIff : (2 ^ (U - 1) ≤ R) ↔ (2 ≤ A % 4) := by
    rw [hUminus]
    have hpow2 : 2 ^ (scaleY + 1) = 2 * 2 ^ scaleY := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hpow2]
    dsimp [R]
    constructor
    · intro h
      exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos scaleY)
    · intro h
      exact Nat.mul_le_mul_right (2 ^ scaleY) h
  have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by
    rw [hu_round, hbit1dec]
    exact decide_eq_decide.mpr hIff.symm
  have hbit0 : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD 0 =
      decide (A % 2 = 1) := by
    have h := getLsbD_zero_decide (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d)
    simpa [A, sumAbs] using h
  have hRmod : R % 2 ^ (U - 1) = (A % 2) * 2 ^ scaleY := by
    rw [hUminus]
    have hpow2 : 2 ^ (scaleY + 1) = 2 * 2 ^ scaleY := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hpow2]
    dsimp [R]
    rw [Nat.mul_mod_mul_right]
    have hdvd : 2 ∣ 4 := ⟨2, by rfl⟩
    rw [Nat.mod_mod_of_dvd A hdvd]
  have hprodne : (A % 2) * 2 ^ scaleY ≠ 0 ↔ A % 2 = 1 := by
    have hlt : A % 2 < 2 := Nat.mod_lt _ (by omega : 0 < 2)
    have htpos : 0 < 2 ^ scaleY := Nat.two_pow_pos scaleY
    constructor
    · intro hne
      by_cases h0 : A % 2 = 0
      · rw [h0, Nat.zero_mul] at hne
        exact absurd rfl hne
      · omega
    · intro h1
      rw [h1]
      exact Nat.mul_ne_zero (by omega) (Nat.ne_of_gt htpos)
  have hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
    rw [hu_sticky, hbit0, hRmod]
    exact decide_eq_decide.mpr hprodne.symm
  have hU : 1 ≤ U := by dsimp [U]; omega
  exact ⟨U, R, q, hsign.symm, hU, hMag.trans hV, hRlt, hq, hexp, hrb, hsb⟩

theorem FAddV4.close_top1_state_wide (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode) :
    let s := FAddV3.sortOperands f a b
    let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
    let u := FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d
    let w := FAddV4.closeWide f rm s.signX s.subtract s.expY s.manX s.manY s.d
    sumAbs.getLsbD (f.mBits + 2) = false →
    sumAbs.getLsbD (f.mBits + 1) = true →
    ∃ U R q : Nat,
      u.sign = FAddV3.resultSign f a b rm ∧
      1 ≤ U ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + u.man.toNat ∧
      w.exp.toInt = (U : Int) + f.eMin ∧
      u.roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by

  intro s sumAbs u w hbit2 hbit1
  have hw : 2 ≤ f.eBits := hf.1
  let A := sumAbs.toNat
  let scaleY := FAddV3.scaleActual f s.expY
  have hA_lt : A < 2 ^ (f.mBits + 3) := by
    dsimp [A, sumAbs]
    exact FAddV3.closeSumAbsolute_lt f s.manX s.manY s.subtract s.d hle
  have hA_lt2 : A < 2 ^ (f.mBits + 2) := by
    have hnot : ¬ 2 ^ (f.mBits + 2) ≤ A := by
      intro hge
      have hb := (getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 2)
        (by simpa [A] using hA_lt)).mpr (by simpa [A] using hge)
      rw [hbit2] at hb
      cases hb
    omega
  have hAlo : 2 ^ (f.mBits + 1) ≤ A := by
    have h := getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 1)
      (by simpa [A] using hA_lt2)
    have hb := h.mp hbit1
    simpa [A] using hb
  have hApos : 0 < A := by
    have h2 : 0 < 2 ^ (f.mBits + 1) := Nat.two_pow_pos _
    omega
  let U := scaleY + 1
  let R := (A % 2) * 2 ^ scaleY
  let q := A / 2
  have hYlo : f.eMin ≤ s.expY.toInt := by
    simpa [s] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s.expY.toInt ≤ f.eMax := by
    simpa [s] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hYeq : s.expY.toInt = (scaleY : Int) + f.eMin := by
    have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expY hYlo
    simpa [scaleY] using h
  have hAlo2 : 2 ^ f.mBits ≤ A / 2 := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
    have hpow2 : 2 ^ f.mBits * 2 = 2 ^ (f.mBits + 1) := by
      rw [show (2 : Nat) = 2 ^ 1 by rfl, ← Nat.pow_add]
    rw [hpow2]
    exact hAlo
  have hVge : 2 ^ f.mBits ≤ A * 2 ^ scaleY := by
    have hpowle : 2 ^ f.mBits ≤ 2 ^ (f.mBits + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    have hAtoV : A ≤ A * 2 ^ scaleY := by
      simpa using Nat.mul_le_mul_left A (Nat.one_le_two_pow (n := scaleY))
    exact Nat.le_trans (Nat.le_trans hpowle hAlo) hAtoV
  have hlog : Nat.log2 (A * 2 ^ scaleY) = f.mBits + U := by
    have hlog0 : Nat.log2 (A * 2 ^ scaleY) = f.mBits + 1 + scaleY := by
      have h := log2_scaled A 0 scaleY (f.mBits + 1) hAlo hA_lt2
        (Nat.two_pow_pos scaleY)
      simpa using h
    dsimp [U]
    omega
  have hzfalse : ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0 with
    | false => rfl
    | true =>
      have hz : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = 0 := by
        simpa using h
      have hzA : A = 0 := by simpa [A, sumAbs] using hz
      omega
  have hbit2Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 2) = false := by
    simpa [sumAbs] using hbit2
  have hbit1Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 1) = true := by
    simpa [sumAbs] using hbit1
  have hfields : u.sign =
        (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) ∧
      u.exp = s.expY + BitVec.ofNat f.eBits 1 ∧
      u.man = sumAbs.extractLsb' 1 f.mBits ∧
      u.roundBit = sumAbs.getLsbD 0 ∧
      u.stickyBit = false := by
    dsimp only [u]
    unfold FAddV3.close
    simp only [hzfalse, hbit2Raw, hbit1Raw]
    dsimp
    simp [sumAbs]
  rcases hfields with ⟨hu_sign, hu_exp, hu_man, hu_round, hu_sticky⟩
  have hSignSpec : FAddV3.resultSign f a b rm =
      (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) := by
    have h := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
    simpa [s, hzfalse] using h
  have hsign : FAddV3.resultSign f a b rm = u.sign := hSignSpec.trans hu_sign.symm
  have hMag : FAddV3.resultMagnitude f a b = A * 2 ^ scaleY := by
    have h := FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
    simpa [s, sumAbs, A, scaleY] using h
  have hman : u.man.toNat = A / 2 - 2 ^ f.mBits := by
    rw [hu_man]
    exact FAddV3.close_extract_top1 f sumAbs A (by dsimp [A]) hbit2 hbit1 hA_lt
  have hq : q = 2 ^ f.mBits + u.man.toNat := by
    dsimp [q]
    rw [hman]
    omega
  have hV : A * 2 ^ scaleY = q * 2 ^ U + R := by
    dsimp [q, R, U]
    exact FAddV3.mul_two_pow_eq_div_two A scaleY
  have hRlt : R < 2 ^ U := by
    dsimp [R, U]
    have hmodlt : A % 2 < 2 := Nat.mod_lt _ (by omega : 0 < 2)
    have hmul := Nat.mul_lt_mul_of_pos_right hmodlt (Nat.two_pow_pos scaleY)
    have hpow : 2 ^ (scaleY + 1) = 2 * 2 ^ scaleY := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hpow]
    exact hmul
  have hYplus : s.expY.toInt + 1 = (U : Int) + f.eMin := by
    dsimp [U]
    omega
  have hw_exp : w.exp = FAddV4.wideExp f s.expY +
      BitVec.ofNat (f.eBits + 1) 1 := by
    dsimp only [w]
    unfold FAddV4.closeWide
    simp only [hzfalse, hbit2Raw, hbit1Raw]
    dsimp
  have hexp : w.exp.toInt = (U : Int) + f.eMin := by
    rw [hw_exp, FAddV4.wideExp_add_one_toInt f hf s.expY hYlo hYhi]
    exact hYplus
  have hUminus : U - 1 = scaleY := by dsimp [U]
  have hbit0 : sumAbs.getLsbD 0 = decide (A % 2 = 1) := by
    have h := getLsbD_zero_decide sumAbs
    simpa [A] using h
  have hIff : (2 ^ (U - 1) ≤ R) ↔ (A % 2 = 1) := by
    rw [hUminus]
    dsimp [R]
    constructor
    · intro h
      have hle : 1 ≤ A % 2 := by
        rcases Nat.eq_zero_or_pos (A % 2) with h0 | hpos
        · rw [h0, Nat.zero_mul] at h
          have := Nat.two_pow_pos scaleY
          omega
        · omega
      have hlt : A % 2 < 2 := Nat.mod_lt _ (by omega : 0 < 2)
      omega
    · intro h
      rw [h]
      simp
  have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by
    rw [hu_round, hbit0]
    exact decide_eq_decide.mpr hIff.symm
  have hRmod : R % 2 ^ (U - 1) = 0 := by
    rw [hUminus]
    dsimp [R]
    rw [Nat.mul_comm]
    exact Nat.mul_mod_right (2 ^ scaleY) (A % 2)
  have hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
    rw [hu_sticky, hRmod]
    simp
  have hU : 1 ≤ U := by dsimp [U]; omega
  exact ⟨U, R, q, hsign.symm, hU, hMag.trans hV, hRlt, hq, hexp, hrb, hsb⟩

theorem FAddV4.close_normal_state_wide (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode) :
    let s := FAddV3.sortOperands f a b
    let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
    let u := FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d
    let w := FAddV4.closeWide f rm s.signX s.subtract s.expY s.manX s.manY s.d
    sumAbs.toNat ≠ 0 →
    sumAbs.getLsbD (f.mBits + 2) = false →
    sumAbs.getLsbD (f.mBits + 1) = false →
    FAddV3.closeOutputSubnormal f s.expY (FAddV3.closeLeadingZeros f sumAbs) = false →
    ∃ U R q : Nat,
      u.sign = FAddV3.resultSign f a b rm ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + u.man.toNat ∧
      w.exp.toInt = (U : Int) + f.eMin ∧
      u.roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by

  intro s sumAbs u w hnonzero hbit2 hbit1 hnotsub
  have hw : 2 ≤ f.eBits := hf.1
  let A := sumAbs.toNat
  let leadingZeros := FAddV3.closeLeadingZeros f sumAbs
  let scaleY := FAddV3.scaleActual f s.expY
  have hA_lt : A < 2 ^ (f.mBits + 3) := by
    dsimp [A, sumAbs]
    exact FAddV3.closeSumAbsolute_lt f s.manX s.manY s.subtract s.d hle
  have hA_lt2 : A < 2 ^ (f.mBits + 2) := by
    have hnot : ¬ 2 ^ (f.mBits + 2) ≤ A := by
      intro hge
      have hb := (getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 2)
        (by simpa [A] using hA_lt)).mpr (by simpa [A] using hge)
      rw [hbit2] at hb
      cases hb
    omega
  have hA_lt1 : A < 2 ^ (f.mBits + 1) := by
    have hnot : ¬ 2 ^ (f.mBits + 1) ≤ A := by
      intro hge
      have hb := (getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 1)
        (by simpa [A] using hA_lt2)).mpr (by simpa [A] using hge)
      rw [hbit1] at hb
      cases hb
    omega
  have hApos : 0 < A := by omega
  have hlead : leadingZeros = f.mBits - Nat.log2 A := by
    dsimp [leadingZeros, A]
    exact FAddV3.closeLeadingZeros_eq f sumAbs (by simpa [A] using hA_lt1)
  have hYlo : f.eMin ≤ s.expY.toInt := by
    simpa [s] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s.expY.toInt ≤ f.eMax := by
    simpa [s] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hYeq : s.expY.toInt = (scaleY : Int) + f.eMin := by
    have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expY hYlo
    simpa [scaleY] using h
  have hExpNorm : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt =
      s.expY.toInt - (leadingZeros : Int) := by
    simpa [FAddV3.closeExpNorm] using
      (FAddV3.close_expNorm_toInt f hf s.expY leadingZeros hYlo hYhi
        (FAddV3.closeLeadingZeros_le_mBits f sumAbs))
  have hnotsubI : f.eMin ≤ (FAddV3.closeExpNorm f s.expY leadingZeros).toInt := by
    have hb := hnotsub
    simp [FAddV3.closeOutputSubnormal] at hb
    omega
  have hscaleGe : leadingZeros ≤ scaleY := by
    have hEN := hExpNorm
    have hlt := hnotsubI
    have hInt : (leadingZeros : Int) ≤ (scaleY : Int) := by
      have hY' : s.expY.toInt = (scaleY : Int) + f.eMin := hYeq
      omega
    exact_mod_cast hInt
  let U := scaleY - leadingZeros
  let q := A * 2 ^ leadingZeros
  have hAlog := (Nat.log2_eq_iff (n := A) (k := Nat.log2 A) (by omega)).mp rfl
  rcases hAlog with ⟨hAlogLo, hAlogHi⟩
  have hkle : Nat.log2 A ≤ f.mBits := by
    have h := Nat.log2_lt (n := A) (k := f.mBits + 1) (by omega)
    exact Nat.lt_succ_iff.mp (h.mpr hA_lt1)
  have hqlo : 2 ^ f.mBits ≤ q := by
    dsimp [q]
    rw [hlead]
    have hpowm : 2 ^ f.mBits = 2 ^ Nat.log2 A * 2 ^ (f.mBits - Nat.log2 A) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpowm]
    exact Nat.mul_le_mul_right (2 ^ (f.mBits - Nat.log2 A)) hAlogLo
  have hqhi : q < 2 ^ (f.mBits + 1) := by
    dsimp [q]
    rw [hlead]
    have hpowm : 2 ^ (f.mBits + 1) =
        2 ^ (Nat.log2 A + 1) * 2 ^ (f.mBits - Nat.log2 A) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc
      A * 2 ^ (f.mBits - Nat.log2 A) <
          2 ^ (Nat.log2 A + 1) * 2 ^ (f.mBits - Nat.log2 A) :=
        Nat.mul_lt_mul_of_pos_right hAlogHi (Nat.two_pow_pos (f.mBits - Nat.log2 A))
      _ = 2 ^ (f.mBits + 1) := hpowm.symm
  have hzfalse : ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0 with
    | false => rfl
    | true =>
      have hz : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = 0 := by
        simpa using h
      have hzA : A = 0 := by simpa [A, sumAbs] using hz
      omega
  have hbit2Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 2) = false := by
    simpa [sumAbs] using hbit2
  have hbit1Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 1) = false := by
    simpa [sumAbs] using hbit1
  have hnotsubRaw : FAddV3.closeOutputSubnormal f s.expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d)) = false := by
    simpa [sumAbs] using hnotsub
  have hfields : u.sign =
        (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) ∧
      u.exp = BitVec.setWidth f.eBits (FAddV3.closeExpNorm f s.expY leadingZeros) ∧
      u.man = FAddV3.closeNormalMan f A leadingZeros ∧
      u.roundBit = false ∧ u.stickyBit = false := by
    dsimp only [u]
    unfold FAddV3.close
    simp only [hzfalse, hbit2Raw, hbit1Raw, hnotsubRaw]
    dsimp
    simp [sumAbs, leadingZeros, A]
  rcases hfields with ⟨hu_sign, hu_exp, hu_man, hu_round, hu_sticky⟩
  have hSignSpec : FAddV3.resultSign f a b rm =
      (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) := by
    have h := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
    simpa [s, hzfalse] using h
  have hsign : FAddV3.resultSign f a b rm = u.sign := hSignSpec.trans hu_sign.symm
  have hMag : FAddV3.resultMagnitude f a b = A * 2 ^ scaleY := by
    have h := FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
    simpa [s, sumAbs, A, scaleY] using h
  have hman : u.man.toNat = q - 2 ^ f.mBits := by
    rw [hu_man]
    dsimp [FAddV3.closeNormalMan]
    rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hqhi2 : A * 2 ^ leadingZeros < 2 * 2 ^ f.mBits := by
      have h := hqhi
      have hp : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hp] at h
      simpa [q] using h
    have hinner : A * 2 ^ leadingZeros % 2 ^ f.mBits = q - 2 ^ f.mBits := by
      exact mod_eq_sub_of_half_le (A * 2 ^ leadingZeros) (2 ^ f.mBits)
        (by simpa [q] using hqlo) hqhi2
    rw [hinner]
    have hlt : q - 2 ^ f.mBits < 2 ^ f.mBits := by omega
    rw [Nat.mod_eq_of_lt hlt]
  have hq : q = 2 ^ f.mBits + u.man.toNat := by
    rw [hman]
    omega
  have hV : A * 2 ^ scaleY = q * 2 ^ U + 0 := by
    dsimp [q, U]
    rw [Nat.mul_assoc, ← Nat.pow_add]
    have hsum : leadingZeros + (scaleY - leadingZeros) = scaleY :=
      Nat.add_sub_of_le hscaleGe
    simp [hsum]
  have hRlt : 0 < 2 ^ U := Nat.two_pow_pos U
  have hExpNormU : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt =
      (U : Int) + f.eMin := by
    have hUcast : (U : Int) = (scaleY : Int) - (leadingZeros : Int) := by
      dsimp [U]
      exact Int.natCast_sub hscaleGe
    have hEN := hExpNorm
    omega
  have heMaxEq : f.eMax = (2 : Int) ^ (f.eBits - 1) - 1 := by
    simpa [Format.eMax] using bias_intCast f
  have heMinEq : f.eMin = 2 - (2 : Int) ^ (f.eBits - 1) := by
    unfold Format.eMin
    have hb := bias_intCast f
    omega
  have hENle : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt ≤ f.eMax := by
    rw [hExpNorm]
    have hlead0 : (0 : Int) ≤ (leadingZeros : Int) := Int.natCast_nonneg _
    omega
  have hpowE : ((2 ^ f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) := by
    have h : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) :=
      pow_two_eq_two_mul_pred f.eBits (by omega)
    exact_mod_cast h
  have hENgeW : -((2 ^ f.eBits : Nat) : Int) ≤
      (FAddV3.closeExpNorm f s.expY leadingZeros).toInt := by
    have hminLt : -((2 ^ f.eBits : Nat) : Int) ≤ f.eMin := by
      rw [heMinEq, hpowE]
      omega
    omega
  have hENltW : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt <
      ((2 ^ f.eBits : Nat) : Int) := by
    have hmaxLt : f.eMax < ((2 ^ f.eBits : Nat) : Int) := by
      rw [heMaxEq, hpowE]
      omega
    omega
  have hset : (BitVec.setWidth (f.eBits + 1)
      (FAddV3.closeExpNorm f s.expY leadingZeros)).toInt =
      (FAddV3.closeExpNorm f s.expY leadingZeros).toInt := by
    apply toInt_setWidth_eq
      (x := FAddV3.closeExpNorm f s.expY leadingZeros)
    · omega
    · exact Nat.succ_le_succ (Nat.le_max_left _ _)
    · exact hENgeW
    · exact hENltW
  have hw_exp : w.exp = BitVec.setWidth (f.eBits + 1)
      (FAddV3.closeExpNorm f s.expY leadingZeros) := by
    dsimp only [w]
    unfold FAddV4.closeWide
    simp only [hzfalse, hbit2Raw, hbit1Raw, hnotsubRaw]
    dsimp
  have hexp : w.exp.toInt = (U : Int) + f.eMin := by
    rw [hw_exp, hset]
    exact hExpNormU
  have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ 0) := by
    rw [hu_round]
    have hpos : 0 < 2 ^ (U - 1) := Nat.two_pow_pos _
    have hnotle : ¬ 2 ^ (U - 1) ≤ 0 := by omega
    simp [hnotle]
  have hsb : u.stickyBit = decide (0 % 2 ^ (U - 1) ≠ 0) := by
    rw [hu_sticky]
    simp
  exact ⟨U, 0, q, hsign.symm, hMag.trans hV, hRlt, hq, hexp, hrb, hsb⟩



theorem FAddV4.roundCarry_false (f : Format) (rm : RoundingMode)
    (u : FAddV3.Unrounded f)
    (hrb : u.roundBit = false) (hsb : u.stickyBit = false) :
    FAddV4.roundCarry f rm u = false := by
  unfold FAddV4.roundCarry
  have hinc : FAddV4.roundIncrement f rm u = false := by
    unfold FAddV4.roundIncrement
    rw [hrb, hsb, FAddV2.roundingLogic_eq]
    cases rm <;> simp
  simp [hinc]

/-- The integer value of the wide representation of `-bias`. -/
theorem FAddV4.wideMinusBias_toInt (f : Format) (hf : f.Valid) :
    (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt = -(f.bias : Int) := by
  have hw : 2 ≤ f.eBits := hf.1
  rw [BitVec.toInt_ofInt]
  have hbI := bias_intCast f
  have hpowE : ((2 ^ f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) := by
    have h : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) :=
      pow_two_eq_two_mul_pred f.eBits (by omega)
    exact_mod_cast h
  have hpow : ((2 ^ (f.eBits + 1) : Nat) : Int) = 2 * ((2 ^ f.eBits : Nat) : Int) := by
    have h : 2 ^ (f.eBits + 1) = 2 * 2 ^ f.eBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    exact_mod_cast h
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 1))
  · rw [hpow, hpowE]
    omega
  · rw [hpow, hpowE]
    omega


theorem FAddV4.close_zero_state_wide (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode) :
    let s := FAddV3.sortOperands f a b
    let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
    let u := FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d
    let w := FAddV4.closeWide f rm s.signX s.subtract s.expY s.manX s.manY s.d
    sumAbs.toNat = 0 →
    FAddV3.resultMagnitude f a b = 0 ∧
      w.exp.toInt = -(f.bias : Int) ∧
      u.roundBit = false ∧ u.stickyBit = false := by
  intro s sumAbs u w hzero
  have hzeroS : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = 0 := by
    simpa [sumAbs] using hzero
  have hzbool : ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) = true := by
    rw [hzeroS]
    rfl
  have hfields : u.sign = (s.subtract && decide (rm = RoundingMode.RDN)) ∧
      u.exp = BitVec.ofInt f.eBits (-(f.bias : Int)) ∧
      u.man = BitVec.ofNat f.mBits 0 ∧
      u.roundBit = false ∧ u.stickyBit = false := by
    dsimp only [u]
    unfold FAddV3.close
    simp only [hzbool]
    dsimp
    simp
  rcases hfields with ⟨hu_sign, hu_exp, hu_man, hu_round, hu_sticky⟩
  have hMag : FAddV3.resultMagnitude f a b =
      (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat *
        2 ^ FAddV3.scaleActual f s.expY := by
    simpa [s] using FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
  have hMag0 : FAddV3.resultMagnitude f a b = 0 := by
    rw [hMag, hzeroS, Nat.zero_mul]
  have hw_exp : w.exp = BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
    dsimp only [w]
    unfold FAddV4.closeWide
    simp only [hzbool]
    dsimp
  have hwexp : w.exp.toInt = -(f.bias : Int) := by
    rw [hw_exp]
    exact FAddV4.wideMinusBias_toInt f hf
  exact ⟨hMag0, hwexp, hu_round, hu_sticky⟩

theorem FAddV4.close_subnormal_state_wide (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode) :
    let s := FAddV3.sortOperands f a b
    let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
    let u := FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d
    let w := FAddV4.closeWide f rm s.signX s.subtract s.expY s.manX s.manY s.d
    sumAbs.toNat ≠ 0 →
    sumAbs.getLsbD (f.mBits + 2) = false →
    sumAbs.getLsbD (f.mBits + 1) = false →
    FAddV3.closeOutputSubnormal f s.expY (FAddV3.closeLeadingZeros f sumAbs) = true →
    FAddV3.resultMagnitude f a b < 2 ^ f.mBits ∧
      w.exp.toInt = -(f.bias : Int) ∧
      u.roundBit = false ∧ u.stickyBit = false := by

  intro s sumAbs u w hnonzero hbit2 hbit1 hout
  let A := sumAbs.toNat
  let leadingZeros := FAddV3.closeLeadingZeros f sumAbs
  let scaleY := FAddV3.scaleActual f s.expY
  have hA_lt : A < 2 ^ (f.mBits + 3) := by
    dsimp [A, sumAbs]
    exact FAddV3.closeSumAbsolute_lt f s.manX s.manY s.subtract s.d hle
  have hA_lt2 : A < 2 ^ (f.mBits + 2) := by
    have hnot : ¬ 2 ^ (f.mBits + 2) ≤ A := by
      intro hge
      have hb := (getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 2)
        (by simpa [A] using hA_lt)).mpr (by simpa [A] using hge)
      rw [hbit2] at hb
      cases hb
    omega
  have hA_lt1 : A < 2 ^ (f.mBits + 1) := by
    have hnot : ¬ 2 ^ (f.mBits + 1) ≤ A := by
      intro hge
      have hb := (getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 1)
        (by simpa [A] using hA_lt2)).mpr (by simpa [A] using hge)
      rw [hbit1] at hb
      cases hb
    omega
  have hApos : 0 < A := by omega
  have hlead : leadingZeros = f.mBits - Nat.log2 A := by
    dsimp [leadingZeros, A]
    exact FAddV3.closeLeadingZeros_eq f sumAbs (by simpa [A] using hA_lt1)
  have hYlo : f.eMin ≤ s.expY.toInt := by
    simpa [s] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s.expY.toInt ≤ f.eMax := by
    simpa [s] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hleft : FAddV3.closeLeftShift f s.expY = scaleY := by
    dsimp [FAddV3.closeLeftShift, scaleY, FAddV3.scaleActual]
    exact FAddV3.close_leftShift_toNat f hf s.expY hYlo hYhi
  have hExpNorm : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt =
      s.expY.toInt - (leadingZeros : Int) := by
    simpa [FAddV3.closeExpNorm] using
      (FAddV3.close_expNorm_toInt f hf s.expY leadingZeros hYlo hYhi
        (FAddV3.closeLeadingZeros_le_mBits f sumAbs))
  have houtI : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt < f.eMin := by
    have hb := hout
    simp [FAddV3.closeOutputSubnormal] at hb
    exact hb
  have hscaleLt : scaleY < leadingZeros := by
    have hY := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expY hYlo
    have hEN := hExpNorm
    have hlt := houtI
    have hInt : (scaleY : Int) < (leadingZeros : Int) := by
      have hY' : s.expY.toInt = (scaleY : Int) + f.eMin := by simpa [scaleY] using hY
      omega
    exact_mod_cast hInt
  have hlogle : Nat.log2 A ≤ f.mBits := by
    have h := Nat.log2_lt (n := A) (k := f.mBits + 1) (by omega)
    exact Nat.lt_succ_iff.mp (h.mpr hA_lt1)
  have hlogscale : Nat.log2 A + scaleY < f.mBits := by
    omega
  have hAlog : A < 2 ^ (Nat.log2 A + 1) := by
    have h := Nat.log2_lt (n := A) (k := Nat.log2 A + 1) (by omega)
    exact h.mp (by omega)
  have hVlt : A * 2 ^ scaleY < 2 ^ f.mBits := by
    calc
      A * 2 ^ scaleY < 2 ^ (Nat.log2 A + 1) * 2 ^ scaleY :=
        Nat.mul_lt_mul_of_pos_right hAlog (Nat.two_pow_pos scaleY)
      _ = 2 ^ (Nat.log2 A + 1 + scaleY) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ f.mBits := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
  have hzfalse : ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) = false := by
    dsimp [A] at hnonzero
    cases h : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0 with
    | false => rfl
    | true =>
      have hz : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = 0 := by
        simpa using h
      exact absurd hz (by simpa [A, sumAbs] using hnonzero)
  have hbit2Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 2) = false := by
    simpa [sumAbs] using hbit2
  have hbit1Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 1) = false := by
    simpa [sumAbs] using hbit1
  have houtRaw : FAddV3.closeOutputSubnormal f s.expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d)) = true := by
    simpa [sumAbs] using hout
  have hfields : u.sign =
        (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) ∧
      u.exp = BitVec.ofInt f.eBits (-(f.bias : Int)) ∧
      u.man = FAddV3.closeSubnormalMan f
        (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat
        (FAddV3.closeLeftShift f s.expY) ∧
      u.roundBit = false ∧ u.stickyBit = false := by
    dsimp only [u]
    unfold FAddV3.close
    simp only [hzfalse, hbit2Raw, hbit1Raw, houtRaw]
    dsimp
    simp
  rcases hfields with ⟨hu_sign, hu_exp, hu_man, hu_round, hu_sticky⟩
  have hSignSpec : FAddV3.resultSign f a b rm =
      (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) := by
    have h := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
    simpa [s, hzfalse] using h
  have hsign : FAddV3.resultSign f a b rm = u.sign := hSignSpec.trans hu_sign.symm
  have hMag : FAddV3.resultMagnitude f a b = A * 2 ^ scaleY := by
    have h := FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
    simpa [s, sumAbs, A, scaleY] using h
  have hMagLt : FAddV3.resultMagnitude f a b < 2 ^ f.mBits := by
    rw [hMag]
    exact hVlt
  have hw_exp : w.exp = BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
    dsimp only [w]
    unfold FAddV4.closeWide
    simp only [hzfalse, hbit2Raw, hbit1Raw, houtRaw]
    dsimp
  have hwexp : w.exp.toInt = -(f.bias : Int) := by
    rw [hw_exp]
    exact FAddV4.wideMinusBias_toInt f hf
  exact ⟨hMagLt, hwexp, hu_round, hu_sticky⟩


theorem FAddV4.far_sign_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    let s := FAddV3.sortOperands f a b
    (FAddV4.farWide f s.signX s.subtract s.expX s.manX s.manY s.d).sign =
      FAddV3.resultSign f a b rm := by
  intro s
  have h := FAddV3.far_resultSign_eq f hf a b ha hb hfar rm
  have h' : FAddV3.resultSign f a b rm = s.signX := by simpa [s] using h
  dsimp [FAddV4.farWide]
  unfold FAddV3.far
  exact h'.symm

theorem FAddV4.magnitudeUnits_lt (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    FAddV3.magnitudeUnits f x < 2 ^ (f.mBits + 2 ^ f.eBits - 2) := by
  have hw : 2 ≤ f.eBits := hf.1
  have hman : (f.manField x).toNat < 2 ^ f.mBits := (f.manField x).isLt
  have hemax : (f.expField x).toNat ≤ 2 ^ f.eBits - 2 := by
    have hne : (f.expField x).toNat ≠ 2 ^ f.eBits - 1 := by simpa using hx.1
    have hlt : (f.expField x).toNat < 2 ^ f.eBits := (f.expField x).isLt
    omega
  have hpow4 : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 2 ≤ f.eBits)
    simpa using h
  dsimp [FAddV3.magnitudeUnits]
  split
  · rename_i he0
    have h1 : (f.manField x).toNat < 2 ^ (f.mBits + 2 ^ f.eBits - 2) := by
      have hltpow : 2 ^ f.mBits < 2 ^ (f.mBits + 2 ^ f.eBits - 2) := by
        apply Nat.pow_lt_pow_right (by omega : 1 < 2)
        omega
      omega
    exact h1
  · rename_i he0
    have hbase : 2 ^ f.mBits + (f.manField x).toNat < 2 ^ (f.mBits + 1) := by
      have h2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      omega
    have hexp : (f.expField x).toNat - 1 ≤ 2 ^ f.eBits - 3 := by omega
    have hpowle : 2 ^ ((f.expField x).toNat - 1) ≤ 2 ^ (2 ^ f.eBits - 3) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) hexp
    have hprod : (2 ^ f.mBits + (f.manField x).toNat) *
        2 ^ ((f.expField x).toNat - 1) <
        2 ^ (f.mBits + 2 ^ f.eBits - 2) := by
      have h1 : (2 ^ f.mBits + (f.manField x).toNat) *
          2 ^ ((f.expField x).toNat - 1) <
          2 ^ (f.mBits + 1) * 2 ^ ((f.expField x).toNat - 1) :=
        Nat.mul_lt_mul_of_pos_right hbase (Nat.two_pow_pos _)
      have h2 : 2 ^ (f.mBits + 1) * 2 ^ ((f.expField x).toNat - 1) ≤
          2 ^ (f.mBits + 1) * 2 ^ (2 ^ f.eBits - 3) :=
        Nat.mul_le_mul_left _ hpowle
      have h3 : 2 ^ (f.mBits + 1) * 2 ^ (2 ^ f.eBits - 3) =
          2 ^ (f.mBits + 2 ^ f.eBits - 2) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      omega
    exact hprod

theorem FAddV4.signedUnits_abs (f : Format) (x : BitVec f.width) :
    (FAddV3.signedUnits f x).natAbs = FAddV3.magnitudeUnits f x := by
  unfold FAddV3.signedUnits
  split
  · simp [Int.natAbs_neg]
  · simp

theorem FAddV4.resultMagnitude_lt (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FAddV3.resultMagnitude f a b < 2 ^ (f.mBits + 2 ^ f.eBits - 1) := by
  have hw : 2 ≤ f.eBits := hf.1
  have hw4 : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) hw
    simpa using h
  let A := FAddV3.magnitudeUnits f a
  let B := FAddV3.magnitudeUnits f b
  let M := 2 ^ (f.mBits + 2 ^ f.eBits - 2)
  have hAlo : A < M := FAddV4.magnitudeUnits_lt f hf a ha
  have hBlo : B < M := FAddV4.magnitudeUnits_lt f hf b hb
  have hle := Int.natAbs_add_le (FAddV3.signedUnits f a) (FAddV3.signedUnits f b)
  rw [FAddV4.signedUnits_abs f a, FAddV4.signedUnits_abs f b] at hle
  have hsum : FAddV3.resultMagnitude f a b ≤ A + B := by
    dsimp [FAddV3.resultMagnitude, FAddV3.exactSum, A, B]
    exact hle
  have hAB : A + B < 2 * M := by
    have h1 : A + B < M + M := Nat.add_lt_add hAlo hBlo
    simpa [Nat.two_mul] using h1
  have hM2 : 2 * M = 2 ^ (f.mBits + 2 ^ f.eBits - 1) := by
    dsimp [M]
    have hexp : f.mBits + 2 ^ f.eBits - 1 = (f.mBits + 2 ^ f.eBits - 2) + 1 := by omega
    rw [hexp, Nat.pow_succ]
    exact Nat.mul_comm _ _
  have hltM : FAddV3.resultMagnitude f a b < 2 * M := Nat.lt_of_le_of_lt hsum hAB
  rwa [hM2] at hltM


theorem FAddV4.wideAddOne_toInt_of_range (f : Format) (hf : f.Valid)
    (x : BitVec (f.eBits + 1)) (hlo : f.eMin ≤ x.toInt)
    (hhi : x.toInt ≤ f.eMax + 1) :
    (x + BitVec.ofNat (f.eBits + 1) 1).toInt = x.toInt + 1 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hof : (BitVec.ofNat (f.eBits + 1) 1).toInt = 1 :=
    FAddV4.ofNat_one_toInt (f.eBits + 1) (by omega)
  have hpow : 2 ^ (f.eBits + 1) = 2 * 2 ^ f.eBits := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpowI : ((2 ^ (f.eBits + 1) : Nat) : Int) = 2 * ((2 ^ f.eBits : Nat) : Int) := by
    exact_mod_cast hpow
  have hpowE : ((2 ^ f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) := by
    have h : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) :=
      pow_two_eq_two_mul_pred f.eBits (by omega)
    exact_mod_cast h
  have hbI := bias_intCast f
  have hbias1 : (1 : Int) ≤ (f.bias : Int) := by
    unfold Format.bias
    have hpow2 : 2 ≤ 2 ^ (f.eBits - 1) := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 1 ≤ f.eBits - 1)
      simpa using h
    omega
  rw [BitVec.toInt_add, hof]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 1))
  · rw [hpowI, hpowE]
    have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    omega
  · rw [hpowI, hpowE]
    have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    omega

theorem FAddV4.specExp_eq_of_state (f : Format)
    (a b : BitVec f.width) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) (U R q : Nat)
    (hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R)
    (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + u.man.toNat)
    (hsign : u.sign = FAddV3.resultSign f a b rm) :
    FAddV3.specExp f a b rm =
      U + 1 + (if q + FAddV3.roundIncrement rm u.sign q R U = 2 ^ (f.mBits + 1) then 1 else 0) := by
  let V := FAddV3.resultMagnitude f a b
  have hVV : V = q * 2 ^ U + R := hV
  have hman_lt : u.man.toNat < 2 ^ f.mBits := u.man.isLt
  have hqlo : 2 ^ f.mBits ≤ q := by rw [hq]; omega
  have hVlo : 2 ^ f.mBits ≤ V := by
    have hpowU : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    have hqpow : 2 ^ f.mBits ≤ 2 ^ f.mBits * 2 ^ U := by
      simpa using Nat.mul_le_mul_left (2 ^ f.mBits) hpowU
    have hqpow2 : 2 ^ f.mBits * 2 ^ U ≤ q * 2 ^ U :=
      Nat.mul_le_mul_right (2 ^ U) hqlo
    rw [hVV]
    omega
  have hVlt : V < 2 ^ (f.mBits + U + 1) := by
    have hqhi : q < 2 ^ (f.mBits + 1) := by
      rw [hq]
      have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      omega
    have h1 : q * 2 ^ U + R < (q + 1) * 2 ^ U := by
      calc
        q * 2 ^ U + R < q * 2 ^ U + 2 ^ U :=
          Nat.add_lt_add_left hR (q * 2 ^ U)
        _ = (q + 1) * 2 ^ U := by rw [Nat.succ_mul]
    have h2 : (q + 1) * 2 ^ U ≤ 2 ^ (f.mBits + 1) * 2 ^ U :=
      Nat.mul_le_mul_right (2 ^ U) (by omega)
    have h3 : 2 ^ (f.mBits + 1) * 2 ^ U = 2 ^ (f.mBits + U + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hVV]
    omega
  have hVne : V ≠ 0 := by omega
  have hVdiv : V / 2 ^ U = q := by
    rw [hVV, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos U),
      Nat.div_eq_of_lt hR, Nat.zero_add]
  have hVmod : V % 2 ^ U = R := by
    rw [hVV, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR]
  have hlog : Nat.log2 V = f.mBits + U := by
    apply (Nat.log2_eq_iff hVne).2
    constructor
    · rw [hVV]
      have hpow : 2 ^ (f.mBits + U) = 2 ^ f.mBits * 2 ^ U := Nat.pow_add 2 f.mBits U
      rw [hpow]
      have h1 : 2 ^ f.mBits * 2 ^ U ≤ q * 2 ^ U :=
        Nat.mul_le_mul_right (2 ^ U) hqlo
      omega
    · exact hVlt
  have hlogsub : Nat.log2 V - f.mBits = U := by omega
  dsimp only [FAddV3.specExp]
  rw [← hsign]
  change FAddV3.roundExp f V u.sign rm =
    U + 1 + (if q + FAddV3.roundIncrement rm u.sign q R U = 2 ^ (f.mBits + 1) then 1 else 0)
  dsimp [FAddV3.roundExp]
  rw [ite_eq_right hVne, ite_eq_right (by omega : ¬ V < 2 ^ f.mBits)]
  rw [hlogsub, hVdiv, hVmod]


theorem FAddV4.unrounded_sign_eq (f : Format) (rm : RoundingMode)
    (a b : BitVec f.width) :
    (FAddV4.unrounded f rm a b).sign = (FAddV3.unrounded f rm a b).sign := by
  dsimp [FAddV4.unrounded, FAddV3.unrounded]
  by_cases h : 2 ≤ (FAddV3.sortOperands f a b).d
  · simp [h, FAddV4.farWide, FAddV3.far]
  · simp [h, FAddV4.closeWide, FAddV3.close]

theorem FAddV4.finiteResult_eq_of_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (U R q : Nat)
    (hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R)
    (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + (FAddV3.unrounded f rm a b).man.toNat)
    (hWexp : (FAddV4.unrounded f rm a b).exp.toInt = (U : Int) + f.eMin)
    (hSign : (FAddV3.unrounded f rm a b).sign = FAddV3.resultSign f a b rm)
    (hrb : (FAddV3.unrounded f rm a b).roundBit = decide (2 ^ (U - 1) ≤ R))
    (hsb : (FAddV3.unrounded f rm a b).stickyBit = decide (R % 2 ^ (U - 1) ≠ 0)) :
    FAddV4.finiteResult f rm a b = FAddV4.finiteSpec f a b rm := by
  have hw : 2 ≤ f.eBits := hf.1
  have hw4 : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) hw
    simpa using h
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  have hq' : q = 2 ^ f.mBits + u.man.toNat := hq
  have hWexp' : w.exp.toInt = (U : Int) + f.eMin := hWexp
  have hSign' : u.sign = FAddV3.resultSign f a b rm := hSign
  have hWsign : w.sign = FAddV3.resultSign f a b rm :=
    (FAddV4.unrounded_sign_eq f rm a b).trans hSign
  have hrb' : u.roundBit = decide (2 ^ (U - 1) ≤ R) := hrb
  have hsb' : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := hsb
  let carry := FAddV4.roundCarry f rm u
  let expAdj := if carry then w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp
  have hcarry := FAddV4.roundCarry_iff f hf u rm U R q hR hq' hrb' hsb'
  have hspecE := FAddV4.specExp_eq_of_state f a b rm u U R q hV hR hq' hSign'
  have hcarrySpec : FAddV3.specExp f a b rm =
      U + 1 + (if carry then 1 else 0) := by
    rw [hspecE]
    by_cases hc : q + FAddV3.roundIncrement rm u.sign q R U = 2 ^ (f.mBits + 1)
    · have hct : carry = true := hcarry.mpr hc
      simp [hc, hct]
    · have hcf : carry = false := by
        cases h : carry
        · rfl
        · exfalso
          exact hc (hcarry.mp h)
      simp [hc, hcf]
  have hVmax := FAddV4.resultMagnitude_lt f hf a b ha hb
  have hUle : U ≤ 2 ^ f.eBits - 2 := by
    by_cases hle : U ≤ 2 ^ f.eBits - 2
    · exact hle
    · exfalso
      have hUge : 2 ^ f.eBits - 1 ≤ U := by omega
      have hqlo : 2 ^ f.mBits ≤ q := by rw [hq']; omega
      have hVbig : 2 ^ (f.mBits + 2 ^ f.eBits - 1) ≤ FAddV3.resultMagnitude f a b := by
        rw [hV]
        have h1 : 2 ^ f.mBits * 2 ^ (2 ^ f.eBits - 1) ≤ q * 2 ^ U := by
          have hml : 2 ^ f.mBits * 2 ^ (2 ^ f.eBits - 1) ≤ q * 2 ^ (2 ^ f.eBits - 1) :=
            Nat.mul_le_mul_right _ hqlo
          have hpow : 2 ^ (2 ^ f.eBits - 1) ≤ 2 ^ U :=
            Nat.pow_le_pow_right (by omega : 0 < 2) hUge
          have hmr : q * 2 ^ (2 ^ f.eBits - 1) ≤ q * 2 ^ U :=
            Nat.mul_le_mul_left _ hpow
          exact Nat.le_trans hml hmr
        have hexp : f.mBits + 2 ^ f.eBits - 1 = f.mBits + (2 ^ f.eBits - 1) := by omega
        rw [hexp, Nat.pow_add]
        omega
      omega
  have hspan := FAddV3.eMax_eq_eMin_add f hf
  have hWle : w.exp.toInt ≤ f.eMax + 1 := by
    rw [hWexp']
    have hUleInt : (U : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by exact_mod_cast hUle
    omega
  have hWlo : f.eMin ≤ w.exp.toInt := by
    rw [hWexp']
    have hU0 : (0 : Int) ≤ (U : Int) := Int.natCast_nonneg U
    omega
  have hexpAdj : expAdj.toInt = (U : Int) + f.eMin + (if carry then 1 else 0) := by
    dsimp [expAdj]
    by_cases hc : carry
    · simp only [hc, ite_true]
      rw [FAddV4.wideAddOne_toInt_of_range f hf w.exp hWlo hWle, hWexp']
    · have hcf : carry = false := by
        cases h : carry
        · rfl
        · exact absurd h hc
      simp [hcf, hWexp']
  have hspecInt : (FAddV3.specExp f a b rm : Int) =
      (U : Int) + 1 + (if carry then 1 else 0) := by
    rw [hcarrySpec]
    by_cases hc : carry <;> simp [hc]
  have hoverflow : f.eMax < expAdj.toInt ↔
      FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 := by
    rw [hexpAdj]
    constructor
    · intro h
      have hInt : ((2 ^ f.eBits - 2 : Nat) : Int) < (FAddV3.specExp f a b rm : Int) := by
        rw [hspecInt]
        omega
      exact_mod_cast hInt
    · intro h
      have hInt : ((2 ^ f.eBits - 2 : Nat) : Int) < (FAddV3.specExp f a b rm : Int) := by
        exact_mod_cast h
      rw [hspecInt] at hInt
      omega
  dsimp only [FAddV4.finiteResult, FAddV4.finiteSpec]
  change (if f.eMax < expAdj.toInt then FAddV4.overflowResult f w.sign rm
      else FAddV3.roundPack f rm u) =
    (if FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 then
      FAddV4.overflowResult f (FAddV3.resultSign f a b rm) rm
      else FAddV3.spec f a b rm)
  by_cases hov : f.eMax < expAdj.toInt
  · have hov' : FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 := hoverflow.mp hov
    rw [ite_eq_left hov, ite_eq_left hov', hWsign]
  · have hov' : ¬ FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 := by
      intro h
      exact hov (hoverflow.mpr h)
    have hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2 := by omega
    rw [ite_eq_right hov, ite_eq_right hov']
    have hround : FAddV3.roundPack f rm u = FAddV3.spec f a b rm := by
      have h := FAddV3_correct f hf a b rm TininessMode.before ha hb hno
      have h' := congrArg Prod.fst h
      simpa [FAddV3, u] using h'
    exact hround


theorem FAddV4.far_state_global (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    ∃ U R q : Nat,
      (FAddV3.unrounded f rm a b).sign = FAddV3.resultSign f a b rm ∧
      1 ≤ U ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + (FAddV3.unrounded f rm a b).man.toNat ∧
      (FAddV4.unrounded f rm a b).exp.toInt = (U : Int) + f.eMin ∧
      (FAddV3.unrounded f rm a b).roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      (FAddV3.unrounded f rm a b).stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
  simpa [FAddV3.unrounded, FAddV4.unrounded, FAddV4.farWide, hfar] using
    (FAddV4.far_state_wide f hf a b ha hb hfar rm)

theorem FAddV4.close_top2_state_global (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode)
    (hbit2 : (FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 2) = true) :
    ∃ U R q : Nat,
      (FAddV3.unrounded f rm a b).sign = FAddV3.resultSign f a b rm ∧
      1 ≤ U ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + (FAddV3.unrounded f rm a b).man.toNat ∧
      (FAddV4.unrounded f rm a b).exp.toInt = (U : Int) + f.eMin ∧
      (FAddV3.unrounded f rm a b).roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      (FAddV3.unrounded f rm a b).stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
  have hnotfar : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by omega
  simpa [FAddV3.unrounded, FAddV4.unrounded, hnotfar] using
    (FAddV4.close_top2_state_wide f hf a b ha hb hle rm
      (by simpa using hbit2))

theorem FAddV4.close_top1_state_global (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode)
    (hbit2 : (FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 1) = true) :
    ∃ U R q : Nat,
      (FAddV3.unrounded f rm a b).sign = FAddV3.resultSign f a b rm ∧
      1 ≤ U ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + (FAddV3.unrounded f rm a b).man.toNat ∧
      (FAddV4.unrounded f rm a b).exp.toInt = (U : Int) + f.eMin ∧
      (FAddV3.unrounded f rm a b).roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      (FAddV3.unrounded f rm a b).stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
  have hnotfar : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by omega
  simpa [FAddV3.unrounded, FAddV4.unrounded, hnotfar] using
    (FAddV4.close_top1_state_wide f hf a b ha hb hle rm
      (by simpa using hbit2) (by simpa using hbit1))

theorem FAddV4.close_normal_state_global (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode)
    (hnonzero : (FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 1) = false)
    (hnotsub : FAddV3.closeOutputSubnormal f (FAddV3.sortOperands f a b).expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d)) = false) :
    ∃ U R q : Nat,
      (FAddV3.unrounded f rm a b).sign = FAddV3.resultSign f a b rm ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + (FAddV3.unrounded f rm a b).man.toNat ∧
      (FAddV4.unrounded f rm a b).exp.toInt = (U : Int) + f.eMin ∧
      (FAddV3.unrounded f rm a b).roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      (FAddV3.unrounded f rm a b).stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
  have hnotfar : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by omega
  simpa [FAddV3.unrounded, FAddV4.unrounded, hnotfar] using
    (FAddV4.close_normal_state_wide f hf a b ha hb hle rm
      (by simpa using hnonzero) (by simpa using hbit2)
      (by simpa using hbit1) (by simpa using hnotsub))

theorem FAddV4.close_zero_state_global (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode)
    (hzero : (FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d).toNat = 0) :
    FAddV3.resultMagnitude f a b = 0 ∧
      (FAddV4.unrounded f rm a b).exp.toInt = -(f.bias : Int) ∧
      (FAddV3.unrounded f rm a b).roundBit = false ∧
      (FAddV3.unrounded f rm a b).stickyBit = false := by
  have hnotfar : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by omega
  simpa [FAddV3.unrounded, FAddV4.unrounded, hnotfar] using
    (FAddV4.close_zero_state_wide f hf a b ha hb hle rm (by simpa using hzero))

theorem FAddV4.close_subnormal_state_global (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode)
    (hnonzero : (FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 1) = false)
    (hout : FAddV3.closeOutputSubnormal f (FAddV3.sortOperands f a b).expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d)) = true) :
    FAddV3.resultMagnitude f a b < 2 ^ f.mBits ∧
      (FAddV4.unrounded f rm a b).exp.toInt = -(f.bias : Int) ∧
      (FAddV3.unrounded f rm a b).roundBit = false ∧
      (FAddV3.unrounded f rm a b).stickyBit = false := by
  have hnotfar : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by omega
  simpa [FAddV3.unrounded, FAddV4.unrounded, hnotfar] using
    (FAddV4.close_subnormal_state_wide f hf a b ha hb hle rm
      (by simpa using hnonzero) (by simpa using hbit2)
      (by simpa using hbit1) (by simpa using hout))


theorem FAddV4.finiteResult_eq_of_exact (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hWexp : (FAddV4.unrounded f rm a b).exp.toInt = -(f.bias : Int))
    (hrb : (FAddV3.unrounded f rm a b).roundBit = false)
    (hsb : (FAddV3.unrounded f rm a b).stickyBit = false)
    (hspec0 : FAddV3.specExp f a b rm = 0) :
    FAddV4.finiteResult f rm a b = FAddV4.finiteSpec f a b rm := by
  have hw : 2 ≤ f.eBits := hf.1
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  have hWexp' : w.exp.toInt = -(f.bias : Int) := hWexp
  have hrb' : u.roundBit = false := hrb
  have hsb' : u.stickyBit = false := hsb
  have hcarryF : FAddV4.roundCarry f rm u = false :=
    FAddV4.roundCarry_false f rm u hrb' hsb'
  let expAdj := if FAddV4.roundCarry f rm u then
    w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp
  have hexpAdj : expAdj.toInt = -(f.bias : Int) := by
    dsimp [expAdj]
    simp [hcarryF, hWexp']
  have hnotov : ¬ f.eMax < expAdj.toInt := by
    rw [hexpAdj]
    have hb0 : (0 : Int) ≤ (f.bias : Int) := Int.natCast_nonneg _
    change ¬ (f.bias : Int) < -(f.bias : Int)
    omega
  have hspecNot : ¬ FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 := by
    rw [hspec0]
    omega
  have hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2 := by omega
  have hround : FAddV3.roundPack f rm u = FAddV3.spec f a b rm := by
    have h := FAddV3_correct f hf a b rm TininessMode.before ha hb hno
    have h' := congrArg Prod.fst h
    simpa [FAddV3, u] using h'
  dsimp only [FAddV4.finiteResult, FAddV4.finiteSpec]
  change (if f.eMax < expAdj.toInt then FAddV4.overflowResult f w.sign rm
      else FAddV3.roundPack f rm u) =
    (if FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 then
      FAddV4.overflowResult f (FAddV3.resultSign f a b rm) rm
      else FAddV3.spec f a b rm)
  rw [ite_eq_right hnotov, ite_eq_right hspecNot]
  exact hround


theorem FAddV4.finiteResult_eq_finiteSpec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FAddV4.finiteResult f rm a b = FAddV4.finiteSpec f a b rm := by
  by_cases hfar : 2 ≤ (FAddV3.sortOperands f a b).d
  · obtain ⟨U, R, q, hSign, hU, hV, hR, hq, hWexp, hrb, hsb⟩ :=
      FAddV4.far_state_global f hf a b ha hb hfar rm
    exact FAddV4.finiteResult_eq_of_state f hf a b ha hb rm U R q hV hR hq hWexp hSign hrb hsb
  · have hle : (FAddV3.sortOperands f a b).d ≤ 1 := by omega
    let sumAbs := FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d
    by_cases hzero : sumAbs.toNat = 0
    · obtain ⟨hMag0, hWexp, hrb, hsb⟩ :=
        FAddV4.close_zero_state_global f hf a b ha hb hle rm (by simpa [sumAbs] using hzero)
      have hspec0 : FAddV3.specExp f a b rm = 0 :=
        FAddV3.specExp_eq_zero_of_lt f a b rm (by rw [hMag0]; exact Nat.two_pow_pos f.mBits)
      exact FAddV4.finiteResult_eq_of_exact f hf a b ha hb rm hWexp hrb hsb hspec0
    · by_cases hbit2 : sumAbs.getLsbD (f.mBits + 2) = true
      · obtain ⟨U, R, q, hSign, hU, hV, hR, hq, hWexp, hrb, hsb⟩ :=
          FAddV4.close_top2_state_global f hf a b ha hb hle rm
            (by simpa [sumAbs] using hbit2)
        exact FAddV4.finiteResult_eq_of_state f hf a b ha hb rm U R q hV hR hq hWexp hSign hrb hsb
      · have hbit2f : sumAbs.getLsbD (f.mBits + 2) = false := by
          cases h : sumAbs.getLsbD (f.mBits + 2) <;> simp_all
        by_cases hbit1 : sumAbs.getLsbD (f.mBits + 1) = true
        · obtain ⟨U, R, q, hSign, hU, hV, hR, hq, hWexp, hrb, hsb⟩ :=
            FAddV4.close_top1_state_global f hf a b ha hb hle rm
              (by simpa [sumAbs] using hbit2f) (by simpa [sumAbs] using hbit1)
          exact FAddV4.finiteResult_eq_of_state f hf a b ha hb rm U R q hV hR hq hWexp hSign hrb hsb
        · have hbit1f : sumAbs.getLsbD (f.mBits + 1) = false := by
            cases h : sumAbs.getLsbD (f.mBits + 1) <;> simp_all
          by_cases hout : FAddV3.closeOutputSubnormal f (FAddV3.sortOperands f a b).expY
              (FAddV3.closeLeadingZeros f sumAbs) = true
          · obtain ⟨hVlt, hWexp, hrb, hsb⟩ :=
              FAddV4.close_subnormal_state_global f hf a b ha hb hle rm
                (by simpa [sumAbs] using hzero)
                (by simpa [sumAbs] using hbit2f)
                (by simpa [sumAbs] using hbit1f)
                (by simpa [sumAbs] using hout)
            have hspec0 : FAddV3.specExp f a b rm = 0 :=
              FAddV3.specExp_eq_zero_of_lt f a b rm hVlt
            exact FAddV4.finiteResult_eq_of_exact f hf a b ha hb rm hWexp hrb hsb hspec0
          · have houtf : FAddV3.closeOutputSubnormal f (FAddV3.sortOperands f a b).expY
                (FAddV3.closeLeadingZeros f sumAbs) = false := by
              cases h : FAddV3.closeOutputSubnormal f (FAddV3.sortOperands f a b).expY
                  (FAddV3.closeLeadingZeros f sumAbs) <;> simp_all
            obtain ⟨U, R, q, hSign, hV, hR, hq, hWexp, hrb, hsb⟩ :=
              FAddV4.close_normal_state_global f hf a b ha hb hle rm
                (by simpa [sumAbs] using hzero)
                (by simpa [sumAbs] using hbit2f)
                (by simpa [sumAbs] using hbit1f)
                (by simpa [sumAbs] using houtf)
            exact FAddV4.finiteResult_eq_of_state f hf a b ha hb rm U R q hV hR hq hWexp hSign hrb hsb


theorem FAddV4_correct : FAddV4_correct_statement := by
  unfold FAddV4_correct_statement
  intro f hf a b rm tm
  by_cases hfin : f.isFiniteNonzero a ∧ f.isFiniteNonzero b
  · have h := FAddV4.finiteResult_eq_finiteSpec f hf a b hfin.1 hfin.2 rm
    simp [FAddV4, FAddV4.spec, h]
  · have hsel := FAddV4.select_congr_of_not_finite f a b rm
      (FAddV4.finiteResult f rm a b) (FAddV4.finiteSpec f a b rm) hfin
    simp [FAddV4, FAddV4.spec, hsel]


theorem FAddV4.round_sticky_iff_R (f : Format) (u : FAddV3.Unrounded f)
    (U R : Nat) (hR : R < 2 ^ U)
    (hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R))
    (hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0)) :
    (u.roundBit || u.stickyBit) ↔ R ≠ 0 := by
  by_cases hR0 : R = 0
  · subst R
    have hmod0 : (0 : Nat) % 2 ^ (U - 1) = 0 := Nat.zero_mod _
    simp [hrb, hsb, hmod0]
  · have hpos : 0 < R := Nat.pos_of_ne_zero hR0
    by_cases hhalf : 2 ^ (U - 1) ≤ R
    · have hrbT : u.roundBit = true := by rw [hrb]; simp [hhalf]
      simp [hrbT, hR0]
    · have hrbF : u.roundBit = false := by rw [hrb]; simp [hhalf]
      have hmod : R % 2 ^ (U - 1) ≠ 0 := by
        have hlt : R < 2 ^ (U - 1) := by omega
        rw [Nat.mod_eq_of_lt hlt]
        exact hR0
      have hsbT : u.stickyBit = true := by rw [hsb]; simp [hmod]
      simp [hrbF, hsbT, hR0]

theorem FAddV4.overflow_iff_of_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f)
    (U R q : Nat)
    (hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R)
    (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + u.man.toNat)
    (hWexp : w.exp.toInt = (U : Int) + f.eMin)
    (hSign : u.sign = FAddV3.resultSign f a b rm)
    (hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R))
    (hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0)) :
    f.eMax < (if FAddV4.roundCarry f rm u then
        w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp).toInt ↔
      FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hw4 : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) hw
    simpa using h
  let carry := FAddV4.roundCarry f rm u
  let expAdj := if carry then w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp
  change f.eMax < expAdj.toInt ↔ FAddV3.specExp f a b rm > 2 ^ f.eBits - 2
  have hcarry := FAddV4.roundCarry_iff f hf u rm U R q hR hq hrb hsb
  have hspecE := FAddV4.specExp_eq_of_state f a b rm u U R q hV hR hq hSign
  have hcarrySpec : FAddV3.specExp f a b rm =
      U + 1 + (if carry then 1 else 0) := by
    rw [hspecE]
    by_cases hc : q + FAddV3.roundIncrement rm u.sign q R U = 2 ^ (f.mBits + 1)
    · have hct : carry = true := hcarry.mpr hc
      simp [hc, hct]
    · have hcf : carry = false := by
        cases h : carry
        · rfl
        · exfalso
          exact hc (hcarry.mp h)
      simp [hc, hcf]
  have hVmax := FAddV4.resultMagnitude_lt f hf a b ha hb
  have hUle : U ≤ 2 ^ f.eBits - 2 := by
    by_cases hle : U ≤ 2 ^ f.eBits - 2
    · exact hle
    · exfalso
      have hUge : 2 ^ f.eBits - 1 ≤ U := by omega
      have hqlo : 2 ^ f.mBits ≤ q := by rw [hq]; omega
      have hVbig : 2 ^ (f.mBits + 2 ^ f.eBits - 1) ≤ FAddV3.resultMagnitude f a b := by
        rw [hV]
        have h1 : 2 ^ f.mBits * 2 ^ (2 ^ f.eBits - 1) ≤ q * 2 ^ U := by
          have hml : 2 ^ f.mBits * 2 ^ (2 ^ f.eBits - 1) ≤ q * 2 ^ (2 ^ f.eBits - 1) :=
            Nat.mul_le_mul_right _ hqlo
          have hpow : 2 ^ (2 ^ f.eBits - 1) ≤ 2 ^ U :=
            Nat.pow_le_pow_right (by omega : 0 < 2) hUge
          have hmr : q * 2 ^ (2 ^ f.eBits - 1) ≤ q * 2 ^ U :=
            Nat.mul_le_mul_left _ hpow
          exact Nat.le_trans hml hmr
        have hexp : f.mBits + 2 ^ f.eBits - 1 = f.mBits + (2 ^ f.eBits - 1) := by omega
        rw [hexp, Nat.pow_add]
        omega
      omega
  have hspan := FAddV3.eMax_eq_eMin_add f hf
  have hWle : w.exp.toInt ≤ f.eMax + 1 := by
    rw [hWexp]
    have hUleInt : (U : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by exact_mod_cast hUle
    omega
  have hWlo : f.eMin ≤ w.exp.toInt := by
    rw [hWexp]
    have hU0 : (0 : Int) ≤ (U : Int) := Int.natCast_nonneg U
    omega
  have hexpAdj : expAdj.toInt = (U : Int) + f.eMin + (if carry then 1 else 0) := by
    dsimp [expAdj]
    by_cases hc : carry
    · simp only [hc, ite_true]
      rw [FAddV4.wideAddOne_toInt_of_range f hf w.exp hWlo hWle, hWexp]
    · have hcf : carry = false := by
        cases h : carry
        · rfl
        · exact absurd h hc
      simp [hcf, hWexp]
  have hspecInt : (FAddV3.specExp f a b rm : Int) =
      (U : Int) + 1 + (if carry then 1 else 0) := by
    rw [hcarrySpec]
    by_cases hc : carry <;> simp [hc]
  rw [hexpAdj]
  constructor
  · intro h
    have hInt : ((2 ^ f.eBits - 2 : Nat) : Int) < (FAddV3.specExp f a b rm : Int) := by
      rw [hspecInt]
      omega
    exact_mod_cast hInt
  · intro h
    have hInt : ((2 ^ f.eBits - 2 : Nat) : Int) < (FAddV3.specExp f a b rm : Int) := by
      exact_mod_cast h
    rw [hspecInt] at hInt
    omega

end Fpu
