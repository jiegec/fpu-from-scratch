import Fpu.FAdd.Spec.FAddV6Spec
import Fpu.FormatPackLemmas
import Fpu.FAdd.Proof.FAddV5Proof
import Fpu.BasicLemmas

/-!
# FAddV6 correctness proof

FAddV6 computes the same IEEE-754 result and flags as the V5 specification.
The proof relates its far and close paths to the shared V3/V4 unrounded
states, then applies the V5 flag theorems.
-/

namespace Fpu

theorem FAddV6.step1_signX (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).signX = (FAddV3.sortOperands f a b).signX := rfl

theorem FAddV6.step1_subtract (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).subtract = (FAddV3.sortOperands f a b).subtract := rfl

theorem FAddV6.step1_expX (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).expXActual = (FAddV3.sortOperands f a b).expX := rfl

theorem FAddV6.step1_expY (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).expYActual = (FAddV3.sortOperands f a b).expY := rfl

theorem FAddV6.step1_manX (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).manXActual = (FAddV3.sortOperands f a b).manX := rfl

theorem FAddV6.step1_manY (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).manYActual = (FAddV3.sortOperands f a b).manY := rfl

theorem FAddV6.step1_expDiff_toNat (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).expDiff.toNat = (FAddV3.sortOperands f a b).d := rfl

theorem FAddV3.expActualOf_eq_of_isSubnormal (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) (h : FAddV3.isSubnormalField f e m = true) :
    FAddV3.expActualOf f e m = BitVec.ofInt f.eBits f.eMin := by
  unfold FAddV3.expActualOf
  simp [h]

theorem FAddV6.bothSubnormal_false_of_two_le_d (f : Format) (a b : BitVec f.width)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) :
    ((FAddV6.step1 f a b).isSubnormalA && (FAddV6.step1 f a b).isSubnormalB) = false := by
  let s := FAddV6.step1 f a b
  change (s.isSubnormalA && s.isSubnormalB) = false
  by_cases hboth : (s.isSubnormalA && s.isSubnormalB) = true
  · have ha : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
      simpa [s, FAddV6.step1] using (Bool.and_eq_true_iff.mp hboth).1
    have hb : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true := by
      simpa [s, FAddV6.step1] using (Bool.and_eq_true_iff.mp hboth).2
    have hx : s.expXActual = s.expYActual := by
      dsimp [s, FAddV6.step1]
      split <;> simp [FAddV3.expActualOf, ha, hb]
    have hdiff : s.expDiff = s.expXActual - s.expYActual := rfl
    have hzero : s.expDiff.toNat = 0 := by
      rw [hdiff, hx]
      simp
    have hd : (FAddV3.sortOperands f a b).d = 0 := by
      rw [← FAddV6.step1_expDiff_toNat f a b]
      exact hzero
    omega
  · cases h : s.isSubnormalA && s.isSubnormalB <;> simp_all

theorem FAddV6.farManYSigned_eq (f : Format) (a b : BitVec f.width) :
    FAddV6.farManYSigned f (FAddV6.step1 f a b) =
      FAddV3.manYSigned f (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract := by
  simp [FAddV6.farManYSigned, FAddV3.manYSigned, FAddV6.step1_manY,
    FAddV6.step1_subtract]
  rfl

theorem FAddV6.farManYAfterShift_eq (f : Format) (a b : BitVec f.width) :
    FAddV6.farManYAfterShift f (FAddV6.step1 f a b) =
      FAddV3.manYAfterShift f (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d := by
  simp [FAddV6.farManYAfterShift, FAddV6.step1_manY, FAddV6.step1_subtract,
    FAddV6.step1_expDiff_toNat]

theorem FAddV6.farGuardBit_eq (f : Format) (a b : BitVec f.width) :
    FAddV6.farGuardBit f (FAddV6.step1 f a b) =
      FAddV3.farGuardBit f
        (FAddV3.manYSigned f (FAddV3.sortOperands f a b).manY
          (FAddV3.sortOperands f a b).subtract)
        (FAddV3.sortOperands f a b).d := by
  simp [FAddV6.farGuardBit, FAddV6.farManYSigned_eq, FAddV6.step1_expDiff_toNat]

theorem FAddV6.farRoundBit_eq (f : Format) (a b : BitVec f.width) :
    FAddV6.farRoundBit f (FAddV6.step1 f a b) =
      FAddV3.farRoundBit f
        (FAddV3.manYSigned f (FAddV3.sortOperands f a b).manY
          (FAddV3.sortOperands f a b).subtract)
        (FAddV3.sortOperands f a b).d := by
  simp [FAddV6.farRoundBit, FAddV6.farManYSigned_eq, FAddV6.step1_expDiff_toNat]

theorem FAddV6.farStickyBit_eq (f : Format) (a b : BitVec f.width) :
    FAddV6.farStickyBit f (FAddV6.step1 f a b) =
      FAddV3.farStickyBit f
        (FAddV3.manYSigned f (FAddV3.sortOperands f a b).manY
          (FAddV3.sortOperands f a b).subtract)
        (FAddV3.sortOperands f a b).d := by
  simp [FAddV6.farStickyBit, FAddV6.farManYSigned_eq, FAddV6.step1_expDiff_toNat]

theorem FAddV6.farSum_eq (f : Format) (a b : BitVec f.width) :
    FAddV6.farSum f (FAddV6.step1 f a b) =
      FAddV3.farSum f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d := by
  simp [FAddV6.farSum, FAddV6.farManXSigned, FAddV6.farManYAfterShift,
    FAddV3.farSum, FAddV6.step1_manX, FAddV6.step1_manY,
    FAddV6.step1_subtract, FAddV6.step1_expDiff_toNat]

theorem FAddV6.farNormResMan_eq (f : Format) (a b : BitVec f.width) :
    FAddV6.farNormResMan f (FAddV6.step1 f a b) =
      (FAddV3.far f (FAddV3.sortOperands f a b).signX
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).expX
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).d).man := by
  unfold FAddV6.farNormResMan FAddV3.far
  rw [FAddV6.farSum_eq, FAddV6.farGuardBit_eq]
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem FAddV6.farNormRound_eq (f : Format) (a b : BitVec f.width) :
    FAddV6.farNormRound f (FAddV6.step1 f a b) =
      (FAddV3.far f (FAddV3.sortOperands f a b).signX
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).expX
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).d).roundBit := by
  unfold FAddV6.farNormRound FAddV3.far
  rw [FAddV6.farSum_eq, FAddV6.farGuardBit_eq, FAddV6.farRoundBit_eq]
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem FAddV6.farNormSticky_eq (f : Format) (a b : BitVec f.width) :
    FAddV6.farNormSticky f (FAddV6.step1 f a b) =
      (FAddV3.far f (FAddV3.sortOperands f a b).signX
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).expX
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).d).stickyBit := by
  unfold FAddV6.farNormSticky FAddV3.far
  rw [FAddV6.farSum_eq, FAddV6.farGuardBit_eq, FAddV6.farRoundBit_eq,
    FAddV6.farStickyBit_eq]
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem FAddV6.wideExp_sub_one_eq (f : Format) (hf : f.Valid)
    (x : BitVec f.eBits) (hlo : f.eMin + 1 ≤ x.toInt)
    (hhi : x.toInt ≤ f.eMax) :
    BitVec.signExtend (f.eBits + 1) (x - BitVec.ofNat f.eBits 1) =
      FAddV4.wideExp f x - BitVec.ofNat (f.eBits + 1) 1 := by
  apply BitVec.toInt_inj.mp
  have hl : (BitVec.signExtend (f.eBits + 1)
      (x - BitVec.ofNat f.eBits 1)).toInt = x.toInt - 1 := by
    change (FAddV4.wideExp f (x - BitVec.ofNat f.eBits 1)).toInt = x.toInt - 1
    rw [FAddV4.wideExp_toInt f hf,
      FAddV3.actualExp_sub_one_toInt f hf x hlo hhi]
  have hr : (FAddV4.wideExp f x - BitVec.ofNat (f.eBits + 1) 1).toInt =
      x.toInt - 1 := by
    have h := FAddV4.wideExp_sub_one_toInt f hf x hlo hhi
    simpa using h
  exact hl.trans hr.symm

theorem FAddV6.farNormResExp_eq_farWide (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) :
    FAddV6.farNormResExp f (FAddV6.step1 f a b) =
      (FAddV4.farWide f (FAddV3.sortOperands f a b).signX
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).expX
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).d).exp := by
  unfold FAddV6.farNormResExp FAddV4.farWide
  rw [FAddV6.farSum_eq, FAddV6.step1_expX]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · have hlo : f.eMin + 1 ≤ (FAddV3.sortOperands f a b).expX.toInt := by
        have h := FAddV3.sortOperands_far_expX_ge_eMin_two f hf a b ha hb hfar
        omega
      have hhi : (FAddV3.sortOperands f a b).expX.toInt ≤ f.eMax :=
        FAddV3.sortOperands_expX_le_eMax f hf a b ha hb
      rw [FAddV6.wideExp_sub_one_eq f hf (FAddV3.sortOperands f a b).expX hlo hhi]

/-- For a far-path input, the V6 far pre-rounding state is exactly the V3/V4
far state. -/
theorem FAddV6.step2Far_state_of_far (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let u := FAddV3.unrounded f rm a b
    let w := FAddV4.unrounded f rm a b
    (FAddV6.step2Far f s rm).resSign = u.sign ∧
      (FAddV6.step2Far f s rm).resExp = w.exp ∧
      (FAddV6.step2Far f s rm).resMan = u.man ∧
      (FAddV6.step2Far f s rm).roundBitAfterShift = u.roundBit ∧
      (FAddV6.step2Far f s rm).stickyBitAfterShift = u.stickyBit := by
  intro s u w
  dsimp only [s, u, w]
  have hboth : FAddV6.farBothSubnormal f (FAddV6.step1 f a b) = false := by
    simpa [FAddV6.farBothSubnormal] using
      FAddV6.bothSubnormal_false_of_two_le_d f a b hfar
  have hu : FAddV3.unrounded f rm a b =
      FAddV3.far f (FAddV3.sortOperands f a b).signX
        (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).expX (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).d := by
    simp [FAddV3.unrounded, hfar]
  have hw : FAddV4.unrounded f rm a b =
      FAddV4.farWide f (FAddV3.sortOperands f a b).signX
        (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).expX (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).d := by
    simp [FAddV4.unrounded, hfar]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [FAddV6.step2Far, FAddV6.farResSign, FAddV6.step1_signX,
      hu, FAddV3.far]
  · have hExp : (FAddV6.step2Far f (FAddV6.step1 f a b) rm).resExp =
        FAddV6.farNormResExp f (FAddV6.step1 f a b) := by
      simp [FAddV6.step2Far, FAddV6.farResExp, hboth]
    rw [hExp, FAddV6.farNormResExp_eq_farWide f hf a b ha hb hfar, hw]
  · have hMan : (FAddV6.step2Far f (FAddV6.step1 f a b) rm).resMan =
        FAddV6.farNormResMan f (FAddV6.step1 f a b) := by
      simp [FAddV6.step2Far, FAddV6.farResMan, hboth]
    rw [hMan, FAddV6.farNormResMan_eq, hu]
  · have hRound : (FAddV6.step2Far f (FAddV6.step1 f a b) rm).roundBitAfterShift =
        FAddV6.farNormRound f (FAddV6.step1 f a b) := by
      simp [FAddV6.step2Far, FAddV6.farRoundBitAfterShift, hboth]
    rw [hRound, FAddV6.farNormRound_eq, hu]
  · have hSticky : (FAddV6.step2Far f (FAddV6.step1 f a b) rm).stickyBitAfterShift =
        FAddV6.farNormSticky f (FAddV6.step1 f a b) := by
      simp [FAddV6.step2Far, FAddV6.farStickyBitAfterShift, hboth]
    rw [hSticky, FAddV6.farNormSticky_eq, hu]

/-- Far-path field equalities for a far-path input, in the named-wire form. -/
theorem FAddV6.far_fields_of_far (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let u := FAddV3.unrounded f rm a b
    let w := FAddV4.unrounded f rm a b
    FAddV6.farResSign f s = u.sign ∧
      FAddV6.farResExp f s = w.exp ∧
      FAddV6.farResMan f s = u.man ∧
      FAddV6.farRoundBitAfterShift f s = u.roundBit ∧
      FAddV6.farStickyBitAfterShift f s = u.stickyBit := by
  intro s u w
  dsimp only [s, u, w]
  have hboth : FAddV6.farBothSubnormal f (FAddV6.step1 f a b) = false := by
    simpa [FAddV6.farBothSubnormal] using
      FAddV6.bothSubnormal_false_of_two_le_d f a b hfar
  have hu : FAddV3.unrounded f rm a b =
      FAddV3.far f (FAddV3.sortOperands f a b).signX
        (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).expX (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).d := by
    simp [FAddV3.unrounded, hfar]
  have hw : FAddV4.unrounded f rm a b =
      FAddV4.farWide f (FAddV3.sortOperands f a b).signX
        (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).expX (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).d := by
    simp [FAddV4.unrounded, hfar]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [FAddV6.farResSign, FAddV6.step1_signX, hu, FAddV3.far]
  · have hExp : FAddV6.farResExp f (FAddV6.step1 f a b) =
        FAddV6.farNormResExp f (FAddV6.step1 f a b) := by
      simp [FAddV6.farResExp, hboth]
    rw [hExp, FAddV6.farNormResExp_eq_farWide f hf a b ha hb hfar, hw]
  · have hMan : FAddV6.farResMan f (FAddV6.step1 f a b) =
        FAddV6.farNormResMan f (FAddV6.step1 f a b) := by
      simp [FAddV6.farResMan, hboth]
    rw [hMan, FAddV6.farNormResMan_eq, hu]
  · have hRound : FAddV6.farRoundBitAfterShift f (FAddV6.step1 f a b) =
        FAddV6.farNormRound f (FAddV6.step1 f a b) := by
      simp [FAddV6.farRoundBitAfterShift, hboth]
    rw [hRound, FAddV6.farNormRound_eq, hu]
  · have hSticky : FAddV6.farStickyBitAfterShift f (FAddV6.step1 f a b) =
        FAddV6.farNormSticky f (FAddV6.step1 f a b) := by
      simp [FAddV6.farStickyBitAfterShift, hboth]
    rw [hSticky, FAddV6.farNormSticky_eq, hu]

/-- Sign-extending by one bit and adding one preserves the signed value plus
one (the extra bit leaves enough headroom). -/
theorem FAddV6.toInt_signExtend_add_one {w : Nat} (hw : 1 ≤ w) (x : BitVec w) :
    (BitVec.signExtend (w + 1) x + BitVec.ofNat (w + 1) 1).toInt = x.toInt + 1 := by
  have hse : (BitVec.signExtend (w + 1) x).toInt = x.toInt :=
    toInt_signExtend_of_le hw (by omega) x
  have hof : (BitVec.ofNat (w + 1) 1).toInt = 1 :=
    FAddV4.ofNat_one_toInt (w + 1) (by omega)
  rw [BitVec.toInt_add, hse, hof]
  have hpow : (2 : Int) ^ (w + 1) = 2 * (2 : Int) ^ w := by
    rw [Int.pow_succ, Int.mul_comm]
  have hpoww : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    have h := pow_two_eq_two_mul_pred w hw
    exact_mod_cast h
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (w + 1))
  · rw [Int.natCast_pow]
    change -((2 : Int) ^ (w + 1)) ≤ (x.toInt + 1) * 2
    rw [hpow, hpoww]
    have hle := x.le_toInt
    have hcpos : (0 : Int) < (2 : Int) ^ (w - 1) := by
      exact_mod_cast Nat.two_pow_pos (w - 1)
    omega
  · rw [Int.natCast_pow]
    change (x.toInt + 1) * 2 < ((2 : Int) ^ (w + 1))
    rw [hpow, hpoww]
    have hlt := x.toInt_lt
    have hcpos : (0 : Int) < (2 : Int) ^ (w - 1) := by
      exact_mod_cast Nat.two_pow_pos (w - 1)
    omega

theorem FAddV6.farIncrement_eq_of_far (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    FAddV6.farIncrement f (FAddV6.step1 f a b) rm =
      FAddV4.roundIncrement f rm (FAddV3.unrounded f rm a b) := by
  have hfields := FAddV6.far_fields_of_far f hf a b ha hb hfar rm
  dsimp only at hfields
  obtain ⟨hSign, hExp, hMan, hRound, hSticky⟩ := hfields
  simp [FAddV6.farIncrement, FAddV4.roundIncrement, hSign, hMan, hRound, hSticky]

theorem FAddV6.farCarry_eq_of_far (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    FAddV6.farCarryAfterPlus f (FAddV6.step1 f a b) rm =
      FAddV4.roundCarry f rm (FAddV3.unrounded f rm a b) := by
  have hfields := FAddV6.far_fields_of_far f hf a b ha hb hfar rm
  dsimp only at hfields
  obtain ⟨hSign, hExp, hMan, hRound, hSticky⟩ := hfields
  have hinc := FAddV6.farIncrement_eq_of_far f hf a b ha hb hfar rm
  simp [FAddV6.farCarryAfterPlus, FAddV6.farResManAfterPlus,
    FAddV4.roundCarry, hMan, hinc]

theorem FAddV6.farResManFinal_eq_of_far (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    FAddV6.farResManFinal f (FAddV6.step1 f a b) rm =
      if FAddV4.roundCarry f rm (FAddV3.unrounded f rm a b) then
        BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) (FAddV3.unrounded f rm a b).man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm (FAddV3.unrounded f rm a b) then 1 else 0)).extractLsb' 0 f.mBits := by
  have hfields := FAddV6.far_fields_of_far f hf a b ha hb hfar rm
  dsimp only at hfields
  obtain ⟨hSign, hExp, hMan, hRound, hSticky⟩ := hfields
  have hinc := FAddV6.farIncrement_eq_of_far f hf a b ha hb hfar rm
  have hcarry := FAddV6.farCarry_eq_of_far f hf a b ha hb hfar rm
  simp [FAddV6.farResManFinal, FAddV6.farResManAfterPlus, hMan, hinc, hcarry]

theorem FAddV6.farExpAdj_toInt_eq_of_far (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    (FAddV6.farExpAdj f (FAddV6.step1 f a b) rm).toInt =
      (FAddV4.unrounded f rm a b).exp.toInt +
        (if FAddV4.roundCarry f rm (FAddV3.unrounded f rm a b) then 1 else 0) := by
  have hfields := FAddV6.far_fields_of_far f hf a b ha hb hfar rm
  dsimp only at hfields
  obtain ⟨hSign, hExp, hMan, hRound, hSticky⟩ := hfields
  have hcarry := FAddV6.farCarry_eq_of_far f hf a b ha hb hfar rm
  by_cases hc : FAddV4.roundCarry f rm (FAddV3.unrounded f rm a b) = true
  · have hcs : FAddV6.farCarryAfterPlus f (FAddV6.step1 f a b) rm = true := by
      rw [hcarry, hc]
    simp only [FAddV6.farExpAdj, hExp, hcs, ite_true]
    rw [FAddV6.toInt_signExtend_add_one (w := f.eBits + 1) (by omega)]
    simp [hc]
  · have hcf : FAddV4.roundCarry f rm (FAddV3.unrounded f rm a b) = false := by
      cases h : FAddV4.roundCarry f rm (FAddV3.unrounded f rm a b) <;> simp_all
    have hcs : FAddV6.farCarryAfterPlus f (FAddV6.step1 f a b) rm = false := by
      rw [hcarry, hcf]
    simp only [FAddV6.farExpAdj, hExp, hcs, Bool.false_eq_true, ite_false]
    rw [toInt_signExtend_of_le (w := f.eBits + 1) (v := f.eBits + 2)
      (by omega) (by omega) ((FAddV4.unrounded f rm a b).exp)]
    simp [hcf]

theorem FAddV6.isInf_false_of_finiteNonzero (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) : f.isInf x = false := by
  unfold Format.isInf
  have hne : (f.expField x).toNat ≠ 2 ^ f.eBits - 1 := hx.1
  simp [hne]

theorem FAddV6.isSNaN_false_of_finiteNonzero (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) : f.isSNaN x = false := by
  unfold Format.isSNaN Format.isNaN
  have hne : (f.expField x).toNat ≠ 2 ^ f.eBits - 1 := hx.1
  simp [hne]

theorem FAddV6.roundPack_manField_eq (f : Format) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) :
    f.manField (FAddV3.roundPack f rm u) =
      if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits := by
  unfold FAddV3.roundPack FAddV4.roundCarry FAddV4.roundIncrement
  rw [Fpu.Pack.manField_pack_eq]

theorem FAddV6.specExp_eq_of_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) (U R q : Nat)
    (hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R)
    (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + u.man.toNat)
    (hSign : u.sign = FAddV3.resultSign f a b rm)
    (hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R))
    (hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0)) :
    FAddV3.specExp f a b rm =
      U + 1 + (if FAddV4.roundCarry f rm u then 1 else 0) := by
  have hspecE := FAddV4.specExp_eq_of_state f a b rm u U R q hV hR hq hSign
  have hcarry := FAddV4.roundCarry_iff f hf u rm U R q hR hq hrb hsb
  rw [hspecE]
  by_cases hc : q + FAddV3.roundIncrement rm u.sign q R U = 2 ^ (f.mBits + 1)
  · have hct : FAddV4.roundCarry f rm u = true := hcarry.mpr hc
    simp [hc, hct]
  · have hcf : FAddV4.roundCarry f rm u = false := by
      cases h : FAddV4.roundCarry f rm u
      · rfl
      · exfalso
        exact hc (hcarry.mp h)
    simp [hc, hcf]

theorem FAddV6.finiteFlags_eq_specFlags_of_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f)
    (U R q : Nat) (st : FAddV6.Step3 f)
    (hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R)
    (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + u.man.toNat)
    (hWexp : w.exp.toInt = (U : Int) + f.eMin)
    (hSign : u.sign = FAddV3.resultSign f a b rm)
    (hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R))
    (hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0))
    (hRoundSt : st.roundBitAfterShift = u.roundBit)
    (hStickySt : st.stickyBitAfterShift = u.stickyBit)
    (hOverflowEq : FAddV6.finiteOverflow f st =
      FAddV5.finiteOverflow f rm u w) :
    FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  have hrel := FAddV5.finite_flags_of_state f hf a b ha hb rm u w U R q
    hV hR hq hWexp hSign hrb hsb
  have hfinA : f.isFiniteNonzeroB a = true :=
    (Format.isFiniteNonzeroB_eq_true_iff f a).mpr ha
  have hfinB : f.isFiniteNonzeroB b = true :=
    (Format.isFiniteNonzeroB_eq_true_iff f b).mpr hb
  have hSnA := FAddV6.isSNaN_false_of_finiteNonzero f a ha
  have hSnB := FAddV6.isSNaN_false_of_finiteNonzero f b hb
  have hInfA := FAddV6.isInf_false_of_finiteNonzero f a ha
  have hInfB := FAddV6.isInf_false_of_finiteNonzero f b hb
  have hOverflowSpec : FAddV6.finiteOverflow f st =
      decide (FAddV3.specExp f a b rm > 2 ^ f.eBits - 2) := by
    rw [hOverflowEq, hrel.1]
  have hRoundSpec : (st.roundBitAfterShift || st.stickyBitAfterShift) =
      decide (FAddV3.specR f a b ≠ 0) := by
    rw [hRoundSt, hStickySt, hrel.2]
  unfold FAddV6.finiteFlags FAddV5.specFlags
  simp [hfinA, hfinB, hSnA, hSnB, hInfA, hInfB, hOverflowSpec, hRoundSpec]

theorem FAddV6.finiteExp_eq_specExp_of_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f)
    (U R q : Nat) (st : FAddV6.Step3 f)
    (hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R)
    (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + u.man.toNat)
    (hWexp : w.exp.toInt = (U : Int) + f.eMin)
    (hSign : u.sign = FAddV3.resultSign f a b rm)
    (hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R))
    (hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0))
    (hExpAdj : st.expAdj.toInt =
      w.exp.toInt + (if FAddV4.roundCarry f rm u then 1 else 0))
    (hNoOverflow : FAddV6.finiteOverflow f st = false)
    (hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2) :
    FAddV6.finiteExp f st rm =
      BitVec.ofNat f.eBits (FAddV3.specExp f a b rm) := by
  have hw : 2 ≤ f.eBits := hf.1
  have hm : 1 ≤ f.mBits := hf.2
  have hspecE := FAddV6.specExp_eq_of_state f hf a b rm u U R q hV hR hq hSign hrb hsb
  let W := U + (if FAddV4.roundCarry f rm u then 1 else 0)
  have hspecW : FAddV3.specExp f a b rm = W + 1 := by
    dsimp [W]
    rw [hspecE]
    omega
  have hWle : W + 1 ≤ 2 ^ f.eBits - 2 := by
    rw [← hspecW]
    exact hno
  have hExpAdjInt : st.expAdj.toInt =
      (U : Int) + f.eMin + (if FAddV4.roundCarry f rm u then 1 else 0) := by
    rw [hExpAdj, hWexp]
  have hspecInt : (FAddV3.specExp f a b rm : Int) =
      (U : Int) + 1 + (if FAddV4.roundCarry f rm u then 1 else 0) := by
    by_cases hc : FAddV4.roundCarry f rm u
    · have h := hspecE
      simp [hc] at h
      have hI : (FAddV3.specExp f a b rm : Int) = (U : Int) + 2 := by
        exact_mod_cast h
      rw [hI]
      simp [hc] <;> omega
    · have h := hspecE
      simp [hc] at h
      have hI : (FAddV3.specExp f a b rm : Int) = (U : Int) + 1 := by
        exact_mod_cast h
      rw [hI]
      simp [hc] <;> omega
  have hExpAdjSpec : st.expAdj.toInt =
      (FAddV3.specExp f a b rm : Int) - 1 + f.eMin := by
    rw [hExpAdjInt]
    omega
  have hnoInt : (FAddV3.specExp f a b rm : Int) ≤
      ((2 ^ f.eBits - 2 : Nat) : Int) := by
    exact_mod_cast hno
  have hPcast : ((2 ^ f.eBits : Nat) : Int) =
      2 * ((2 ^ (f.eBits - 1) : Nat) : Int) := by
    have h := pow_two_eq_two_mul_pred f.eBits (by omega : 1 ≤ f.eBits)
    exact_mod_cast h
  have hsubcast : ((2 ^ f.eBits - 2 : Nat) : Int) =
      ((2 ^ f.eBits : Nat) : Int) - 2 := by
    have h2le : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hf.1
    rw [Int.natCast_sub h2le]
    simp
  have hbI : (f.bias : Int) =
      ((2 ^ (f.eBits - 1) : Nat) : Int) - 1 := by
    have hbprod : f.bias = 2 ^ (f.eBits - 1) - 1 := rfl
    rw [hbprod]
    have h1le : 1 ≤ 2 ^ (f.eBits - 1) := Nat.two_pow_pos _
    rw [Int.natCast_sub h1le]
    simp
  have hemin : f.eMin = 1 - (f.bias : Int) := rfl
  have hspecPos : (1 : Int) ≤ (FAddV3.specExp f a b rm : Int) := by
    have h : 1 ≤ FAddV3.specExp f a b rm := by
      rw [hspecE]
      omega
    exact_mod_cast h
  have hspecLe : (FAddV3.specExp f a b rm : Int) ≤
      2 * ((2 ^ (f.eBits - 1) : Nat) : Int) - 2 := by
    have h := hnoInt
    rw [hsubcast, hPcast] at h
    exact h
  have hxBoundsLo : -((2 ^ (f.eBits - 1) : Nat) : Int) ≤ st.expAdj.toInt := by
    rw [hExpAdjSpec, hemin, hbI]
    omega
  have hxBoundsHi : st.expAdj.toInt < ((2 ^ (f.eBits - 1) : Nat) : Int) := by
    rw [hExpAdjSpec, hemin, hbI]
    omega
  let x := st.expAdj.extractLsb' 0 f.eBits
  have hxToInt : x.toInt = st.expAdj.toInt := by
    dsimp [x]
    rw [Fpu.Pack.extractLsb'_zero_eq_setWidth]
    exact toInt_setWidth_eq (v := f.eBits) (by omega) (by omega)
      st.expAdj hxBoundsLo hxBoundsHi
  have hxExp : x.toInt = (W : Int) + f.eMin := by
    rw [hxToInt, hExpAdjInt]
    dsimp [W]
    by_cases hc : FAddV4.roundCarry f rm u <;> simp [hc] <;> omega
  have hfield := FAddV3.expField_of_unbiased f hf x W hxExp hWle
  have hfiniteExp : FAddV6.finiteExp f st rm =
      x + BitVec.ofNat f.eBits f.bias := by
    unfold FAddV6.finiteExp
    simp [hNoOverflow, x]
  rw [hfiniteExp]
  apply BitVec.toNat_inj.mp
  rw [hfield, hspecW, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by omega)).symm


theorem FAddV6.finiteMan_eq_specMant_of_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (u : FAddV3.Unrounded f) (st : FAddV6.Step3 f)
    (hU : u = FAddV3.unrounded f rm a b)
    (hManSt : st.resManFinal =
      if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits)
    (hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2) :
    st.resManFinal = BitVec.ofNat f.mBits (FAddV3.specMant f a b rm) := by
  have hroundPack : FAddV3.roundPack f rm (FAddV3.unrounded f rm a b) =
      FAddV3.spec f a b rm := by
    have h := FAddV3_correct f hf a b rm TininessMode.before ha hb hno
    simpa [FAddV3] using congrArg Prod.fst h
  have hman : f.manField (FAddV3.roundPack f rm (FAddV3.unrounded f rm a b)) =
      f.manField (FAddV3.spec f a b rm) := by
    rw [hroundPack]
  rw [FAddV6.roundPack_manField_eq] at hman
  rw [← hU] at hman
  dsimp [FAddV3.spec] at hman
  rw [Fpu.Pack.manField_pack_eq] at hman
  rw [hManSt]
  exact hman

theorem FAddV6.finiteRes_of_overflow_eq_overflowResult (f : Format)
    (st : FAddV6.Step3 f) (rm : RoundingMode) (sign : Bool)
    (hov : FAddV6.finiteOverflow f st = true)
    (hsign : st.resSign = sign) :
    FAddV6.finiteRes f st rm = FAddV4.overflowResult f sign rm := by
  cases rm <;> cases sign <;>
    simp [FAddV6.finiteRes, FAddV6.finiteExp, FAddV6.finiteMan,
      FAddV6.overflowExp, FAddV6.overflowMan, FAddV4.overflowResult,
      FAddV4.inf, FAddV4.maxFinite, hov, hsign]

theorem FAddV6.finiteResult_eq_overflowResult_of_overflow (f : Format)
    (a b : BitVec f.width) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f)
    (hU : u = FAddV3.unrounded f rm a b)
    (hW : w = FAddV4.unrounded f rm a b)
    (hov : FAddV5.finiteOverflow f rm u w = true) :
    FAddV4.finiteResult f rm a b = FAddV4.overflowResult f w.sign rm := by
  have hcond : f.eMax < (if FAddV4.roundCarry f rm u then
      w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp).toInt := by
    unfold FAddV5.finiteOverflow at hov
    exact of_decide_eq_true hov
  rw [hU, hW] at hcond
  unfold FAddV4.finiteResult
  simp [hcond]
  rw [← hW]

theorem FAddV6.finiteResult_eq_roundPack_of_no_overflow (f : Format)
    (a b : BitVec f.width) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f)
    (hU : u = FAddV3.unrounded f rm a b)
    (hW : w = FAddV4.unrounded f rm a b)
    (hnot : FAddV5.finiteOverflow f rm u w = false) :
    FAddV4.finiteResult f rm a b = FAddV3.roundPack f rm u := by
  have hcond : ¬ f.eMax < (if FAddV4.roundCarry f rm u then
      w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp).toInt := by
    unfold FAddV5.finiteOverflow at hnot
    exact of_decide_eq_false hnot
  rw [hU, hW] at hcond
  unfold FAddV4.finiteResult
  simp [hcond]
  rw [← hU]

theorem FAddV6.finite_correct_of_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f)
    (U R q : Nat) (st : FAddV6.Step3 f)
    (hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R)
    (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + u.man.toNat)
    (hWexp : w.exp.toInt = (U : Int) + f.eMin)
    (hSign : u.sign = FAddV3.resultSign f a b rm)
    (hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R))
    (hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0))
    (hU : u = FAddV3.unrounded f rm a b)
    (hW : w = FAddV4.unrounded f rm a b)
    (hSignSt : st.resSign = u.sign)
    (hRoundSt : st.roundBitAfterShift = u.roundBit)
    (hStickySt : st.stickyBitAfterShift = u.stickyBit)
    (hOverflowEq : FAddV6.finiteOverflow f st =
      FAddV5.finiteOverflow f rm u w)
    (hExpAdj : st.expAdj.toInt =
      w.exp.toInt + (if FAddV4.roundCarry f rm u then 1 else 0))
    (hManSt : st.resManFinal =
      if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits) :
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  constructor
  · by_cases hov : FAddV6.finiteOverflow f st = true
    · have hovV5 : FAddV5.finiteOverflow f rm u w = true := by
        rw [← hOverflowEq]
        exact hov
      have h4 := FAddV6.finiteResult_eq_overflowResult_of_overflow f a b rm u w
        hU hW hovV5
      have hsignW : st.resSign = w.sign := by
        calc
          st.resSign = u.sign := hSignSt
          _ = FAddV3.resultSign f a b rm := hSign
          _ = (FAddV3.unrounded f rm a b).sign := by
            rw [← hSign, ← hU]
          _ = (FAddV4.unrounded f rm a b).sign :=
            (FAddV4.unrounded_sign_eq f rm a b).symm
          _ = w.sign := by rw [hW]
      have hV6 := FAddV6.finiteRes_of_overflow_eq_overflowResult f st rm w.sign hov hsignW
      rw [hV6, ← h4]
    · have hovf : FAddV6.finiteOverflow f st = false := by
        cases h : FAddV6.finiteOverflow f st
        · rfl
        · exact absurd h hov
      have hovV5f : FAddV5.finiteOverflow f rm u w = false := by
        rw [← hOverflowEq]
        exact hovf
      have hrel := FAddV5.finite_flags_of_state f hf a b ha hb rm u w U R q
        hV hR hq hWexp hSign hrb hsb
      have hspecNot : ¬ FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 := by
        have hdec : decide (FAddV3.specExp f a b rm > 2 ^ f.eBits - 2) = false := by
          rw [← hrel.1]
          exact hovV5f
        exact of_decide_eq_false hdec
      have hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2 := by omega
      have h4 := FAddV6.finiteResult_eq_roundPack_of_no_overflow f a b rm u w
        hU hW hovV5f
      have hFinExp := FAddV6.finiteExp_eq_specExp_of_state f hf a b rm u w
        U R q st hV hR hq hWexp hSign hrb hsb hExpAdj hovf hno
      have hFinMan := FAddV6.finiteMan_eq_specMant_of_state f hf a b ha hb rm u st
        hU hManSt hno
      have hFinMan' : FAddV6.finiteMan f st rm =
          BitVec.ofNat f.mBits (FAddV3.specMant f a b rm) := by
        simp [FAddV6.finiteMan, hovf, hFinMan]
      have hFinResSpec : FAddV6.finiteRes f st rm = FAddV3.spec f a b rm := by
        unfold FAddV6.finiteRes
        rw [hFinExp, hFinMan', hSignSt, hSign]
        rfl
      have hround : FAddV3.roundPack f rm u = FAddV3.spec f a b rm := by
        have h := FAddV3_correct f hf a b rm TininessMode.before ha hb hno
        have hpack : FAddV3.roundPack f rm (FAddV3.unrounded f rm a b) =
            FAddV3.spec f a b rm := by
          simpa [FAddV3] using congrArg Prod.fst h
        rwa [← hU] at hpack
      rw [h4, hround, hFinResSpec]
  · exact FAddV6.finiteFlags_eq_specFlags_of_state f hf a b ha hb rm u w U R q st
      hV hR hq hWexp hSign hrb hsb hRoundSt hStickySt hOverflowEq

theorem FAddV6.U_le_of_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (U R q : Nat) (u : FAddV3.Unrounded f)
    (hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R)
    (hq : q = 2 ^ f.mBits + u.man.toNat) :
    U ≤ 2 ^ f.eBits - 2 := by
  have hVmax := FAddV4.resultMagnitude_lt f hf a b ha hb
  by_cases hle : U ≤ 2 ^ f.eBits - 2
  · exact hle
  · exfalso
    have hUge : 2 ^ f.eBits - 1 ≤ U := by omega
    have hqlo : 2 ^ f.mBits ≤ q := by rw [hq]; omega
    have hVbig : 2 ^ (f.mBits + 2 ^ f.eBits - 1) ≤ FAddV3.resultMagnitude f a b := by
      rw [hV]
      have h1 : 2 ^ f.mBits * 2 ^ (2 ^ f.eBits - 1) ≤ q * 2 ^ U := by
        have hml : 2 ^ f.mBits * 2 ^ (2 ^ f.eBits - 1) ≤
            q * 2 ^ (2 ^ f.eBits - 1) :=
          Nat.mul_le_mul_right _ hqlo
        have hpow : 2 ^ (2 ^ f.eBits - 1) ≤ 2 ^ U :=
          Nat.pow_le_pow_right (by omega : 0 < 2) hUge
        have hmr : q * 2 ^ (2 ^ f.eBits - 1) ≤ q * 2 ^ U :=
          Nat.mul_le_mul_left _ hpow
        exact Nat.le_trans hml hmr
      have hpowpos : 1 ≤ 2 ^ f.eBits := Nat.succ_le_of_lt (Nat.two_pow_pos f.eBits)
      have hexp : f.mBits + 2 ^ f.eBits - 1 =
          f.mBits + (2 ^ f.eBits - 1) := by omega
      rw [hexp, Nat.pow_add]
      exact Nat.le_trans h1 (Nat.le_add_right _ R)
    omega

theorem FAddV6.finiteOverflow_eq_of_far (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    let u := FAddV3.unrounded f rm a b
    let w := FAddV4.unrounded f rm a b
    FAddV6.finiteOverflow f st = FAddV5.finiteOverflow f rm u w := by
  intro s far close st u w
  dsimp only [s, u, w]
  obtain ⟨U, R, q, hSign, hUone, hV, hR, hq, hWexp, hrb, hsb⟩ :=
    FAddV4.far_state_global f hf a b ha hb hfar rm
  have hUle := FAddV6.U_le_of_state f hf a b ha hb U R q
    (FAddV3.unrounded f rm a b) hV hq
  have hWlo : f.eMin ≤ (FAddV4.unrounded f rm a b).exp.toInt := by
    rw [hWexp]
    omega
  have hWle : (FAddV4.unrounded f rm a b).exp.toInt ≤ f.eMax + 1 := by
    rw [hWexp]
    have hspan := FAddV3.eMax_eq_eMin_add f hf
    have hUleInt : (U : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
      exact_mod_cast hUle
    omega
  have huseNat : 2 ≤ (FAddV6.step1 f a b).expDiff.toNat := by
    rw [FAddV6.step1_expDiff_toNat]
    exact hfar
  have huse : decide (2 ≤ (FAddV6.step1 f a b).expDiff.toNat) = true :=
    decide_eq_true huseNat
  have huse' : decide (2 ≤ s.expDiff.toNat) = true := by
    simpa [s] using huse
  have hstExp : st.expAdj = far.expAdj := by
    simp [st, FAddV6.step3, huse']
  have hwide : (if FAddV4.roundCarry f rm u then
      (FAddV4.unrounded f rm a b).exp + BitVec.ofNat (f.eBits + 1) 1 else
        (FAddV4.unrounded f rm a b).exp).toInt =
      (FAddV4.unrounded f rm a b).exp.toInt +
        (if FAddV4.roundCarry f rm u then 1 else 0) := by
    by_cases hc : FAddV4.roundCarry f rm u
    · simp only [hc, ite_true]
      rw [FAddV4.wideAddOne_toInt_of_range f hf
        (FAddV4.unrounded f rm a b).exp hWlo hWle]
    · simp [hc]
  have hstInt : st.expAdj.toInt =
      (FAddV4.unrounded f rm a b).exp.toInt +
        (if FAddV4.roundCarry f rm u then 1 else 0) := by
    rw [hstExp]
    exact FAddV6.farExpAdj_toInt_eq_of_far f hf a b ha hb hfar rm
  unfold FAddV6.finiteOverflow FAddV5.finiteOverflow
  dsimp only
  rw [hstInt, hwide]

/-- Finite-path correctness for a far-path input (`d ≥ 2`). -/
theorem FAddV6.far_finite_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  have huseNat : 2 ≤ s.expDiff.toNat := by
    dsimp [s]
    rw [FAddV6.step1_expDiff_toNat]
    exact hfar
  have huse : decide (2 ≤ s.expDiff.toNat) = true := decide_eq_true huseNat
  have hfields := FAddV6.far_fields_of_far f hf a b ha hb hfar rm
  dsimp only at hfields
  obtain ⟨hfsign, _, _, hfround, hfsticky⟩ := hfields
  have hfarSign : far.resSign = (FAddV3.unrounded f rm a b).sign := by
    simpa [far, s, FAddV6.step2Far] using hfsign
  have hfarRound : far.roundBitAfterShift = (FAddV3.unrounded f rm a b).roundBit := by
    simpa [far, s, FAddV6.step2Far] using hfround
  have hfarSticky : far.stickyBitAfterShift = (FAddV3.unrounded f rm a b).stickyBit := by
    simpa [far, s, FAddV6.step2Far] using hfsticky
  have hfarManFinal : far.resManFinal =
      if FAddV4.roundCarry f rm (FAddV3.unrounded f rm a b) then
        BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) (FAddV3.unrounded f rm a b).man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm (FAddV3.unrounded f rm a b) then 1 else 0)
        ).extractLsb' 0 f.mBits := by
    simpa [far, s, FAddV6.step2Far] using FAddV6.farResManFinal_eq_of_far f hf a b ha hb hfar rm
  have hfarExpAdj : far.expAdj.toInt =
      (FAddV4.unrounded f rm a b).exp.toInt +
        (if FAddV4.roundCarry f rm (FAddV3.unrounded f rm a b) then 1 else 0) := by
    simpa [far, s, FAddV6.step2Far] using FAddV6.farExpAdj_toInt_eq_of_far f hf a b ha hb hfar rm
  have hstSign : st.resSign = far.resSign := by
    simp [st, FAddV6.step3, huse]
  have hstRound : st.roundBitAfterShift = far.roundBitAfterShift := by
    simp [st, FAddV6.step3, huse]
  have hstSticky : st.stickyBitAfterShift = far.stickyBitAfterShift := by
    simp [st, FAddV6.step3, huse]
  have hstMan : st.resManFinal = far.resManFinal := by
    simp [st, FAddV6.step3, huse]
  have hstExp : st.expAdj = far.expAdj := by
    simp [st, FAddV6.step3, huse]
  have hOverflowEq : FAddV6.finiteOverflow f st =
      FAddV5.finiteOverflow f rm (FAddV3.unrounded f rm a b)
        (FAddV4.unrounded f rm a b) := by
    simpa [st, far, close, s] using FAddV6.finiteOverflow_eq_of_far f hf a b ha hb hfar rm
  obtain ⟨U, R, q, hSignU, _, hV, hR, hq, hWexp, hrb, hsb⟩ :=
    FAddV4.far_state_global f hf a b ha hb hfar rm
  exact FAddV6.finite_correct_of_state f hf a b ha hb rm
    (FAddV3.unrounded f rm a b) (FAddV4.unrounded f rm a b) U R q st
    hV hR hq hWexp hSignU hrb hsb rfl rfl
    (hstSign.trans hfarSign) (hstRound.trans hfarRound)
    (hstSticky.trans hfarSticky) hOverflowEq
    (by rw [hstExp]; exact hfarExpAdj) (hstMan.trans hfarManFinal)

theorem FAddV6.closeShiftedManX_eq_v3 (f : Format) (a b : BitVec f.width) :
    FAddV6.closeShiftedManX f (FAddV6.step1 f a b) =
      FAddV3.closeManXInner f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).d := by
  unfold FAddV6.closeShiftedManX FAddV3.closeManXInner
  have hcond : (FAddV6.step1 f a b).expDiff = BitVec.ofNat f.eBits 0 ↔
      (FAddV3.sortOperands f a b).d = 0 := by
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      simpa [FAddV6.step1_expDiff_toNat] using h'
    · intro h
      apply BitVec.toNat_inj.mp
      rw [FAddV6.step1_expDiff_toNat, h]
      simp
  by_cases hd : (FAddV3.sortOperands f a b).d = 0
  · have hd' : (FAddV6.step1 f a b).expDiff = BitVec.ofNat f.eBits 0 := hcond.mpr hd
    simp [hd, hd', FAddV6.step1_manX]
  · have hd' : (FAddV6.step1 f a b).expDiff ≠ BitVec.ofNat f.eBits 0 := by
      intro h
      exact hd (hcond.mp h)
    simp [hd, hd', FAddV6.step1_manX]

theorem FAddV6.closeSum1_eq_v3_closeSum (f : Format)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) :
    FAddV6.closeSum1 f (FAddV6.step1 f a b) =
      FAddV3.closeSum f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY true
        (FAddV3.sortOperands f a b).d := by
  let s := FAddV6.step1 f a b
  let s3 := FAddV3.sortOperands f a b
  have hle' : s3.d ≤ 1 := by simpa [s3] using hle
  have hsManY : s.manYActual = s3.manY := by
    simpa [s, s3] using FAddV6.step1_manY f a b
  have hshift : FAddV6.closeShiftedManX f s = FAddV3.closeManXInner f s3.manX s3.d := by
    simpa [s, s3] using FAddV6.closeShiftedManX_eq_v3 f a b
  have hXlt : (FAddV6.closeShiftedManX f s).toNat < 2 ^ (f.mBits + 2) := by
    rw [hshift]
    have h := FAddV3.closeManXInner_toNat f s3.manX s3.d hle
    have hX := s3.manX.isLt
    have hd : s3.d = 0 ∨ s3.d = 1 := by omega
    rcases hd with hd0 | hd1
    · rw [h, hd0, Nat.pow_zero, Nat.mul_one]
      have hpow : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 2) := by
        rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
        have := Nat.two_pow_pos (f.mBits + 1)
        omega
      omega
    · rw [h, hd1, Nat.pow_one]
      have hpow : 2 ^ (f.mBits + 2) = 2 * 2 ^ (f.mBits + 1) := by
        rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega,
          Nat.pow_succ, Nat.mul_comm]
      omega
  have hYlt : s.manYActual.toNat < 2 ^ (f.mBits + 1) := s.manYActual.isLt
  have hxInt : (FAddV6.closeManXSigned f s).toInt =
      (FAddV6.closeShiftedManX f s).toNat := by
    unfold FAddV6.closeManXSigned
    rw [zeroExtend_toInt_of_lt (by omega : f.mBits + 2 < f.mBits + 4)]
  have hyInt : (FAddV6.closeManYSigned f s).toInt = s.manYActual.toNat := by
    unfold FAddV6.closeManYSigned
    rw [zeroExtend_toInt_of_lt (by omega : f.mBits + 1 < f.mBits + 4)]
  have hpow23 : ((2 ^ (f.mBits + 3) : Nat) : Int) =
      2 * ((2 ^ (f.mBits + 2) : Nat) : Int) := by
    have h := pow_two_eq_two_mul_pred (f.mBits + 3) (by omega : 1 ≤ f.mBits + 3)
    exact_mod_cast h
  have hpow24le : ((2 ^ (f.mBits + 2) : Nat) : Int) ≤
      ((2 ^ (f.mBits + 4) : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2)
      (by omega : f.mBits + 2 ≤ f.mBits + 4)
  have hpow12le : ((2 ^ (f.mBits + 1) : Nat) : Int) ≤
      ((2 ^ (f.mBits + 2) : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2)
      (by omega : f.mBits + 1 ≤ f.mBits + 2)
  have hpow34le : ((2 ^ (f.mBits + 3) : Nat) : Int) ≤
      ((2 ^ (f.mBits + 4) : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2)
      (by omega : f.mBits + 3 ≤ f.mBits + 4)
  have hv6 : (FAddV6.closeSum1 f s).toInt =
      (FAddV6.closeShiftedManX f s).toNat - (s.manYActual.toNat : Int) := by
    unfold FAddV6.closeSum1
    rw [BitVec.toInt_sub, hxInt, hyInt]
    apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.mBits + 4))
    · have hA0 : (0 : Int) ≤ (FAddV6.closeShiftedManX f s).toNat :=
        Int.natCast_nonneg _
      have hBlt : (s.manYActual.toNat : Int) <
          ((2 ^ (f.mBits + 1) : Nat) : Int) := by exact_mod_cast hYlt
      rw [Nat.pow_add] at hpow24le
      omega
    · have hAlt : (FAddV6.closeShiftedManX f s).toNat <
          ((2 ^ (f.mBits + 2) : Nat) : Int) := by exact_mod_cast hXlt
      have hB0 : (0 : Int) ≤ (s.manYActual.toNat : Int) :=
        Int.natCast_nonneg _
      omega
  have hv3 : (FAddV3.closeSum f s3.manX s3.manY true s3.d).toInt =
      (FAddV6.closeShiftedManX f s).toNat - (s.manYActual.toNat : Int) := by
    rw [FAddV3.closeSum_toInt f s3.manX s3.manY true s3.d hle]
    have hXinner := FAddV3.closeManXInner_toNat f s3.manX s3.d hle
    have hshiftToNat : (FAddV6.closeShiftedManX f s).toNat =
        (FAddV3.closeManXInner f s3.manX s3.d).toNat := by rw [hshift]
    have hshiftInt : ((FAddV6.closeShiftedManX f s).toNat : Int) =
        (s3.manX.toNat : Int) * 2 ^ s3.d := by
      rw [hshiftToNat, hXinner]
      exact_mod_cast (by rfl : (s3.manX.toNat * 2 ^ s3.d : Nat) = s3.manX.toNat * 2 ^ s3.d)
    have hsManYInt : (s.manYActual.toNat : Int) = (s3.manY.toNat : Int) := by
      exact_mod_cast congrArg BitVec.toNat hsManY
    rw [hshiftInt, hsManYInt]
    simp
    omega
  apply BitVec.toInt_inj.mp
  rw [hv6]
  exact hv3.symm

theorem FAddV6.closeSumAbsolute_sub_le (f : Format) (hf : f.Valid)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat) (hd : d ≤ 1) :
    (FAddV3.closeSumAbsolute f manX manY true d).toNat ≤ 2 ^ (f.mBits + 2) - 2 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hm : 1 ≤ f.mBits := hf.2
  let S := FAddV3.closeSum f manX manY true d
  let X := manX.toNat
  let Y := manY.toNat
  have hS : S.toInt = (X : Int) * 2 ^ d - (Y : Int) := by
    dsimp [S, X, Y]
    rw [FAddV3.closeSum_toInt f manX manY true d hd]
    simp
    omega
  have hXlt : (X : Int) < ((2 ^ (f.mBits + 1) : Nat) : Int) := by
    exact_mod_cast manX.isLt
  have hYlt : (Y : Int) < ((2 ^ (f.mBits + 1) : Nat) : Int) := by
    exact_mod_cast manY.isLt
  have hX0 : (0 : Int) ≤ (X : Int) := Int.natCast_nonneg _
  have hY0 : (0 : Int) ≤ (Y : Int) := Int.natCast_nonneg _
  have hpowd : (2 : Int) ^ d ≤ 2 := by
    have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with h0 | h1
    · rw [h0]
      simp
    · rw [h1]
      simp
  have hpowdpos : (0 : Int) < (2 : Int) ^ d := by
    have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with h0 | h1
    · rw [h0]
      simp
    · rw [h1]
      simp
  have hpow_m2 : ((2 ^ (f.mBits + 2) : Nat) : Int) =
      2 * ((2 ^ (f.mBits + 1) : Nat) : Int) := by
    have h := pow_two_eq_two_mul_pred (f.mBits + 2) (by omega : 1 ≤ f.mBits + 2)
    exact_mod_cast h
  have hXpow : (X : Int) * 2 ^ d ≤ ((2 ^ (f.mBits + 2) : Nat) : Int) - 2 := by
    have hX2 : (X : Int) * 2 ≤ ((2 ^ (f.mBits + 2) : Nat) : Int) - 2 := by
      omega
    have hle : (X : Int) * 2 ^ d ≤ (X : Int) * 2 :=
      Int.mul_le_mul_of_nonneg_left hpowd hX0
    omega
  have hSupper : S.toInt ≤ ((2 ^ (f.mBits + 2) : Nat) : Int) - 2 := by
    rw [hS]
    omega
  have hSlower : S.toInt > -((2 ^ (f.mBits + 1) : Nat) : Int) := by
    rw [hS]
    have hXpow0 : (0 : Int) ≤ (X : Int) * 2 ^ d :=
      Int.mul_nonneg hX0 (Int.le_of_lt hpowdpos)
    omega
  have h2subcast : ((2 ^ (f.mBits + 2) : Nat) : Int) - 2 =
      ((2 ^ (f.mBits + 2) - 2 : Nat) : Int) := by
    have h2le : 2 ≤ 2 ^ (f.mBits + 2) :=
      pow_two_ge_two (f.mBits + 2) (by omega)
    rw [Int.natCast_sub h2le]
    simp
  have hlowleNat : 2 ^ (f.mBits + 1) ≤ 2 ^ (f.mBits + 2) - 2 := by
    have hpow := pow_two_eq_two_mul_pred (f.mBits + 2) (by omega : 1 ≤ f.mBits + 2)
    have hpos : 2 ≤ 2 ^ (f.mBits + 1) :=
      pow_two_ge_two (f.mBits + 1) (by omega)
    omega
  have hlowle : ((2 ^ (f.mBits + 1) : Nat) : Int) ≤
      ((2 ^ (f.mBits + 2) - 2 : Nat) : Int) := by
    exact_mod_cast hlowleNat
  have hAbsInt : ((S.toInt.natAbs : Nat) : Int) ≤
      ((2 ^ (f.mBits + 2) - 2 : Nat) : Int) := by
    rcases Int.natAbs_eq S.toInt with hpos | hneg
    · have hnonneg : (S.toInt.natAbs : Int) = S.toInt := by rw [hpos]; simp
      rw [hnonneg]
      omega
    · have hnegval : (S.toInt.natAbs : Int) = -S.toInt := by rw [hneg]; simp
      rw [hnegval]
      omega
  have hA : (FAddV3.closeSumAbsolute f manX manY true d).toNat = S.toInt.natAbs := by
    simpa [S] using FAddV3.closeSumAbsolute_toNat f manX manY true d hd
  rw [hA]
  exact_mod_cast hAbsInt

theorem FAddV6.closeSum2_eq_neg_closeSum1 (f : Format) (s : FAddV6.Step1 f) :
    FAddV6.closeSum2 f s = -FAddV6.closeSum1 f s := by
  unfold FAddV6.closeSum2 FAddV6.closeSum1
  rw [BitVec.sub_eq_add_neg]
  rw [BitVec.neg_sub]
  exact BitVec.add_comm _ _

theorem FAddV6.closeSumNegative_eq_v3 (f : Format) (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) :
    FAddV6.closeSumNegative f (FAddV6.step1 f a b) =
      FAddV3.closeSumNegative f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d := by
  let s := FAddV6.step1 f a b
  let s3 := FAddV3.sortOperands f a b
  have hs : s.subtract = true := by simpa [s] using hsub
  have hsub' : s3.subtract = true := by
    rw [← FAddV6.step1_subtract f a b]
    exact hs
  have hsum : FAddV6.closeSum1 f s =
      FAddV3.closeSum f s3.manX s3.manY true s3.d := by
    simpa [s, s3] using FAddV6.closeSum1_eq_v3_closeSum f a b hle
  have h : FAddV6.closeSumNegative f s =
      FAddV3.closeSumNegative f s3.manX s3.manY s3.subtract s3.d := by
    unfold FAddV6.closeSumNegative FAddV3.closeSumNegative
    rw [hsum, hsub']
  simpa [s, s3] using h

theorem FAddV6.closeSumAbsolute_toNat_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) :
    (FAddV6.closeSumAbsolute f (FAddV6.step1 f a b)).toNat =
      (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d).toNat := by
  let s := FAddV6.step1 f a b
  let s3 := FAddV3.sortOperands f a b
  have hs : s.subtract = true := by simpa [s] using hsub
  have hsub' : s3.subtract = true := by
    rw [← FAddV6.step1_subtract f a b]
    exact hs
  have hsum1 : FAddV6.closeSum1 f s =
      FAddV3.closeSum f s3.manX s3.manY true s3.d := by
    simpa [s, s3] using FAddV6.closeSum1_eq_v3_closeSum f a b hle
  have hsum2 : FAddV6.closeSum2 f s =
      -FAddV3.closeSum f s3.manX s3.manY true s3.d := by
    rw [FAddV6.closeSum2_eq_neg_closeSum1, hsum1]
  have hneg : FAddV6.closeSumNegative f s =
      FAddV3.closeSumNegative f s3.manX s3.manY true s3.d := by
    have h := FAddV6.closeSumNegative_eq_v3 f a b hle hsub
    simpa [s, s3, hsub'] using h
  let S := FAddV3.closeSum f s3.manX s3.manY true s3.d
  let N := FAddV3.closeSumNegative f s3.manX s3.manY true s3.d
  let T := if N then -S else S
  have hV6 : (FAddV6.closeSumAbsolute f s).toNat = T.toNat % 2 ^ (f.mBits + 2) := by
    unfold FAddV6.closeSumAbsolute
    rw [hneg]
    change (if N = true then
        (FAddV6.closeSum2 f s).extractLsb' 0 (f.mBits + 2)
      else (FAddV6.closeSum1 f s).extractLsb' 0 (f.mBits + 2)).toNat =
      T.toNat % 2 ^ (f.mBits + 2)
    cases hNb : N
    · simp only [Bool.false_eq_true, ite_false]
      rw [hsum1]
      simp only [T, N, S, hNb, Bool.false_eq_true, ite_false]
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    · simp only [ite_true]
      rw [hsum2]
      simp only [T, N, S, hNb, ite_true]
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hV3 : (FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d).toNat =
      T.toNat % 2 ^ (f.mBits + 3) := by
    unfold FAddV3.closeSumAbsolute
    rw [hsub']
    simp only [T, N, S]
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have hbound := FAddV6.closeSumAbsolute_sub_le f hf s3.manX s3.manY s3.d hle
  have hbound' : (FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d).toNat ≤
      2 ^ (f.mBits + 2) - 2 := by
    rw [hsub']
    exact hbound
  have hsmall : T.toNat % 2 ^ (f.mBits + 3) < 2 ^ (f.mBits + 2) := by
    rw [← hV3]
    omega
  have hdiv : 2 ^ (f.mBits + 2) ∣ 2 ^ (f.mBits + 3) :=
    Nat.pow_dvd_pow 2 (by omega)
  have hmod := Nat.mod_mod_of_dvd T.toNat hdiv
  have hmodEq : T.toNat % 2 ^ (f.mBits + 2) = T.toNat % 2 ^ (f.mBits + 3) := by
    rw [← hmod, Nat.mod_eq_of_lt hsmall]
  rw [hV6, hV3, hmodEq]

theorem FAddV6.getLsbD_eq_of_toNat_eq {w1 w2 : Nat} {x : BitVec w1}
    {y : BitVec w2} (h : x.toNat = y.toNat) (i : Nat) :
    x.getLsbD i = y.getLsbD i := by
  rw [getLsbD_eq_decide_mod, getLsbD_eq_decide_mod, h]

theorem FAddV6.extractLsb'_eq_of_toNat_eq {w1 w2 : Nat} {x : BitVec w1}
    {y : BitVec w2} (h : x.toNat = y.toNat) (s len : Nat) :
    x.extractLsb' s len = y.extractLsb' s len := by
  apply BitVec.toNat_inj.mp
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, h]

theorem FAddV6.getLsbD_false_of_toNat_lt {w : Nat} (x : BitVec w) (i : Nat)
    (h : x.toNat < 2 ^ i) : x.getLsbD i = false := by
  have hpow : 2 ^ i ≤ 2 ^ (i + 1) :=
    Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : i ≤ i + 1)
  have hlt : x.toNat < 2 ^ (i + 1) := by omega
  rw [getLsbD_eq_decide_mod, Nat.mod_eq_of_lt hlt]
  have hnot : ¬ 2 ^ i ≤ x.toNat := by omega
  simp [hnot]

theorem FAddV6.closeSumTop2_false_of_subtract (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) :
    (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY true
      (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 2) = false := by
  have hbound := FAddV6.closeSumAbsolute_sub_le f hf
    (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
    (FAddV3.sortOperands f a b).d hle
  have hm : 1 ≤ f.mBits := hf.2
  have hpow2 : 2 ≤ 2 ^ (f.mBits + 2) :=
    pow_two_ge_two (f.mBits + 2) (by omega)
  have hlt : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY true
      (FAddV3.sortOperands f a b).d).toNat < 2 ^ (f.mBits + 2) := by omega
  exact FAddV6.getLsbD_false_of_toNat_lt _ _ hlt

theorem FAddV6.closeSumIsZero_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) :
    FAddV6.closeSumIsZero f (FAddV6.step1 f a b) =
      ((FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d).toNat == 0) := by
  unfold FAddV6.closeSumIsZero
  rw [FAddV6.closeSumAbsolute_toNat_eq_v3 f hf a b hle hsub]
  by_cases h : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).toNat = 0 <;> simp [h]

theorem FAddV6.closeSumIsZero_iff_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) :
    FAddV6.closeSumIsZero f (FAddV6.step1 f a b) = true ↔
      (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d).toNat = 0 := by
  rw [FAddV6.closeSumIsZero_eq_v3 f hf a b hle hsub]
  simp

theorem FAddV6.closeLeadingZeros_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) :
    FAddV6.closeLeadingZeros f (FAddV6.step1 f a b) =
      FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d) := by
  unfold FAddV6.closeLeadingZeros FAddV3.closeLeadingZeros
  rw [FAddV6.closeSumAbsolute_toNat_eq_v3 f hf a b hle hsub]

theorem FAddV6.closeExpNorm_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) :
    FAddV6.closeExpNorm f (FAddV6.step1 f a b) =
      FAddV3.closeExpNorm f (FAddV3.sortOperands f a b).expY
        (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f
          (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
          (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d)) := by
  unfold FAddV6.closeExpNorm
  rw [FAddV6.closeLeadingZeros_eq_v3 f hf a b hle hsub, FAddV6.step1_expY]

theorem FAddV6.closeOutputSubnormal_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) :
    FAddV6.closeOutputSubnormal f (FAddV6.step1 f a b) =
      FAddV3.closeOutputSubnormal f (FAddV3.sortOperands f a b).expY
        (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f
          (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
          (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d)) := by
  unfold FAddV6.closeOutputSubnormal
  rw [FAddV6.closeLeadingZeros_eq_v3 f hf a b hle hsub, FAddV6.step1_expY]

theorem FAddV6.closeResSign_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) (rm : RoundingMode) :
    FAddV6.closeResSign f (FAddV6.step1 f a b) rm =
      if ((FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
          (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
          (FAddV3.sortOperands f a b).d).toNat == 0) then
        ((FAddV3.sortOperands f a b).subtract && decide (rm = RoundingMode.RDN))
      else
        ((FAddV3.sortOperands f a b).signX !=
          FAddV3.closeSumNegative f (FAddV3.sortOperands f a b).manX
            (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
            (FAddV3.sortOperands f a b).d) := by
  unfold FAddV6.closeResSign
  rw [FAddV6.closeSumIsZero_eq_v3 f hf a b hle hsub,
    FAddV6.closeSumNegative_eq_v3 f a b hle hsub,
    FAddV6.step1_signX, FAddV6.step1_subtract]

theorem FAddV6.roundingLogic_true_roundBit_of_sticky_false
    (rm : RoundingMode) (sign roundBit lsb : Bool)
    (h : FAddV2.roundingLogic rm sign roundBit false lsb = true) :
    roundBit = true := by
  cases rm <;> cases sign <;> cases roundBit <;> cases lsb <;>
    simp [FAddV2.roundingLogic] at h ⊢

theorem FAddV6.roundCarry_true_imp (f : Format) (hf : f.Valid)
    (rm : RoundingMode) (u : FAddV3.Unrounded f)
    (hcarry : FAddV4.roundCarry f rm u = true) :
    u.man.toNat = 2 ^ f.mBits - 1 ∧ FAddV4.roundIncrement f rm u = true := by
  have hm : 1 ≤ f.mBits := hf.2
  let inc := FAddV4.roundIncrement f rm u
  let incNat := if inc then 1 else 0
  let res := BitVec.zeroExtend (f.mBits + 1) u.man +
    BitVec.ofNat (f.mBits + 1) incNat
  have hcarryBit : res.getLsbD f.mBits = true := by
    simpa [FAddV4.roundCarry, res, inc, incNat] using hcarry
  have hincLe : incNat ≤ 1 := by
    dsimp [incNat]
    by_cases h : inc <;> simp [h]
  have hmanLt : u.man.toNat < 2 ^ f.mBits := u.man.isLt
  have hresLt : res.toNat < 2 ^ (f.mBits + 1) := res.isLt
  have hbitLe : 2 ^ f.mBits ≤ res.toNat :=
    (getLsbD_eq_true_iff_two_pow_le res f.mBits hresLt).mp hcarryBit
  have hzero : (BitVec.zeroExtend (f.mBits + 1) u.man).toNat = u.man.toNat := by
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
      rw [show f.mBits + 1 = f.mBits + 1 by rfl, Nat.pow_succ]
      have := Nat.two_pow_pos f.mBits
      omega
    omega
  have hnat : (BitVec.ofNat (f.mBits + 1) incNat).toNat = incNat := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have hpow : 2 ≤ 2 ^ (f.mBits + 1) :=
      pow_two_ge_two (f.mBits + 1) (by omega)
    omega
  have hsumlt : (BitVec.zeroExtend (f.mBits + 1) u.man).toNat +
      (BitVec.ofNat (f.mBits + 1) incNat).toNat < 2 ^ (f.mBits + 1) := by
    rw [hzero, hnat]
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [show f.mBits + 1 = f.mBits + 1 by rfl, Nat.pow_succ, Nat.mul_comm]
    omega
  have hresToNat : res.toNat = u.man.toNat + incNat := by
    rw [show res = BitVec.zeroExtend (f.mBits + 1) u.man +
      BitVec.ofNat (f.mBits + 1) incNat from rfl]
    rw [BitVec.toNat_add_of_lt hsumlt, hzero, hnat]
  have hmanEq : u.man.toNat = 2 ^ f.mBits - 1 := by
    omega
  have hincEq : incNat = 1 := by
    omega
  constructor
  · exact hmanEq
  · have hinc : inc = true := by
      dsimp [incNat] at hincEq
      by_cases h : inc <;> simp [h] at hincEq ⊢
    simpa [inc] using hinc

theorem FAddV6.close_top1_fields (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat)
    (hzero : (FAddV3.closeSumAbsolute f manX manY true d).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY true d).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY true d).getLsbD (f.mBits + 1) = true) :
    (FAddV3.close f rm signX true expY manX manY d).man =
        (FAddV3.closeSumAbsolute f manX manY true d).extractLsb' 1 f.mBits ∧
      (FAddV3.close f rm signX true expY manX manY d).roundBit =
        (FAddV3.closeSumAbsolute f manX manY true d).getLsbD 0 ∧
      (FAddV3.close f rm signX true expY manX manY d).stickyBit = false := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY true d).toNat == 0) = false := by
    cases h : ((FAddV3.closeSumAbsolute f manX manY true d).toNat == 0)
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  unfold FAddV3.close
  simp only [hzfalse, hbit2, Bool.false_eq_true, ite_false, hbit1, ite_true]
  simp

theorem FAddV6.close_top1_no_carry (f : Format) (hf : f.Valid)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat) (hd : d ≤ 1)
    (rm : RoundingMode)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY true d).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY true d).getLsbD (f.mBits + 1) = true) :
    FAddV4.roundCarry f rm (FAddV3.close f rm signX true expY manX manY d) = false := by
  let A := FAddV3.closeSumAbsolute f manX manY true d
  let u := FAddV3.close f rm signX true expY manX manY d
  change FAddV4.roundCarry f rm u = false
  have hm : 1 ≤ f.mBits := hf.2
  have hA_lt : A.toNat < 2 ^ (f.mBits + 3) := by
    simpa [A] using FAddV3.closeSumAbsolute_lt f manX manY true d hd
  have hzero : A.toNat ≠ 0 := by
    intro h0
    have hbit1A : A.getLsbD (f.mBits + 1) = true := by simpa [A] using hbit1
    have hA0 : A = BitVec.ofNat (f.mBits + 3) 0 := by
      apply BitVec.toNat_inj.mp
      rw [BitVec.toNat_ofNat, h0]
      simp
    rw [hA0] at hbit1A
    simp at hbit1A
  have hfields := FAddV6.close_top1_fields f rm signX expY manX manY d
    hzero (by simpa [A] using hbit2) (by simpa [A] using hbit1)
  have hman : u.man = A.extractLsb' 1 f.mBits := by
    simpa [u, A] using hfields.1
  have hround : u.roundBit = A.getLsbD 0 := by
    simpa [u, A] using hfields.2.1
  have hsticky : u.stickyBit = false := by
    simpa [u, A] using hfields.2.2
  by_cases hcarry : FAddV4.roundCarry f rm u = true
  · exfalso
    have hc := FAddV6.roundCarry_true_imp f hf rm u hcarry
    have hmanAll : u.man.toNat = 2 ^ f.mBits - 1 := hc.1
    have hinc : FAddV4.roundIncrement f rm u = true := hc.2
    have hroundTrue : u.roundBit = true := by
      apply FAddV6.roundingLogic_true_roundBit_of_sticky_false rm u.sign u.roundBit
        (u.man.getLsbD 0)
      simpa [FAddV4.roundIncrement, hsticky] using hinc
    have hroundA : A.getLsbD 0 = true := by
      rw [← hround]
      exact hroundTrue
    have hAmod : A.toNat % 2 = 1 := by
      have hbit := getLsbD_eq_decide_mod A 0
      rw [hroundA] at hbit
      have hdec : decide (2 ^ 0 ≤ A.toNat % 2 ^ (0 + 1)) = true := by
        simpa using hbit.symm
      have hle : 2 ^ 0 ≤ A.toNat % 2 ^ (0 + 1) := of_decide_eq_true hdec
      have hlt : A.toNat % 2 ^ (0 + 1) < 2 := by
        have h := Nat.mod_lt A.toNat (by omega : 0 < 2 ^ (0 + 1))
        simpa using h
      omega
    have hext := FAddV3.close_extract_top1 f A A.toNat rfl
      (by simpa [A] using hbit2) (by simpa [A] using hbit1) hA_lt
    have hmanA : (A.extractLsb' 1 f.mBits).toNat = u.man.toNat := by rw [← hman]
    rw [hmanA, hmanAll] at hext
    have hpowm_ge : 2 ^ 1 ≤ 2 ^ f.mBits :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ f.mBits)
    have hpowm : 2 ≤ 2 ^ f.mBits := by simpa using hpowm_ge
    have hAdiv : A.toNat / 2 = 2 ^ (f.mBits + 1) - 1 := by
      have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hdecomp := Nat.div_add_mod A.toNat 2
    have hpow2 : 2 ^ (f.mBits + 2) = 2 * 2 ^ (f.mBits + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hAvalue : A.toNat = 2 ^ (f.mBits + 2) - 1 := by
      omega
    have hboundA : A.toNat ≤ 2 ^ (f.mBits + 2) - 2 := by
      simpa [A] using FAddV6.closeSumAbsolute_sub_le f hf manX manY d hd
    omega
  · cases h : FAddV4.roundCarry f rm u
    · rfl
    · exact absurd h hcarry

theorem FAddV3.specMant_eq_of_lt (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (h : FAddV3.resultMagnitude f a b < 2 ^ f.mBits) :
    FAddV3.specMant f a b rm = FAddV3.resultMagnitude f a b := by
  unfold FAddV3.specMant FAddV3.roundMant
  by_cases h0 : FAddV3.resultMagnitude f a b = 0
  · simp [h0]
  · simp [h0, h]

theorem FAddV3.spec_eq_of_lt (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (h : FAddV3.resultMagnitude f a b < 2 ^ f.mBits) :
    FAddV3.spec f a b rm =
      f.pack (BitVec.ofBool (FAddV3.resultSign f a b rm))
        (BitVec.ofNat f.eBits 0)
        (BitVec.ofNat f.mBits (FAddV3.resultMagnitude f a b)) := by
  unfold FAddV3.spec
  rw [FAddV3.specExp_eq_zero_of_lt f a b rm h,
    FAddV3.specMant_eq_of_lt f a b rm h]

theorem FAddV6.roundingLogic_false_of_round_sticky_false
    (rm : RoundingMode) (sign lsb : Bool) :
    FAddV2.roundingLogic rm sign false false lsb = false := by
  cases rm <;> simp [FAddV2.roundingLogic]

theorem FAddV6.closeTopOne_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) :
    FAddV6.closeTopOne f (FAddV6.step1 f a b) =
      (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 1) := by
  unfold FAddV6.closeTopOne
  exact FAddV6.getLsbD_eq_of_toNat_eq
    (FAddV6.closeSumAbsolute_toNat_eq_v3 f hf a b hle hsub) (f.mBits + 1)

theorem FAddV6.finite_correct_of_exact_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f)
    (st : FAddV6.Step3 f)
    (hWexp : w.exp.toInt = -(f.bias : Int))
    (hrb : u.roundBit = false)
    (hsb : u.stickyBit = false)
    (hSign : u.sign = FAddV3.resultSign f a b rm)
    (hVlt : FAddV3.resultMagnitude f a b < 2 ^ f.mBits)
    (hUman : u.man.toNat = FAddV3.resultMagnitude f a b)
    (hU : u = FAddV3.unrounded f rm a b)
    (hW : w = FAddV4.unrounded f rm a b)
    (hSignSt : st.resSign = u.sign)
    (hRoundSt : st.roundBitAfterShift = u.roundBit)
    (hStickySt : st.stickyBitAfterShift = u.stickyBit)
    (hOverflowEq : FAddV6.finiteOverflow f st = FAddV5.finiteOverflow f rm u w)
    (hExpAdj : st.expAdj.toInt =
      w.exp.toInt + (if FAddV4.roundCarry f rm u then 1 else 0))
    (hManSt : st.resManFinal =
      if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits) :
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  have hw : 2 ≤ f.eBits := hf.1
  have hspec0 : FAddV3.specExp f a b rm = 0 :=
    FAddV3.specExp_eq_zero_of_lt f a b rm hVlt
  have hspecR0 : FAddV3.specR f a b = 0 :=
    FAddV3.specR_eq_zero_of_lt f a b hVlt
  have hcarry : FAddV4.roundCarry f rm u = false :=
    FAddV4.roundCarry_false f rm u hrb hsb
  have hinc : FAddV4.roundIncrement f rm u = false := by
    have hlogic := FAddV6.roundingLogic_false_of_round_sticky_false rm u.sign
      (u.man.getLsbD 0)
    simpa [FAddV4.roundIncrement, hrb, hsb] using hlogic
  have hnoV5 : FAddV5.finiteOverflow f rm u w = false :=
    FAddV5.finiteOverflow_false f rm u w hWexp hrb hsb
  have hnoV6 : FAddV6.finiteOverflow f st = false := by
    rw [hOverflowEq, hnoV5]
  constructor
  · have hExpAdjInt : st.expAdj.toInt = -(f.bias : Int) := by
      rw [hExpAdj, hWexp, hcarry]
      simp
    have hbI : (f.bias : Int) = ((2 ^ (f.eBits - 1) : Nat) : Int) - 1 := by
      have hbprod : f.bias = 2 ^ (f.eBits - 1) - 1 := rfl
      rw [hbprod]
      have h1le : 1 ≤ 2 ^ (f.eBits - 1) := Nat.one_le_two_pow
      rw [Int.natCast_sub h1le]
      simp
    have hPpos : (1 : Int) ≤ ((2 ^ (f.eBits - 1) : Nat) : Int) := by
      have h := Nat.one_le_two_pow (n := f.eBits - 1)
      exact_mod_cast h
    have hxBoundsLo : -((2 ^ (f.eBits - 1) : Nat) : Int) ≤ st.expAdj.toInt := by
      rw [hExpAdjInt, hbI]
      omega
    have hxBoundsHi : st.expAdj.toInt < ((2 ^ (f.eBits - 1) : Nat) : Int) := by
      rw [hExpAdjInt, hbI]
      omega
    let x := st.expAdj.extractLsb' 0 f.eBits
    have hxToInt : x.toInt = st.expAdj.toInt := by
      dsimp [x]
      rw [Fpu.Pack.extractLsb'_zero_eq_setWidth]
      exact toInt_setWidth_eq (v := f.eBits) (by omega) (by omega)
        st.expAdj hxBoundsLo hxBoundsHi
    have hxInt : x.toInt = -(f.bias : Int) := by
      rw [hxToInt, hExpAdjInt]
    have hFinExp : FAddV6.finiteExp f st rm =
        x + BitVec.ofNat f.eBits f.bias := by
      unfold FAddV6.finiteExp
      simp [hnoV6, x]
    have hExpZero : x + BitVec.ofNat f.eBits f.bias =
        BitVec.ofNat f.eBits 0 := by
      apply BitVec.toInt_inj.mp
      rw [BitVec.toInt_add, hxInt, ofNat_bias_toInt f hf]
      have hzero : (-(f.bias : Int) + (f.bias : Int)) = 0 := by omega
      rw [hzero, Int.zero_bmod]
      simp
    have hFinExpZero : FAddV6.finiteExp f st rm = BitVec.ofNat f.eBits 0 :=
      hFinExp.trans hExpZero
    have hExtract : BitVec.extractLsb' 0 f.mBits
        (BitVec.zeroExtend (f.mBits + 1) u.man) = u.man := by
      apply BitVec.toNat_inj.mp
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth]
      have hlt : u.man.toNat < 2 ^ (f.mBits + 1) := by
        have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
          rw [show f.mBits + 1 = f.mBits + 1 by rfl, Nat.pow_succ]
          have := Nat.two_pow_pos f.mBits
          omega
        omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt u.man.isLt]
    have hManToUman : st.resManFinal = u.man := by
      rw [hManSt, hcarry, hinc]
      simp
      exact hExtract
    have hFinMan : FAddV6.finiteMan f st rm = u.man := by
      simp [FAddV6.finiteMan, hnoV6, hManToUman]
    have hUmanEq : u.man = BitVec.ofNat f.mBits (FAddV3.resultMagnitude f a b) := by
      apply BitVec.toNat_inj.mp
      rw [hUman, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt hVlt).symm
    have hFinManNat : FAddV6.finiteMan f st rm =
        BitVec.ofNat f.mBits (FAddV3.resultMagnitude f a b) := by
      rw [hFinMan, hUmanEq]
    have hFinResSpec : FAddV6.finiteRes f st rm = FAddV3.spec f a b rm := by
      unfold FAddV6.finiteRes
      rw [hFinExpZero, hFinManNat, hSignSt, hSign,
        FAddV3.spec_eq_of_lt f a b rm hVlt]
    have hWexp' : (FAddV4.unrounded f rm a b).exp.toInt = -(f.bias : Int) := by
      rw [← hW]
      exact hWexp
    have hrb' : (FAddV3.unrounded f rm a b).roundBit = false := by
      rw [← hU]
      exact hrb
    have hsb' : (FAddV3.unrounded f rm a b).stickyBit = false := by
      rw [← hU]
      exact hsb
    have h4 := FAddV4.finiteResult_eq_of_exact f hf a b ha hb rm
      hWexp' hrb' hsb' hspec0
    have hFinSpec : FAddV4.finiteSpec f a b rm = FAddV3.spec f a b rm := by
      unfold FAddV4.finiteSpec
      simp [hspec0]
    have hV4 : FAddV4.finiteResult f rm a b = FAddV3.spec f a b rm :=
      h4.trans hFinSpec
    rw [hFinResSpec, hV4]
  · have hfinA : f.isFiniteNonzeroB a = true :=
      (Format.isFiniteNonzeroB_eq_true_iff f a).mpr ha
    have hfinB : f.isFiniteNonzeroB b = true :=
      (Format.isFiniteNonzeroB_eq_true_iff f b).mpr hb
    have hSnA := FAddV6.isSNaN_false_of_finiteNonzero f a ha
    have hSnB := FAddV6.isSNaN_false_of_finiteNonzero f b hb
    have hInfA := FAddV6.isInf_false_of_finiteNonzero f a ha
    have hInfB := FAddV6.isInf_false_of_finiteNonzero f b hb
    have hRoundFalse : st.roundBitAfterShift = false := by
      rw [hRoundSt, hrb]
    have hStickyFalse : st.stickyBitAfterShift = false := by
      rw [hStickySt, hsb]
    unfold FAddV6.finiteFlags FAddV5.specFlags
    simp [hnoV6, hRoundFalse, hStickyFalse, hspec0, hspecR0,
      hfinA, hfinB, hSnA, hSnB, hInfA, hInfB]

theorem FAddV6.step3_eq_close_of_subtract (f : Format)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    st.useFar = false ∧
      st.resSign = close.resSign ∧
      st.resManFinal = close.resMan ∧
      st.expAdj = BitVec.signExtend (f.eBits + 2) close.resExp ∧
      st.roundBitAfterShift = close.roundBitAfterShift ∧
      st.stickyBitAfterShift = close.stickyBitAfterShift := by
  intro s far close st
  have hnotfar : ¬ 2 ≤ s.expDiff.toNat := by
    dsimp [s]
    rw [FAddV6.step1_expDiff_toNat]
    omega
  have huseS : decide (2 ≤ s.expDiff.toNat) = false := decide_eq_false hnotfar
  have hsubS : s.subtract = true := by simpa [s] using hsub
  have huseFarS : (decide (2 ≤ s.expDiff.toNat) || !s.subtract) = false := by
    simp [huseS, hsubS]
  simp [st, FAddV6.step3, huseFarS]

theorem FAddV6.extract_rounded_man_eq (f : Format) (hf : f.Valid)
    (man : BitVec f.mBits) (inc : Bool)
    (hnoCarry : (BitVec.zeroExtend (f.mBits + 1) man +
      BitVec.ofNat (f.mBits + 1) (if inc then 1 else 0)).getLsbD f.mBits = false) :
    (BitVec.zeroExtend (f.mBits + 1) man +
      BitVec.ofNat (f.mBits + 1) (if inc then 1 else 0)).extractLsb' 0 f.mBits =
      if inc then man + BitVec.ofNat f.mBits 1 else man := by
  let R := BitVec.zeroExtend (f.mBits + 1) man +
    BitVec.ofNat (f.mBits + 1) (if inc then 1 else 0)
  let incNat := if inc then 1 else 0
  have hm : 1 ≤ f.mBits := hf.2
  have hincLe : incNat ≤ 1 := by
    dsimp [incNat]
    by_cases h : inc <;> simp [h]
  have hmanLt : man.toNat < 2 ^ f.mBits := man.isLt
  have hpow2 : 2 ≤ 2 ^ f.mBits := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ f.mBits)
    simpa using h
  have hzero : (BitVec.zeroExtend (f.mBits + 1) man).toNat = man.toNat := by
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hpow : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
      rw [show f.mBits + 1 = f.mBits + 1 by rfl, Nat.pow_succ]
      have := Nat.two_pow_pos f.mBits
      omega
    omega
  have hnat : (BitVec.ofNat (f.mBits + 1) incNat).toNat = incNat := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hsumlt : (BitVec.zeroExtend (f.mBits + 1) man).toNat +
      (BitVec.ofNat (f.mBits + 1) incNat).toNat < 2 ^ (f.mBits + 1) := by
    rw [hzero, hnat]
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hRtoNat : R.toNat = man.toNat + incNat := by
    rw [show R = BitVec.zeroExtend (f.mBits + 1) man +
      BitVec.ofNat (f.mBits + 1) (if inc then 1 else 0) from rfl]
    rw [BitVec.toNat_add_of_lt hsumlt, hzero, hnat]
  have hnoCarryR : R.getLsbD f.mBits = false := by
    simpa [R] using hnoCarry
  have hRlt : R.toNat < 2 ^ f.mBits := by
    by_cases hle : R.toNat < 2 ^ f.mBits
    · exact hle
    · exfalso
      have hge : 2 ^ f.mBits ≤ R.toNat := by omega
      have hb := (getLsbD_eq_true_iff_two_pow_le R f.mBits R.isLt).mpr hge
      rw [hnoCarryR] at hb
      cases hb
  have hManSumLt : man.toNat + incNat < 2 ^ f.mBits := by
    rw [← hRtoNat]
    exact hRlt
  change R.extractLsb' 0 f.mBits = if inc then man + BitVec.ofNat f.mBits 1 else man
  apply BitVec.toNat_inj.mp
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt hRlt, hRtoNat]
  by_cases hinc : inc
  · simp [hinc, incNat] at hManSumLt ⊢
    rw [Nat.mod_eq_of_lt hManSumLt]
  · simp [hinc, incNat] at hManSumLt ⊢

theorem FAddV6.close_resSign_eq_resultSign (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) (rm : RoundingMode) :
    (FAddV6.step2Close f (FAddV6.step1 f a b) rm).resSign =
      FAddV3.resultSign f a b rm := by
  have hclose := FAddV6.closeResSign_eq_v3 f hf a b hle hsub rm
  have hres := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
  have hcloseSign : (FAddV6.step2Close f (FAddV6.step1 f a b) rm).resSign =
      FAddV6.closeResSign f (FAddV6.step1 f a b) rm := rfl
  rw [hcloseSign, hclose]
  exact hres.symm

theorem FAddV6.closeResExp_eq_closeWide (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) (rm : RoundingMode)
    (htop2 : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 2) = false) :
    (FAddV6.step2Close f (FAddV6.step1 f a b) rm).resExp =
      (FAddV4.closeWide f rm (FAddV3.sortOperands f a b).signX
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).expY
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).d).exp := by
  unfold FAddV6.step2Close FAddV6.closeResExp FAddV4.closeWide
  simp only [FAddV6.closeSumIsZero_eq_v3 f hf a b hle hsub,
    FAddV6.closeTopOne_eq_v3 f hf a b hle hsub,
    FAddV6.closeOutputSubnormal_eq_v3 f hf a b hle hsub,
    FAddV6.closeExpNorm_eq_v3 f hf a b hle hsub, htop2,
    FAddV6.step1_expY, FAddV4.wideExp, Bool.false_eq_true, ite_false]

theorem FAddV6.close_top1_finite_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true)
    (hbit2 : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 1) = true)
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  let s3 := FAddV3.sortOperands f a b
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  have hstep := FAddV6.step3_eq_close_of_subtract f a b hle hsub rm
  dsimp only at hstep
  obtain ⟨_, hstSign0, hstMan0, hstExp0, hstRound0, hstSticky0⟩ := hstep
  have hstSignC : st.resSign = close.resSign := by
    simpa [s, far, close, st] using hstSign0
  have hstManC : st.resManFinal = close.resMan := by
    simpa [s, far, close, st] using hstMan0
  have hstExpC : st.expAdj = BitVec.signExtend (f.eBits + 2) close.resExp := by
    simpa [s, far, close, st] using hstExp0
  have hstRoundC : st.roundBitAfterShift = close.roundBitAfterShift := by
    simpa [s, far, close, st] using hstRound0
  have hstStickyC : st.stickyBitAfterShift = close.stickyBitAfterShift := by
    simpa [s, far, close, st] using hstSticky0
  have hle3 : s3.d ≤ 1 := by simpa [s3] using hle
  have hs_sub : s.subtract = true := by simpa [s] using hsub
  have hsub3 : s3.subtract = true := by
    rw [← FAddV6.step1_subtract f a b]
    exact hs_sub
  have hnotfar : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by omega
  have hu : u = FAddV3.close f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d := by
    simp [u, FAddV3.unrounded, hnotfar, s3]
  have huTrue : u = FAddV3.close f rm s3.signX true s3.expY s3.manX s3.manY s3.d := by
    simp [hu, hsub3]
  have hw : w = FAddV4.closeWide f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d := by
    simp [w, FAddV4.unrounded, hnotfar, s3]
  let A3T := FAddV3.closeSumAbsolute f s3.manX s3.manY true s3.d
  have hbit2T : A3T.getLsbD (f.mBits + 2) = false := by
    simpa [A3T, s3, hsub3] using hbit2
  have hbit1T : A3T.getLsbD (f.mBits + 1) = true := by
    simpa [A3T, s3, hsub3] using hbit1
  have hzeroT : A3T.toNat ≠ 0 := by
    intro h0
    have hA0 : A3T = BitVec.ofNat (f.mBits + 3) 0 := by
      apply BitVec.toNat_inj.mp
      rw [BitVec.toNat_ofNat, h0]
      simp
    have hb := hbit1T
    rw [hA0] at hb
    simp at hb
  have hzeroV6 : FAddV6.closeSumIsZero f s = false := by
    have hiff := FAddV6.closeSumIsZero_iff_v3 f hf a b hle hsub
    have hnot0 : ¬ (FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d).toNat = 0 := by
      simpa [hsub3] using hzeroT
    have hnot : ¬ FAddV6.closeSumIsZero f (FAddV6.step1 f a b) = true := by
      intro h
      exact hnot0 (hiff.mp h)
    have hnot' : ¬ FAddV6.closeSumIsZero f s = true := by simpa [s] using hnot
    cases h : FAddV6.closeSumIsZero f s
    · rfl
    · exact absurd h hnot'
  have hTopOneV6 : FAddV6.closeTopOne f s = true := by
    have h := FAddV6.closeTopOne_eq_v3 f hf a b hle hsub
    have h' : FAddV6.closeTopOne f (FAddV6.step1 f a b) = true := by
      rw [h, hbit1]
    simpa [s] using h'
  have hfields := FAddV6.close_top1_fields f rm s3.signX s3.expY s3.manX s3.manY s3.d
    hzeroT hbit2T hbit1T
  have hmanA3T : A3T.extractLsb' 1 f.mBits = u.man := by
    rw [huTrue]
    exact hfields.1.symm
  have hroundA3T : A3T.getLsbD 0 = u.roundBit := by
    rw [huTrue]
    exact hfields.2.1.symm
  have hsticky_u : u.stickyBit = false := by
    rw [huTrue]
    exact hfields.2.2
  have hAbsEqT : (FAddV6.closeSumAbsolute f s).toNat = A3T.toNat := by
    have h := FAddV6.closeSumAbsolute_toNat_eq_v3 f hf a b hle hsub
    simpa [A3T, s3, hsub3, s] using h
  let man6 := (FAddV6.closeSumAbsolute f s).extractLsb' 1 f.mBits
  have hman6_eq : man6 = u.man := by
    dsimp [man6]
    rw [FAddV6.extractLsb'_eq_of_toNat_eq hAbsEqT 1 f.mBits]
    exact hmanA3T
  have hbit0_u : (FAddV6.closeSumAbsolute f s).getLsbD 0 = u.roundBit := by
    have h := FAddV6.getLsbD_eq_of_toNat_eq hAbsEqT 0
    rw [h, hroundA3T]
  obtain ⟨U, R, q, hSignV4, _, hV, hR, hq, hWexp, hrb, hsb⟩ :=
    FAddV4.close_top1_state_global f hf a b ha hb hle rm hbit2 hbit1
  have hSign_u : u.sign = FAddV3.resultSign f a b rm := by simpa [u] using hSignV4
  have hq_u : q = 2 ^ f.mBits + u.man.toNat := by simpa [u] using hq
  have hWexp_w : w.exp.toInt = (U : Int) + f.eMin := by simpa [w] using hWexp
  have hrb_u : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by simpa [u] using hrb
  have hsb_u : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by simpa [u] using hsb
  have hcloseSign := FAddV6.close_resSign_eq_resultSign f hf a b ha hb hle hsub rm
  have hcs_eq : close.resSign = FAddV3.resultSign f a b rm := by
    simpa [s, close] using hcloseSign
  have hcloseResSign_u : FAddV6.closeResSign f s rm = u.sign := by
    have hcs : close.resSign = FAddV6.closeResSign f s rm := rfl
    rw [← hcs, hcs_eq, hSign_u]
  have hSignSt : st.resSign = u.sign := by
    rw [hstSignC, hcs_eq, hSign_u]
  have hcloseRound0 : close.roundBitAfterShift =
      (FAddV6.closeSumAbsolute f s).getLsbD 0 := by
    dsimp [close, FAddV6.step2Close, FAddV6.closeRoundBitAfterShift]
    simp [hzeroV6, hTopOneV6]
  have hRoundSt : st.roundBitAfterShift = u.roundBit := by
    rw [hstRoundC, hcloseRound0, hbit0_u]
  have hcloseSticky : close.stickyBitAfterShift = false := rfl
  have hStickySt : st.stickyBitAfterShift = u.stickyBit := by
    rw [hstStickyC, hcloseSticky, hsticky_u]
  let incV6 := FAddV2.roundingLogic rm (FAddV6.closeResSign f s rm)
    ((FAddV6.closeSumAbsolute f s).getLsbD 0) false (man6.getLsbD 0)
  have hcloseMan : close.resMan =
      if incV6 then man6 + BitVec.ofNat f.mBits 1 else man6 := by
    dsimp [close, FAddV6.step2Close, FAddV6.closeResMan, incV6, man6]
    simp [hzeroV6, hTopOneV6]
  have hincEq : incV6 = FAddV4.roundIncrement f rm u := by
    dsimp [incV6]
    unfold FAddV4.roundIncrement
    rw [hcloseResSign_u, hbit0_u, hman6_eq, hsticky_u]
  have hcarry_u : FAddV4.roundCarry f rm u = false := by
    rw [huTrue]
    exact FAddV6.close_top1_no_carry f hf s3.signX s3.expY s3.manX s3.manY s3.d
      hle3 rm hbit2T hbit1T
  have hcarryHyp : (BitVec.zeroExtend (f.mBits + 1) u.man +
      BitVec.ofNat (f.mBits + 1)
        (if FAddV4.roundIncrement f rm u then 1 else 0)).getLsbD f.mBits = false := by
    simpa [FAddV4.roundCarry] using hcarry_u
  have hManR := FAddV6.extract_rounded_man_eq f hf u.man
    (FAddV4.roundIncrement f rm u) hcarryHyp
  have hManSt : st.resManFinal =
      if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits := by
    rw [hstManC, hcloseMan]
    simp only [hcarry_u, Bool.false_eq_true, ite_false]
    rw [hincEq, hman6_eq]
    exact hManR.symm
  have hcloseExpEq : close.resExp = w.exp := by
    have h := FAddV6.closeResExp_eq_closeWide f hf a b hle hsub rm hbit2
    have hw' : (FAddV4.closeWide f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d).exp =
        w.exp := by
      rw [← hw]
    simpa [s, close, s3] using h.trans hw'
  have hExpAdjInt : st.expAdj.toInt = w.exp.toInt := by
    rw [hstExpC]
    rw [toInt_signExtend_of_le (w := f.eBits + 1) (v := f.eBits + 2)
      (by omega) (by omega)]
    rw [hcloseExpEq]
  have hExpAdj : st.expAdj.toInt =
      w.exp.toInt + (if FAddV4.roundCarry f rm u then 1 else 0) := by
    rw [hcarry_u]
    simpa using hExpAdjInt
  have hOverflowEq : FAddV6.finiteOverflow f st = FAddV5.finiteOverflow f rm u w := by
    unfold FAddV6.finiteOverflow FAddV5.finiteOverflow
    dsimp only
    rw [hExpAdjInt, hcarry_u]
    simp
  exact FAddV6.finite_correct_of_state f hf a b ha hb rm u w U R q st
    hV hR hq_u hWexp_w hSign_u hrb_u hsb_u rfl rfl
    hSignSt hRoundSt hStickySt hOverflowEq hExpAdj hManSt

theorem FAddV6.close_normal_fields (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat)
    (hzero : (FAddV3.closeSumAbsolute f manX manY true d).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY true d).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY true d).getLsbD (f.mBits + 1) = false)
    (hnotsub : FAddV3.closeOutputSubnormal f expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f manX manY true d)) = false) :
    (FAddV3.close f rm signX true expY manX manY d).man =
        FAddV3.closeNormalMan f
          (FAddV3.closeSumAbsolute f manX manY true d).toNat
          (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f manX manY true d)) ∧
      (FAddV3.close f rm signX true expY manX manY d).roundBit = false ∧
      (FAddV3.close f rm signX true expY manX manY d).stickyBit = false := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY true d).toNat == 0) = false := by
    cases h : ((FAddV3.closeSumAbsolute f manX manY true d).toNat == 0)
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  unfold FAddV3.close
  simp only [hzfalse, hbit2, hbit1, hnotsub,
    Bool.false_eq_true, ite_false]
  simp

theorem FAddV6.close_normal_finite_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true)
    (hnonzero : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 1) = false)
    (hnotsub : FAddV3.closeOutputSubnormal f (FAddV3.sortOperands f a b).expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d)) = false)
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  let s3 := FAddV3.sortOperands f a b
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  have hstep := FAddV6.step3_eq_close_of_subtract f a b hle hsub rm
  dsimp only at hstep
  obtain ⟨_, hstSign0, hstMan0, hstExp0, hstRound0, hstSticky0⟩ := hstep
  have hstSignC : st.resSign = close.resSign := by
    simpa [s, far, close, st] using hstSign0
  have hstManC : st.resManFinal = close.resMan := by
    simpa [s, far, close, st] using hstMan0
  have hstExpC : st.expAdj = BitVec.signExtend (f.eBits + 2) close.resExp := by
    simpa [s, far, close, st] using hstExp0
  have hstRoundC : st.roundBitAfterShift = close.roundBitAfterShift := by
    simpa [s, far, close, st] using hstRound0
  have hstStickyC : st.stickyBitAfterShift = close.stickyBitAfterShift := by
    simpa [s, far, close, st] using hstSticky0
  have hle3 : s3.d ≤ 1 := by simpa [s3] using hle
  have hs_sub : s.subtract = true := by simpa [s] using hsub
  have hsub3 : s3.subtract = true := by
    rw [← FAddV6.step1_subtract f a b]
    exact hs_sub
  have hnotfar : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by omega
  have hu : u = FAddV3.close f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d := by
    simp [u, FAddV3.unrounded, hnotfar, s3]
  have huTrue : u = FAddV3.close f rm s3.signX true s3.expY s3.manX s3.manY s3.d := by
    simp [hu, hsub3]
  have hw : w = FAddV4.closeWide f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d := by
    simp [w, FAddV4.unrounded, hnotfar, s3]
  let A3T := FAddV3.closeSumAbsolute f s3.manX s3.manY true s3.d
  have hzeroT : A3T.toNat ≠ 0 := by
    simpa [A3T, s3, hsub3] using hnonzero
  have hbit2T : A3T.getLsbD (f.mBits + 2) = false := by
    simpa [A3T, s3, hsub3] using hbit2
  have hbit1T : A3T.getLsbD (f.mBits + 1) = false := by
    simpa [A3T, s3, hsub3] using hbit1
  have hnotsubT : FAddV3.closeOutputSubnormal f s3.expY
      (FAddV3.closeLeadingZeros f A3T) = false := by
    simpa [A3T, s3, hsub3] using hnotsub
  have hzeroV6 : FAddV6.closeSumIsZero f s = false := by
    have hiff := FAddV6.closeSumIsZero_iff_v3 f hf a b hle hsub
    have hnot0 : ¬ (FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d).toNat = 0 := by
      simpa [hsub3] using hzeroT
    have hnot : ¬ FAddV6.closeSumIsZero f (FAddV6.step1 f a b) = true := by
      intro h
      exact hnot0 (hiff.mp h)
    have hnot' : ¬ FAddV6.closeSumIsZero f s = true := by simpa [s] using hnot
    cases h : FAddV6.closeSumIsZero f s
    · rfl
    · exact absurd h hnot'
  have hTopOneV6 : FAddV6.closeTopOne f s = false := by
    have h := FAddV6.closeTopOne_eq_v3 f hf a b hle hsub
    have h' : FAddV6.closeTopOne f (FAddV6.step1 f a b) = false := by
      rw [h, hbit1]
    simpa [s] using h'
  have hOutV6 : FAddV6.closeOutputSubnormal f s = false := by
    have h := FAddV6.closeOutputSubnormal_eq_v3 f hf a b hle hsub
    have h' : FAddV6.closeOutputSubnormal f (FAddV6.step1 f a b) = false := by
      rw [h, hnotsub]
    simpa [s] using h'
  have hfields := FAddV6.close_normal_fields f rm s3.signX s3.expY s3.manX s3.manY s3.d
    hzeroT hbit2T hbit1T hnotsubT
  have hman_u : u.man = FAddV3.closeNormalMan f A3T.toNat
      (FAddV3.closeLeadingZeros f A3T) := by
    rw [huTrue]
    exact hfields.1
  have hround_u : u.roundBit = false := by
    rw [huTrue]
    exact hfields.2.1
  have hsticky_u : u.stickyBit = false := by
    rw [huTrue]
    exact hfields.2.2
  have hAbsEqT : (FAddV6.closeSumAbsolute f s).toNat = A3T.toNat := by
    have h := FAddV6.closeSumAbsolute_toNat_eq_v3 f hf a b hle hsub
    simpa [A3T, s3, hsub3, s] using h
  have hLeadEq : FAddV6.closeLeadingZeros f s = FAddV3.closeLeadingZeros f A3T := by
    have h := FAddV6.closeLeadingZeros_eq_v3 f hf a b hle hsub
    simpa [A3T, s3, hsub3, s] using h
  have hcloseMan : close.resMan =
      FAddV3.closeNormalMan f (FAddV6.closeSumAbsolute f s).toNat
        (FAddV6.closeLeadingZeros f s) := by
    dsimp [close, FAddV6.step2Close, FAddV6.closeResMan]
    simp [hzeroV6, hTopOneV6, hOutV6]
  have hman_eq : close.resMan = u.man := by
    rw [hcloseMan, hman_u, hAbsEqT, hLeadEq]
  obtain ⟨U, R, q, hSignV4, hV, hR, hq, hWexp, hrb, hsb⟩ :=
    FAddV4.close_normal_state_global f hf a b ha hb hle rm
      hnonzero hbit2 hbit1 hnotsub
  have hSign_u : u.sign = FAddV3.resultSign f a b rm := by simpa [u] using hSignV4
  have hq_u : q = 2 ^ f.mBits + u.man.toNat := by simpa [u] using hq
  have hWexp_w : w.exp.toInt = (U : Int) + f.eMin := by simpa [w] using hWexp
  have hrb_u : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by simpa [u] using hrb
  have hsb_u : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by simpa [u] using hsb
  have hcloseSign := FAddV6.close_resSign_eq_resultSign f hf a b ha hb hle hsub rm
  have hcs_eq : close.resSign = FAddV3.resultSign f a b rm := by
    simpa [s, close] using hcloseSign
  have hSignSt : st.resSign = u.sign := by
    rw [hstSignC, hcs_eq, hSign_u]
  have hcloseRound : close.roundBitAfterShift = false := by
    dsimp [close, FAddV6.step2Close, FAddV6.closeRoundBitAfterShift]
    simp [hzeroV6, hTopOneV6]
  have hRoundSt : st.roundBitAfterShift = u.roundBit := by
    rw [hstRoundC, hcloseRound, hround_u]
  have hcloseSticky : close.stickyBitAfterShift = false := rfl
  have hStickySt : st.stickyBitAfterShift = u.stickyBit := by
    rw [hstStickyC, hcloseSticky, hsticky_u]
  have hcarry_u : FAddV4.roundCarry f rm u = false :=
    FAddV4.roundCarry_false f rm u hround_u hsticky_u
  have hinc_u : FAddV4.roundIncrement f rm u = false := by
    have hlogic := FAddV6.roundingLogic_false_of_round_sticky_false rm u.sign
      (u.man.getLsbD 0)
    simpa [FAddV4.roundIncrement, hround_u, hsticky_u] using hlogic
  have hcarryHyp : (BitVec.zeroExtend (f.mBits + 1) u.man +
      BitVec.ofNat (f.mBits + 1)
        (if FAddV4.roundIncrement f rm u then 1 else 0)).getLsbD f.mBits = false := by
    simpa [FAddV4.roundCarry] using hcarry_u
  have hManR := FAddV6.extract_rounded_man_eq f hf u.man
    (FAddV4.roundIncrement f rm u) hcarryHyp
  have hManSt : st.resManFinal =
      if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits := by
    rw [hstManC, hman_eq]
    simp only [hcarry_u, Bool.false_eq_true, ite_false]
    rw [hManR]
    simp [hinc_u]
  have hcloseExpEq : close.resExp = w.exp := by
    have h := FAddV6.closeResExp_eq_closeWide f hf a b hle hsub rm hbit2
    have hw' : (FAddV4.closeWide f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d).exp =
        w.exp := by
      rw [← hw]
    simpa [s, close, s3] using h.trans hw'
  have hExpAdjInt : st.expAdj.toInt = w.exp.toInt := by
    rw [hstExpC]
    rw [toInt_signExtend_of_le (w := f.eBits + 1) (v := f.eBits + 2)
      (by omega) (by omega)]
    rw [hcloseExpEq]
  have hExpAdj : st.expAdj.toInt =
      w.exp.toInt + (if FAddV4.roundCarry f rm u then 1 else 0) := by
    rw [hcarry_u]
    simpa using hExpAdjInt
  have hOverflowEq : FAddV6.finiteOverflow f st = FAddV5.finiteOverflow f rm u w := by
    unfold FAddV6.finiteOverflow FAddV5.finiteOverflow
    dsimp only
    rw [hExpAdjInt, hcarry_u]
    simp
  exact FAddV6.finite_correct_of_state f hf a b ha hb rm u w U R q st
    hV hR hq_u hWexp_w hSign_u hrb_u hsb_u rfl rfl
    hSignSt hRoundSt hStickySt hOverflowEq hExpAdj hManSt

theorem FAddV3.close_sign_eq_formula (f : Format) (rm : RoundingMode)
    (signX subtract : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat) :
    (FAddV3.close f rm signX subtract expY manX manY d).sign =
      if ((FAddV3.closeSumAbsolute f manX manY subtract d).toNat == 0) then
        (subtract && decide (rm = RoundingMode.RDN))
      else (signX != FAddV3.closeSumNegative f manX manY subtract d) := by
  unfold FAddV3.close
  dsimp only
  by_cases hz : ((FAddV3.closeSumAbsolute f manX manY subtract d).toNat == 0) = true
  · simp [hz]
  · have hzf : ((FAddV3.closeSumAbsolute f manX manY subtract d).toNat == 0) = false := by
      cases h : ((FAddV3.closeSumAbsolute f manX manY subtract d).toNat == 0) <;> simp_all
    simp only [hzf, Bool.false_eq_true, ite_false]
    split
    · simp
    · split
      · simp
      · split
        · simp
        · simp

theorem FAddV6.close_unrounded_sign_eq_resultSign (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode) :
    (FAddV3.unrounded f rm a b).sign = FAddV3.resultSign f a b rm := by
  have hnotfar : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by omega
  have hclose := FAddV3.close_sign_eq_formula f rm
    (FAddV3.sortOperands f a b).signX (FAddV3.sortOperands f a b).subtract
    (FAddV3.sortOperands f a b).expY (FAddV3.sortOperands f a b).manX
    (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).d
  have hres := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
  have hu : FAddV3.unrounded f rm a b =
      FAddV3.close f rm (FAddV3.sortOperands f a b).signX
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).expY
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).d := by
    simp [FAddV3.unrounded, hnotfar]
  rw [hu, hclose]
  exact hres.symm

theorem FAddV6.close_zero_fields (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat)
    (hzero : (FAddV3.closeSumAbsolute f manX manY true d).toNat = 0) :
    (FAddV3.close f rm signX true expY manX manY d).man = BitVec.ofNat f.mBits 0 ∧
      (FAddV3.close f rm signX true expY manX manY d).roundBit = false ∧
      (FAddV3.close f rm signX true expY manX manY d).stickyBit = false := by
  have hzbool : ((FAddV3.closeSumAbsolute f manX manY true d).toNat == 0) = true := by
    rw [hzero]
    rfl
  unfold FAddV3.close
  simp only [hzbool]
  simp



theorem FAddV6.close_zero_finite_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true)
    (hzero : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).toNat = 0)
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  let s3 := FAddV3.sortOperands f a b
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  have hstep := FAddV6.step3_eq_close_of_subtract f a b hle hsub rm
  dsimp only at hstep
  obtain ⟨_, hstSign0, hstMan0, hstExp0, hstRound0, hstSticky0⟩ := hstep
  have hstSignC : st.resSign = close.resSign := by
    simpa [s, far, close, st] using hstSign0
  have hstManC : st.resManFinal = close.resMan := by
    simpa [s, far, close, st] using hstMan0
  have hstExpC : st.expAdj = BitVec.signExtend (f.eBits + 2) close.resExp := by
    simpa [s, far, close, st] using hstExp0
  have hstRoundC : st.roundBitAfterShift = close.roundBitAfterShift := by
    simpa [s, far, close, st] using hstRound0
  have hstStickyC : st.stickyBitAfterShift = close.stickyBitAfterShift := by
    simpa [s, far, close, st] using hstSticky0
  have hle3 : s3.d ≤ 1 := by simpa [s3] using hle
  have hs_sub : s.subtract = true := by simpa [s] using hsub
  have hsub3 : s3.subtract = true := by
    rw [← FAddV6.step1_subtract f a b]
    exact hs_sub
  have hnotfar : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by omega
  have hu : u = FAddV3.close f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d := by
    simp [u, FAddV3.unrounded, hnotfar, s3]
  have huTrue : u = FAddV3.close f rm s3.signX true s3.expY s3.manX s3.manY s3.d := by
    simp [hu, hsub3]
  have hw : w = FAddV4.closeWide f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d := by
    simp [w, FAddV4.unrounded, hnotfar, s3]
  let A3T := FAddV3.closeSumAbsolute f s3.manX s3.manY true s3.d
  have hzeroT : A3T.toNat = 0 := by
    simpa [A3T, s3, hsub3] using hzero
  have hzfields := FAddV6.close_zero_fields f rm s3.signX s3.expY s3.manX s3.manY s3.d hzeroT
  have huManZero : u.man = BitVec.ofNat f.mBits 0 := by
    rw [huTrue]
    exact hzfields.1
  have huSign : u.sign = FAddV3.resultSign f a b rm := by
    simpa [u] using FAddV6.close_unrounded_sign_eq_resultSign f hf a b ha hb hle rm
  have hWexp_w : w.exp.toInt = -(f.bias : Int) := by
    obtain ⟨_, hWexp, _, _⟩ := FAddV4.close_zero_state_global f hf a b ha hb hle rm hzero
    simpa [w] using hWexp
  obtain ⟨hMag0, _, hrb0, hsb0⟩ :=
    FAddV4.close_zero_state_global f hf a b ha hb hle rm hzero
  have hrb_u : u.roundBit = false := by simpa [u] using hrb0
  have hsb_u : u.stickyBit = false := by simpa [u] using hsb0
  have hVlt : FAddV3.resultMagnitude f a b < 2 ^ f.mBits := by
    rw [hMag0]
    exact Nat.two_pow_pos f.mBits
  have hUman : u.man.toNat = FAddV3.resultMagnitude f a b := by
    rw [huManZero, BitVec.toNat_ofNat, hMag0]
    simp
  have hzeroV6 : FAddV6.closeSumIsZero f s = true := by
    have hiff := FAddV6.closeSumIsZero_iff_v3 f hf a b hle hsub
    have h' : FAddV6.closeSumIsZero f (FAddV6.step1 f a b) = true := hiff.mpr hzero
    simpa [s] using h'
  have htop2 : (FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d).getLsbD
      (f.mBits + 2) = false := by
    have h := FAddV6.closeSumTop2_false_of_subtract f hf a b hle
    simpa [s3, hsub3] using h
  have hcloseMan : close.resMan = BitVec.ofNat f.mBits 0 := by
    dsimp [close, FAddV6.step2Close, FAddV6.closeResMan]
    simp [hzeroV6]
  have hcloseSign := FAddV6.close_resSign_eq_resultSign f hf a b ha hb hle hsub rm
  have hcs_eq : close.resSign = FAddV3.resultSign f a b rm := by
    simpa [s, close] using hcloseSign
  have hSignSt : st.resSign = u.sign := by
    rw [hstSignC, hcs_eq, huSign]
  have hcloseRound : close.roundBitAfterShift = false := by
    dsimp [close, FAddV6.step2Close, FAddV6.closeRoundBitAfterShift]
    simp [hzeroV6]
  have hRoundSt : st.roundBitAfterShift = u.roundBit := by
    rw [hstRoundC, hcloseRound, hrb_u]
  have hcloseSticky : close.stickyBitAfterShift = false := rfl
  have hStickySt : st.stickyBitAfterShift = u.stickyBit := by
    rw [hstStickyC, hcloseSticky, hsb_u]
  have hcarry_u : FAddV4.roundCarry f rm u = false :=
    FAddV4.roundCarry_false f rm u hrb_u hsb_u
  have hinc_u : FAddV4.roundIncrement f rm u = false := by
    have hlogic := FAddV6.roundingLogic_false_of_round_sticky_false rm u.sign
      (u.man.getLsbD 0)
    simpa [FAddV4.roundIncrement, hrb_u, hsb_u] using hlogic
  have hcarryHyp : (BitVec.zeroExtend (f.mBits + 1) u.man +
      BitVec.ofNat (f.mBits + 1)
        (if FAddV4.roundIncrement f rm u then 1 else 0)).getLsbD f.mBits = false := by
    simpa [FAddV4.roundCarry] using hcarry_u
  have hManR := FAddV6.extract_rounded_man_eq f hf u.man
    (FAddV4.roundIncrement f rm u) hcarryHyp
  have hManSt : st.resManFinal =
      if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits := by
    rw [hstManC, hcloseMan]
    simp only [hcarry_u, Bool.false_eq_true, ite_false]
    rw [hManR]
    simp [hinc_u, huManZero]
  have hcloseExpEq : close.resExp = w.exp := by
    have h := FAddV6.closeResExp_eq_closeWide f hf a b hle hsub rm htop2
    have hw' : (FAddV4.closeWide f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d).exp =
        w.exp := by
      rw [← hw]
    simpa [s, close, s3] using h.trans hw'
  have hExpAdjInt : st.expAdj.toInt = w.exp.toInt := by
    rw [hstExpC]
    rw [toInt_signExtend_of_le (w := f.eBits + 1) (v := f.eBits + 2)
      (by omega) (by omega)]
    rw [hcloseExpEq]
  have hExpAdj : st.expAdj.toInt =
      w.exp.toInt + (if FAddV4.roundCarry f rm u then 1 else 0) := by
    rw [hcarry_u]
    simpa using hExpAdjInt
  have hOverflowEq : FAddV6.finiteOverflow f st = FAddV5.finiteOverflow f rm u w := by
    unfold FAddV6.finiteOverflow FAddV5.finiteOverflow
    dsimp only
    rw [hExpAdjInt, hcarry_u]
    simp
  exact FAddV6.finite_correct_of_exact_state f hf a b ha hb rm u w st
    hWexp_w hrb_u hsb_u huSign hVlt hUman rfl rfl
    hSignSt hRoundSt hStickySt hOverflowEq hExpAdj hManSt


theorem FAddV6.close_subnormal_fields (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat)
    (hzero : (FAddV3.closeSumAbsolute f manX manY true d).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY true d).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY true d).getLsbD (f.mBits + 1) = false)
    (hout : FAddV3.closeOutputSubnormal f expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f manX manY true d)) = true) :
    (FAddV3.close f rm signX true expY manX manY d).man =
        FAddV3.closeSubnormalMan f
          (FAddV3.closeSumAbsolute f manX manY true d).toNat
          (FAddV3.closeLeftShift f expY) ∧
      (FAddV3.close f rm signX true expY manX manY d).roundBit = false ∧
      (FAddV3.close f rm signX true expY manX manY d).stickyBit = false := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY true d).toNat == 0) = false := by
    cases h : ((FAddV3.closeSumAbsolute f manX manY true d).toNat == 0)
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  unfold FAddV3.close
  simp only [hzfalse, hbit2, hbit1, hout,
    Bool.false_eq_true, ite_false, ite_true]
  simp


theorem FAddV6.close_subnormal_finite_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true)
    (hnonzero : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 1) = false)
    (hout : FAddV3.closeOutputSubnormal f (FAddV3.sortOperands f a b).expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f
        (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d)) = true)
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  let s3 := FAddV3.sortOperands f a b
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  have hstep := FAddV6.step3_eq_close_of_subtract f a b hle hsub rm
  dsimp only at hstep
  obtain ⟨_, hstSign0, hstMan0, hstExp0, hstRound0, hstSticky0⟩ := hstep
  have hstSignC : st.resSign = close.resSign := by
    simpa [s, far, close, st] using hstSign0
  have hstManC : st.resManFinal = close.resMan := by
    simpa [s, far, close, st] using hstMan0
  have hstExpC : st.expAdj = BitVec.signExtend (f.eBits + 2) close.resExp := by
    simpa [s, far, close, st] using hstExp0
  have hstRoundC : st.roundBitAfterShift = close.roundBitAfterShift := by
    simpa [s, far, close, st] using hstRound0
  have hstStickyC : st.stickyBitAfterShift = close.stickyBitAfterShift := by
    simpa [s, far, close, st] using hstSticky0
  have hle3 : s3.d ≤ 1 := by simpa [s3] using hle
  have hs_sub : s.subtract = true := by simpa [s] using hsub
  have hsub3 : s3.subtract = true := by
    rw [← FAddV6.step1_subtract f a b]
    exact hs_sub
  have hnotfar : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by omega
  have hu : u = FAddV3.close f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d := by
    simp [u, FAddV3.unrounded, hnotfar, s3]
  have huTrue : u = FAddV3.close f rm s3.signX true s3.expY s3.manX s3.manY s3.d := by
    simp [hu, hsub3]
  have hw : w = FAddV4.closeWide f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d := by
    simp [w, FAddV4.unrounded, hnotfar, s3]
  let A3T := FAddV3.closeSumAbsolute f s3.manX s3.manY true s3.d
  have hnonzeroT : A3T.toNat ≠ 0 := by
    simpa [A3T, s3, hsub3] using hnonzero
  have hbit2T : A3T.getLsbD (f.mBits + 2) = false := by
    simpa [A3T, s3, hsub3] using hbit2
  have hbit1T : A3T.getLsbD (f.mBits + 1) = false := by
    simpa [A3T, s3, hsub3] using hbit1
  have houtT : FAddV3.closeOutputSubnormal f s3.expY
      (FAddV3.closeLeadingZeros f A3T) = true := by
    simpa [A3T, s3, hsub3] using hout
  have hzeroV6 : FAddV6.closeSumIsZero f s = false := by
    have hiff := FAddV6.closeSumIsZero_iff_v3 f hf a b hle hsub
    have hnot0 : ¬ (FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d).toNat = 0 := by
      simpa [hsub3] using hnonzeroT
    have hnot : ¬ FAddV6.closeSumIsZero f (FAddV6.step1 f a b) = true := by
      intro h
      exact hnot0 (hiff.mp h)
    have hnot' : ¬ FAddV6.closeSumIsZero f s = true := by simpa [s] using hnot
    cases h : FAddV6.closeSumIsZero f s
    · rfl
    · exact absurd h hnot'
  have hTopOneV6 : FAddV6.closeTopOne f s = false := by
    have h := FAddV6.closeTopOne_eq_v3 f hf a b hle hsub
    have h' : FAddV6.closeTopOne f (FAddV6.step1 f a b) = false := by
      rw [h, hbit1]
    simpa [s] using h'
  have hOutV6 : FAddV6.closeOutputSubnormal f s = true := by
    have h := FAddV6.closeOutputSubnormal_eq_v3 f hf a b hle hsub
    have h' : FAddV6.closeOutputSubnormal f (FAddV6.step1 f a b) = true := by
      rw [h, hout]
    simpa [s] using h'
  have hfields := FAddV6.close_subnormal_fields f rm s3.signX s3.expY s3.manX s3.manY s3.d
    hnonzeroT hbit2T hbit1T houtT
  have hman_u : u.man = FAddV3.closeSubnormalMan f A3T.toNat
      (FAddV3.closeLeftShift f s3.expY) := by
    rw [huTrue]
    exact hfields.1
  have hround_u : u.roundBit = false := by
    rw [huTrue]
    exact hfields.2.1
  have hsticky_u : u.stickyBit = false := by
    rw [huTrue]
    exact hfields.2.2
  have hAbsEqT : (FAddV6.closeSumAbsolute f s).toNat = A3T.toNat := by
    have h := FAddV6.closeSumAbsolute_toNat_eq_v3 f hf a b hle hsub
    simpa [A3T, s3, hsub3, s] using h
  obtain ⟨hVlt, hWexp, hrb, hsb⟩ :=
    FAddV4.close_subnormal_state_global f hf a b ha hb hle rm
      hnonzero hbit2 hbit1 hout
  have hSign_u : u.sign = FAddV3.resultSign f a b rm := by
    simpa [u] using FAddV6.close_unrounded_sign_eq_resultSign f hf a b ha hb hle rm
  have hWexp_w : w.exp.toInt = -(f.bias : Int) := by simpa [w] using hWexp
  have hrb_u : u.roundBit = false := by simpa [u] using hrb
  have hsb_u : u.stickyBit = false := by simpa [u] using hsb
  have hYlo : f.eMin ≤ s3.expY.toInt := by
    simpa [s3] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s3.expY.toInt ≤ f.eMax := by
    simpa [s3] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hexpY : s.expYActual = s3.expY := by
    simpa [s, s3] using FAddV6.step1_expY f a b
  have hMag0 := FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
  have hMag : FAddV3.resultMagnitude f a b =
      A3T.toNat * 2 ^ FAddV3.scaleActual f s3.expY := by
    simpa [A3T, s3, hsub3] using hMag0
  have hleft : FAddV3.closeLeftShift f s3.expY = FAddV3.scaleActual f s3.expY := by
    dsimp [FAddV3.closeLeftShift, FAddV3.scaleActual]
    exact FAddV3.close_leftShift_toNat f hf s3.expY hYlo hYhi
  have hUman : u.man.toNat = FAddV3.resultMagnitude f a b := by
    rw [hman_u]
    unfold FAddV3.closeSubnormalMan
    rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq, hleft, ← hMag]
    rw [Nat.mod_eq_of_lt hVlt, Nat.mod_eq_of_lt hVlt]
  have hcloseMan : close.resMan =
      FAddV3.closeSubnormalMan f (FAddV6.closeSumAbsolute f s).toNat
        (FAddV3.closeLeftShift f s.expYActual) := by
    dsimp [close, FAddV6.step2Close, FAddV6.closeResMan]
    simp [hzeroV6, hTopOneV6, hOutV6]
  have hman_eq : close.resMan = u.man := by
    rw [hcloseMan, hman_u, hAbsEqT, hexpY]
  have hcloseSign := FAddV6.close_resSign_eq_resultSign f hf a b ha hb hle hsub rm
  have hcs_eq : close.resSign = FAddV3.resultSign f a b rm := by
    simpa [s, close] using hcloseSign
  have hSignSt : st.resSign = u.sign := by
    rw [hstSignC, hcs_eq, hSign_u]
  have hcloseRound : close.roundBitAfterShift = false := by
    dsimp [close, FAddV6.step2Close, FAddV6.closeRoundBitAfterShift]
    simp [hzeroV6, hTopOneV6]
  have hRoundSt : st.roundBitAfterShift = u.roundBit := by
    rw [hstRoundC, hcloseRound, hrb_u]
  have hcloseSticky : close.stickyBitAfterShift = false := rfl
  have hStickySt : st.stickyBitAfterShift = u.stickyBit := by
    rw [hstStickyC, hcloseSticky, hsb_u]
  have hcarry_u : FAddV4.roundCarry f rm u = false :=
    FAddV4.roundCarry_false f rm u hrb_u hsb_u
  have hinc_u : FAddV4.roundIncrement f rm u = false := by
    have hlogic := FAddV6.roundingLogic_false_of_round_sticky_false rm u.sign
      (u.man.getLsbD 0)
    simpa [FAddV4.roundIncrement, hrb_u, hsb_u] using hlogic
  have hcarryHyp : (BitVec.zeroExtend (f.mBits + 1) u.man +
      BitVec.ofNat (f.mBits + 1)
        (if FAddV4.roundIncrement f rm u then 1 else 0)).getLsbD f.mBits = false := by
    simpa [FAddV4.roundCarry] using hcarry_u
  have hManR := FAddV6.extract_rounded_man_eq f hf u.man
    (FAddV4.roundIncrement f rm u) hcarryHyp
  have hManSt : st.resManFinal =
      if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits := by
    rw [hstManC, hman_eq]
    simp only [hcarry_u, Bool.false_eq_true, ite_false]
    rw [hManR]
    simp [hinc_u]
  have hcloseExpEq : close.resExp = w.exp := by
    have h := FAddV6.closeResExp_eq_closeWide f hf a b hle hsub rm hbit2
    have hw' : (FAddV4.closeWide f rm s3.signX s3.subtract s3.expY s3.manX s3.manY s3.d).exp =
        w.exp := by
      rw [← hw]
    simpa [s, close, s3] using h.trans hw'
  have hExpAdjInt : st.expAdj.toInt = w.exp.toInt := by
    rw [hstExpC]
    rw [toInt_signExtend_of_le (w := f.eBits + 1) (v := f.eBits + 2)
      (by omega) (by omega)]
    rw [hcloseExpEq]
  have hExpAdj : st.expAdj.toInt =
      w.exp.toInt + (if FAddV4.roundCarry f rm u then 1 else 0) := by
    rw [hcarry_u]
    simpa using hExpAdjInt
  have hOverflowEq : FAddV6.finiteOverflow f st = FAddV5.finiteOverflow f rm u w := by
    unfold FAddV6.finiteOverflow FAddV5.finiteOverflow
    dsimp only
    rw [hExpAdjInt, hcarry_u]
    simp
  exact FAddV6.finite_correct_of_exact_state f hf a b ha hb rm u w st
    hWexp_w hrb_u hsb_u hSign_u hVlt hUman rfl rfl
    hSignSt hRoundSt hStickySt hOverflowEq hExpAdj hManSt

theorem FAddV6.close_finite_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV6.step1 f a b).subtract = true) (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  let s3 := FAddV3.sortOperands f a b
  let A3 := FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d
  have hsub3 : s3.subtract = true := by
    have hs : (FAddV6.step1 f a b).subtract = true := hsub
    rw [← FAddV6.step1_subtract f a b]
    exact hs
  have hbit2 : A3.getLsbD (f.mBits + 2) = false := by
    have h := FAddV6.closeSumTop2_false_of_subtract f hf a b hle
    simpa [A3, s3, hsub3] using h
  by_cases hzero : A3.toNat = 0
  · exact FAddV6.close_zero_finite_correct f hf a b ha hb hle hsub hzero rm
  · have hnonzero : A3.toNat ≠ 0 := hzero
    by_cases hbit1 : A3.getLsbD (f.mBits + 1) = true
    · exact FAddV6.close_top1_finite_correct f hf a b ha hb hle hsub hbit2 hbit1 rm
    · have hbit1false : A3.getLsbD (f.mBits + 1) = false := by
        cases h : A3.getLsbD (f.mBits + 1)
        · rfl
        · exact absurd h hbit1
      by_cases hout : FAddV3.closeOutputSubnormal f s3.expY
          (FAddV3.closeLeadingZeros f A3) = true
      · exact FAddV6.close_subnormal_finite_correct f hf a b ha hb hle hsub
          hnonzero hbit2 hbit1false hout rm
      · have hnotout : FAddV3.closeOutputSubnormal f s3.expY
            (FAddV3.closeLeadingZeros f A3) = false := by
          cases h : FAddV3.closeOutputSubnormal f s3.expY (FAddV3.closeLeadingZeros f A3)
          · rfl
          · exact absurd h hout
        exact FAddV6.close_normal_finite_correct f hf a b ha hb hle hsub
          hnonzero hbit2 hbit1false hnotout rm

theorem FAddV6.farSum_toNat_of_add_small (f : Format)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat) :
    (FAddV3.farSum f manX manY false d).toNat =
      manX.toNat + manY.toNat / 2 ^ d := by
  let w := f.mBits + 2
  let X := BitVec.zeroExtend w manX
  let Y := FAddV3.manYAfterShift f manY false d
  have hX : X.toNat = manX.toNat := by
    dsimp [X, w]
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have h := manX.isLt
    have hpow : 2 ^ (f.mBits + 1) ≤ 2 ^ (f.mBits + 2) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.mBits + 1 ≤ f.mBits + 2)
    omega
  have hY : Y.toNat = manY.toNat / 2 ^ d := by
    dsimp [Y]
    unfold FAddV3.manYAfterShift FAddV3.manYSigned
    simp only [Bool.false_eq_true, ite_false]
    let Z := BitVec.zeroExtend w manY
    have hZtoNat : Z.toNat = manY.toNat := by
      dsimp [Z, w]
      rw [BitVec.toNat_setWidth]
      apply Nat.mod_eq_of_lt
      have h := manY.isLt
      have hpow : 2 ^ (f.mBits + 1) ≤ 2 ^ (f.mBits + 2) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.mBits + 1 ≤ f.mBits + 2)
      omega
    have hZmsb : Z.msb = false := by
      rw [BitVec.msb_eq_decide]
      have hwsub : (f.mBits + 2) - 1 = f.mBits + 1 := by omega
      rw [hwsub]
      have hnot : ¬ 2 ^ (f.mBits + 1) ≤ Z.toNat := by
        rw [hZtoNat]
        omega
      simp [hnot]
    change (BitVec.sshiftRight Z d).toNat = manY.toNat / 2 ^ d
    rw [BitVec.toNat_sshiftRight, hZmsb, hZtoNat]
    simp [Nat.shiftRight_eq_div_pow]
  have hsumlt : X.toNat + Y.toNat < 2 ^ w := by
    rw [hX, hY]
    have hx := manX.isLt
    have hy := manY.isLt
    have hdivle : manY.toNat / 2 ^ d ≤ manY.toNat := Nat.div_le_self _ _
    have hw : 2 ^ w = 2 * 2 ^ (f.mBits + 1) := by
      dsimp [w]
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  unfold FAddV3.farSum
  have hXeq : BitVec.zeroExtend (f.mBits + 2) manX = X := rfl
  have hYeq : FAddV3.manYAfterShift f manY false d = Y := rfl
  rw [hXeq, hYeq, BitVec.toNat_add_of_lt hsumlt, hX, hY]

theorem FAddV6.closeSumAbsolute_toNat_of_add_small (f : Format)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat) (hd : d ≤ 1) :
    (FAddV3.closeSumAbsolute f manX manY false d).toNat =
      manX.toNat * 2 ^ d + manY.toNat := by
  have hS := FAddV3.closeSum_toInt f manX manY false d hd
  simp only [Bool.false_eq_true, ite_false] at hS
  have hAbs := FAddV3.closeSumAbsolute_toNat f manX manY false d hd
  rw [hAbs, hS]
  have hcast : ((manX.toNat : Int) * 2 ^ d + (manY.toNat : Int)) =
      ((manX.toNat * 2 ^ d + manY.toNat : Nat) : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    simp
  rw [hcast, Int.natAbs_natCast]

theorem FAddV6.farGuardBit_toNat_mod_of_add_small (f : Format)
    (manY : BitVec (f.mBits + 1)) (d : Nat) (hd : d ≤ 1) :
    (if FAddV3.farGuardBit f (FAddV3.manYSigned f manY false) d then 1 else 0) =
      manY.toNat % 2 ^ d := by
  have hd01 : d = 0 ∨ d = 1 := by omega
  rcases hd01 with rfl | rfl
  · simp [FAddV3.farGuardBit, Nat.mod_one]
  · have hle : 1 ≤ f.mBits + 2 := by omega
    have hguard : FAddV3.farGuardBit f (FAddV3.manYSigned f manY false) 1 =
        (BitVec.zeroExtend (f.mBits + 2) manY).getLsbD 0 := by
      unfold FAddV3.farGuardBit FAddV3.manYSigned
      simp only [Nat.one_ne_zero, hle, Nat.sub_self, Bool.false_eq_true,
        ite_false, ite_true]
    rw [hguard]
    have hbit : (BitVec.zeroExtend (f.mBits + 2) manY).getLsbD 0 =
        manY.getLsbD 0 := by
      rw [getLsbD_zero_decide, getLsbD_zero_decide]
      have hto : (BitVec.zeroExtend (f.mBits + 2) manY).toNat = manY.toNat := by
        rw [BitVec.toNat_setWidth]
        apply Nat.mod_eq_of_lt
        have h := manY.isLt
        have hpow : 2 ^ (f.mBits + 1) ≤ 2 ^ (f.mBits + 2) :=
          Nat.pow_le_pow_right (by omega : 0 < 2)
            (by omega : f.mBits + 1 ≤ f.mBits + 2)
        omega
      rw [hto]
    rw [hbit, getLsbD_zero_decide manY]
    have hmodlt : manY.toNat % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h : manY.toNat % 2 = 1
    · simp [h]
    · have h0 : manY.toNat % 2 = 0 := by omega
      simp [h0]

theorem FAddV6.closeSum_eq_farSum_of_add_small (f : Format)
    (manX manY : BitVec (f.mBits + 1)) (d : Nat) (hd : d ≤ 1) :
    (FAddV3.closeSumAbsolute f manX manY false d).toNat =
      2 ^ d * (FAddV3.farSum f manX manY false d).toNat +
        (if FAddV3.farGuardBit f (FAddV3.manYSigned f manY false) d then 1 else 0) := by
  rw [FAddV6.closeSumAbsolute_toNat_of_add_small f manX manY d hd,
    FAddV6.farSum_toNat_of_add_small f manX manY d,
    FAddV6.farGuardBit_toNat_mod_of_add_small f manY d hd]
  have hdecomp := Nat.div_add_mod manY.toNat (2 ^ d)
  calc
    manX.toNat * 2 ^ d + manY.toNat =
        manX.toNat * 2 ^ d +
          (2 ^ d * (manY.toNat / 2 ^ d) + manY.toNat % 2 ^ d) := by
      rw [hdecomp]
    _ = 2 ^ d * (manX.toNat + manY.toNat / 2 ^ d) + manY.toNat % 2 ^ d := by
      rw [Nat.mul_add, Nat.mul_comm (2 ^ d) manX.toNat]
      ac_rfl

theorem FAddV6.step3_eq_far_of_add (f : Format)
    (a b : BitVec f.width)
    (hsub : (FAddV6.step1 f a b).subtract = false) (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    st.useFar = true ∧
      st.resSign = far.resSign ∧
      st.resManFinal = far.resManFinal ∧
      st.expAdj = far.expAdj ∧
      st.roundBitAfterShift = far.roundBitAfterShift ∧
      st.stickyBitAfterShift = far.stickyBitAfterShift := by
  intro s far close st
  have hsubS : s.subtract = false := by simpa [s] using hsub
  have huseFar : (decide (2 ≤ s.expDiff.toNat) || !s.subtract) = true := by
    simp [hsubS]
  simp [st, FAddV6.step3, huseFar]

theorem FAddV3.manActualOf_ge_two_pow_of_notSubnormal (f : Format)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (h : FAddV3.isSubnormalField f e m = false) :
    2 ^ f.mBits ≤ (FAddV3.manActualOf f e m).toNat := by
  rw [FAddV3.manActualOf_toNat]
  simp [h]

theorem FAddV3.isSubnormalField_eq_false_of_exp_ne_zero (f : Format)
    (e : BitVec f.eBits) (m : BitVec f.mBits) (h : e.toNat ≠ 0) :
    FAddV3.isSubnormalField f e m = false := by
  unfold FAddV3.isSubnormalField
  simp [h]

theorem FAddV3.isSubnormalField_eq_true_of_exp_zero (f : Format)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x)
    (he : (f.expField x).toNat = 0) :
    FAddV3.isSubnormalField f (f.expField x) (f.manField x) = true := by
  unfold FAddV3.isSubnormalField
  have hman : (f.manField x).toNat ≠ 0 := by
    rcases hx.2 with h | h
    · exact (h he).elim
    · exact h
  simp [he, hman]

theorem FAddV3.sortOperands_d_eq_zero_of_bothSubnormal (f : Format)
    (a b : BitVec f.width)
    (haSub : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true)
    (hbSub : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true) :
    (FAddV3.sortOperands f a b).d = 0 := by
  have hx : (FAddV3.sortOperands f a b).expX =
      (FAddV3.sortOperands f a b).expY := by
    dsimp [FAddV3.sortOperands]
    split <;> simp [FAddV3.expActualOf, haSub, hbSub]
  have hd : (FAddV3.sortOperands f a b).d =
      ((FAddV3.sortOperands f a b).expX -
        (FAddV3.sortOperands f a b).expY).toNat := rfl
  rw [hd, hx]
  simp

theorem FAddV6.farSum_ge_two_pow_of_add_small_notBoth (f : Format)
    (a b : BitVec f.width) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hnotboth : ¬ (FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true ∧
      FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true)) :
    2 ^ f.mBits ≤ (FAddV3.farSum f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY false (FAddV3.sortOperands f a b).d).toNat := by
  let s := FAddV3.sortOperands f a b
  change 2 ^ f.mBits ≤ (FAddV3.farSum f s.manX s.manY false s.d).toNat
  have hleS : s.d ≤ 1 := by simpa [s] using hle
  have hsum := FAddV6.farSum_toNat_of_add_small f s.manX s.manY s.d
  have hd01 : s.d = 0 ∨ s.d = 1 := by omega
  by_cases hlt : f.expField a < f.expField b
  · have hmanX : s.manX = FAddV3.manActualOf f (f.expField b) (f.manField b) := by
      dsimp [s]
      rw [FAddV3.sortOperands_manX]
      simp [hlt]
    have hmanY : s.manY = FAddV3.manActualOf f (f.expField a) (f.manField a) := by
      dsimp [s]
      rw [FAddV3.sortOperands_manY]
      simp [hlt]
    rcases hd01 with hd0 | hd1
    · rw [hsum, hd0]
      by_cases hB : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true
      · have hAfalse : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = false := by
          cases hA : FAddV3.isSubnormalField f (f.expField a) (f.manField a)
          · rfl
          · exact absurd ⟨hA, hB⟩ hnotboth
        have hgeY : 2 ^ f.mBits ≤ s.manY.toNat := by
          rw [hmanY]
          exact FAddV3.manActualOf_ge_two_pow_of_notSubnormal f _ _ hAfalse
        simp only [Nat.pow_zero, Nat.div_one]
        omega
      · have hBfalse : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = false := by
          cases h : FAddV3.isSubnormalField f (f.expField b) (f.manField b)
          · rfl
          · exact absurd h hB
        have hgeX : 2 ^ f.mBits ≤ s.manX.toNat := by
          rw [hmanX]
          exact FAddV3.manActualOf_ge_two_pow_of_notSubnormal f _ _ hBfalse
        simp only [Nat.pow_zero, Nat.div_one]
        omega
    · rw [hsum, hd1]
      have hltNat : (f.expField a).toNat < (f.expField b).toNat := BitVec.lt_def.mp hlt
      have hBexp : (f.expField b).toNat ≠ 0 := by omega
      have hBfalse : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = false :=
        FAddV3.isSubnormalField_eq_false_of_exp_ne_zero f _ _ hBexp
      have hgeX : 2 ^ f.mBits ≤ s.manX.toNat := by
        rw [hmanX]
        exact FAddV3.manActualOf_ge_two_pow_of_notSubnormal f _ _ hBfalse
      simp only [Nat.pow_one]
      omega
  · have hmanX : s.manX = FAddV3.manActualOf f (f.expField a) (f.manField a) := by
      dsimp [s]
      rw [FAddV3.sortOperands_manX]
      simp [hlt]
    have hmanY : s.manY = FAddV3.manActualOf f (f.expField b) (f.manField b) := by
      dsimp [s]
      rw [FAddV3.sortOperands_manY]
      simp [hlt]
    rcases hd01 with hd0 | hd1
    · rw [hsum, hd0]
      by_cases hA : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true
      · have hBfalse : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = false := by
          cases hB : FAddV3.isSubnormalField f (f.expField b) (f.manField b)
          · rfl
          · exact absurd ⟨hA, hB⟩ hnotboth
        have hgeY : 2 ^ f.mBits ≤ s.manY.toNat := by
          rw [hmanY]
          exact FAddV3.manActualOf_ge_two_pow_of_notSubnormal f _ _ hBfalse
        simp only [Nat.pow_zero, Nat.div_one]
        omega
      · have hAfalse : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = false := by
          cases hA' : FAddV3.isSubnormalField f (f.expField a) (f.manField a)
          · rfl
          · exact absurd hA' hA
        have hgeX : 2 ^ f.mBits ≤ s.manX.toNat := by
          rw [hmanX]
          exact FAddV3.manActualOf_ge_two_pow_of_notSubnormal f _ _ hAfalse
        simp only [Nat.pow_zero, Nat.div_one]
        omega
    · rw [hsum, hd1]
      have hAfalse : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = false := by
        by_cases hA : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true
        · exfalso
          have heA : (f.expField a).toNat = 0 := by
            unfold FAddV3.isSubnormalField at hA
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
            exact hA.1
          have hnotltNat : ¬ (f.expField a).toNat < (f.expField b).toNat := by
            intro h
            exact hlt (BitVec.lt_def.mpr h)
          have heB : (f.expField b).toNat = 0 := by omega
          have hBsub : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true :=
            FAddV3.isSubnormalField_eq_true_of_exp_zero f b hb heB
          have hd0 := FAddV3.sortOperands_d_eq_zero_of_bothSubnormal f a b hA hBsub
          have hd0s : s.d = 0 := by simpa [s] using hd0
          omega
        · cases h : FAddV3.isSubnormalField f (f.expField a) (f.manField a)
          · rfl
          · exact absurd h hA
      have hgeX : 2 ^ f.mBits ≤ s.manX.toNat := by
        rw [hmanX]
        exact FAddV3.manActualOf_ge_two_pow_of_notSubnormal f _ _ hAfalse
      simp only [Nat.pow_one]
      omega

theorem FAddV6.div_two_pow_two_mul_add (n g j : Nat) (hj : 1 ≤ j) (hg : g < 2) :
    (2 * n + g) / 2 ^ j = n / 2 ^ (j - 1) := by
  let r := n % 2 ^ (j - 1)
  let q := n / 2 ^ (j - 1)
  have hdecomp : 2 ^ (j - 1) * q + r = n := Nat.div_add_mod n (2 ^ (j - 1))
  have hrlt : r < 2 ^ (j - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
    have h : 2 ^ j = 2 ^ ((j - 1) + 1) := by
      congr 1
      omega
    rw [h, Nat.pow_succ, Nat.mul_comm]
  have hbound : 2 * r + g < 2 ^ j := by
    rw [hpow]
    omega
  have htwo : 2 * n + g = 2 ^ j * q + (2 * r + g) := by
    calc
      2 * n + g = 2 * (2 ^ (j - 1) * q + r) + g := by rw [hdecomp]
      _ = 2 * (2 ^ (j - 1) * q) + 2 * r + g := by rw [Nat.mul_add]
      _ = (2 * 2 ^ (j - 1)) * q + (2 * r + g) := by
        rw [← Nat.mul_assoc]
        ac_rfl
      _ = 2 ^ j * q + (2 * r + g) := by rw [← hpow]
  rw [htwo, Nat.mul_add_div (by have := Nat.two_pow_pos j; omega)
    q (2 * r + g), Nat.div_eq_of_lt hbound]
  rfl

theorem FAddV6.close_far_bits_of_add_d1 (f : Format)
    (manX manY : BitVec (f.mBits + 1)) :
    let A := FAddV3.closeSumAbsolute f manX manY false 1
    let F := FAddV3.farSum f manX manY false 1
    let G := FAddV3.farGuardBit f (FAddV3.manYSigned f manY false) 1
    A.getLsbD (f.mBits + 2) = F.getLsbD (f.mBits + 1) ∧
      A.getLsbD (f.mBits + 1) = F.getLsbD f.mBits ∧
      A.getLsbD 1 = F.getLsbD 0 ∧
      A.getLsbD 0 = G ∧
      A.extractLsb' 2 f.mBits = F.extractLsb' 1 f.mBits ∧
      A.extractLsb' 1 f.mBits = F.extractLsb' 0 f.mBits := by
  intro A F G
  have hrel := FAddV6.closeSum_eq_farSum_of_add_small f manX manY 1 (by omega)
  have hA : A.toNat = 2 * F.toNat + (if G then 1 else 0) := by
    simpa [A, F, G] using hrel
  have hg : (if G then 1 else 0) < 2 := by
    cases G <;> simp
  have hbit_m2 : A.getLsbD (f.mBits + 2) = F.getLsbD (f.mBits + 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
      BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hA]
    have hdiv := FAddV6.div_two_pow_two_mul_add F.toNat (if G then 1 else 0)
      (f.mBits + 2) (by omega) hg
    have hdiv' : (2 * F.toNat + (if G then 1 else 0)) / 2 ^ (f.mBits + 2) =
        F.toNat / 2 ^ (f.mBits + 1) := by
      simpa [show f.mBits + 2 - 1 = f.mBits + 1 by omega] using hdiv
    rw [hdiv']
  have hbit_m1 : A.getLsbD (f.mBits + 1) = F.getLsbD f.mBits := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
      BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hA]
    have hdiv := FAddV6.div_two_pow_two_mul_add F.toNat (if G then 1 else 0)
      (f.mBits + 1) (by omega) hg
    have hdiv' : (2 * F.toNat + (if G then 1 else 0)) / 2 ^ (f.mBits + 1) =
        F.toNat / 2 ^ f.mBits := by
      simpa [show f.mBits + 1 - 1 = f.mBits by omega] using hdiv
    rw [hdiv']
  have hbit_1 : A.getLsbD 1 = F.getLsbD 0 := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
      BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hA]
    have hdiv := FAddV6.div_two_pow_two_mul_add F.toNat (if G then 1 else 0)
      1 (by omega) hg
    have hdiv' : (2 * F.toNat + (if G then 1 else 0)) / 2 ^ 1 = F.toNat / 1 := by
      simpa using hdiv
    rw [hdiv']
  have hbit_0 : A.getLsbD 0 = G := by
    rw [getLsbD_zero_decide, hA]
    rw [Nat.mul_add_mod]
    rw [Nat.mod_eq_of_lt hg]
    cases G <;> simp
  have hextract_2 : A.extractLsb' 2 f.mBits = F.extractLsb' 1 f.mBits := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hA]
    have hdiv := FAddV6.div_two_pow_two_mul_add F.toNat (if G then 1 else 0)
      2 (by omega) hg
    have hdiv' : (2 * F.toNat + (if G then 1 else 0)) / 2 ^ 2 = F.toNat / 2 ^ 1 := by
      simpa using hdiv
    rw [hdiv']
  have hextract_1 : A.extractLsb' 1 f.mBits = F.extractLsb' 0 f.mBits := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hA]
    have hdiv := FAddV6.div_two_pow_two_mul_add F.toNat (if G then 1 else 0)
      1 (by omega) hg
    have hdiv' : (2 * F.toNat + (if G then 1 else 0)) / 2 ^ 1 = F.toNat / 1 := by
      simpa using hdiv
    rw [hdiv']
  exact ⟨hbit_m2, hbit_m1, hbit_1, hbit_0, hextract_2, hextract_1⟩

theorem FAddV3.manActualOf_pos_of_finiteNonzero (f : Format)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    0 < (FAddV3.manActualOf f (f.expField x) (f.manField x)).toNat := by
  rw [FAddV3.manActualOf_toNat]
  by_cases hsub : FAddV3.isSubnormalField f (f.expField x) (f.manField x) = true
  · have he : (f.expField x).toNat = 0 := by
      unfold FAddV3.isSubnormalField at hsub
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
      exact hsub.1
    have hm : (f.manField x).toNat ≠ 0 := by
      rcases hx.2 with h | h
      · exact (h he).elim
      · exact h
    simp [hsub]
    omega
  · have hsubf : FAddV3.isSubnormalField f (f.expField x) (f.manField x) = false := by
      cases h : FAddV3.isSubnormalField f (f.expField x) (f.manField x) <;> simp_all
    simp [hsubf]
    have hpow := Nat.two_pow_pos f.mBits
    omega

theorem FAddV3.closeLeadingZeros_eq_zero_of_bit_m_true (f : Format)
    (x : BitVec (f.mBits + 3)) (h : x.getLsbD f.mBits = true) :
    FAddV3.closeLeadingZeros f x = 0 := by
  unfold FAddV3.closeLeadingZeros
  have hdec : decide (2 ^ f.mBits ≤ x.toNat % 2 ^ (f.mBits + 1)) = true := by
    rw [← getLsbD_eq_decide_mod x f.mBits]
    exact h
  have hge : 2 ^ f.mBits ≤ x.toNat % 2 ^ (f.mBits + 1) := of_decide_eq_true hdec
  have hlt : x.toNat % 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 1) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow : 1 ≤ 2 ^ f.mBits := Nat.one_le_two_pow
  have hne : x.toNat % 2 ^ (f.mBits + 1) ≠ 0 := by omega
  have hlog : Nat.log2 (x.toNat % 2 ^ (f.mBits + 1)) = f.mBits := by
    rw [Nat.log2_eq_iff hne]
    exact ⟨hge, hlt⟩
  rw [hlog]
  simp

theorem FAddV3.closeOutputSubnormal_false_of_leadingZeros_zero (f : Format) (hf : f.Valid)
    (expY : BitVec f.eBits) (hYlo : f.eMin ≤ expY.toInt)
    (hYhi : expY.toInt ≤ f.eMax) :
    FAddV3.closeOutputSubnormal f expY 0 = false := by
  unfold FAddV3.closeOutputSubnormal
  have h' : (FAddV3.closeExpNorm f expY 0).toInt = expY.toInt := by
    have h := FAddV3.close_expNorm_toInt f hf expY 0 hYlo hYhi (by omega : 0 ≤ f.mBits)
    unfold FAddV3.closeExpNorm
    simpa using h
  have hnot : ¬ (FAddV3.closeExpNorm f expY 0).toInt < f.eMin := by
    rw [h']
    omega
  simp [hnot]

theorem FAddV3.sortOperands_expX_eq_expY_add_d (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FAddV3.sortOperands f a b).expX.toInt =
      (FAddV3.sortOperands f a b).expY.toInt +
        ((FAddV3.sortOperands f a b).d : Int) := by
  let s := FAddV3.sortOperands f a b
  change s.expX.toInt = s.expY.toInt + (s.d : Int)
  have hord : s.expY.toInt ≤ s.expX.toInt := by
    simpa [s] using FAddV3.sortOperands_exp_order f hf a b ha hb
  have hd : s.d = (s.expX.toInt - s.expY.toInt).toNat := by
    simpa [s] using FAddV3.sortOperands_d_eq f hf a b ha hb
  have hnonneg : 0 ≤ s.expX.toInt - s.expY.toInt := by omega
  have hcast : (s.d : Int) = s.expX.toInt - s.expY.toInt := by
    rw [hd]
    exact Int.toNat_of_nonneg hnonneg
  omega

theorem FAddV6.resultSign_eq_signX_of_add_small (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV3.sortOperands f a b).subtract = false) (rm : RoundingMode) :
    FAddV3.resultSign f a b rm = (FAddV3.sortOperands f a b).signX := by
  let s := FAddV3.sortOperands f a b
  have hd : s.d ≤ 1 := by simpa [s] using hle
  have hsubS : s.subtract = false := by simpa [s] using hsub
  have hXpos : 0 < s.manX.toNat := by
    dsimp [s]
    rw [FAddV3.sortOperands_manX]
    split
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f b hb
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f a ha
  have hApos : (FAddV3.closeSumAbsolute f s.manX s.manY false s.d).toNat ≠ 0 := by
    rw [FAddV6.closeSumAbsolute_toNat_of_add_small f s.manX s.manY s.d hd]
    have hpow : 0 < 2 ^ s.d := Nat.two_pow_pos s.d
    have hmul : 0 < s.manX.toNat * 2 ^ s.d := Nat.mul_pos hXpos hpow
    omega
  have hAneq : ((FAddV3.closeSumAbsolute f s.manX s.manY false s.d).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f s.manX s.manY false s.d).toNat == 0
    · rfl
    · exfalso
      exact hApos (by simpa using h)
  have hnegative : FAddV3.closeSumNegative f s.manX s.manY false s.d = false := by
    rw [FAddV3.closeSumNegative_eq]
    have hS := FAddV3.closeSum_toInt f s.manX s.manY false s.d hd
    simp only [Bool.false_eq_true, ite_false] at hS
    have hnonneg : 0 ≤ (FAddV3.closeSum f s.manX s.manY false s.d).toInt := by
      rw [hS]
      have hpow : (0 : Int) ≤ 2 ^ s.d := by exact_mod_cast Nat.zero_le (2 ^ s.d)
      have hX : (0 : Int) ≤ (s.manX.toNat : Int) := by exact_mod_cast Nat.zero_le _
      have hY : (0 : Int) ≤ (s.manY.toNat : Int) := by exact_mod_cast Nat.zero_le _
      exact Int.add_nonneg (Int.mul_nonneg hX hpow) hY
    have hnotlt : ¬ (FAddV3.closeSum f s.manX s.manY false s.d).toInt < 0 := by omega
    simp [hnotlt]
  have hres := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
  have hres' : FAddV3.resultSign f a b rm = s.signX := by
    simpa [s, hAneq, hnegative, hsubS] using hres
  simpa [s] using hres'

theorem FAddV6.farSum_bit_m_of_top_false (f : Format) (F : BitVec (f.mBits + 2))
    (hF : 2 ^ f.mBits ≤ F.toNat) (htop : F.getLsbD (f.mBits + 1) = false) :
    F.getLsbD f.mBits = true := by
  have hlt : F.toNat < 2 ^ (f.mBits + 1) := by
    by_cases hge : 2 ^ (f.mBits + 1) ≤ F.toNat
    · have hb := (getLsbD_eq_true_iff_two_pow_le F (f.mBits + 1) F.isLt).mpr hge
      rw [htop] at hb
      cases hb
    · omega
  exact (getLsbD_eq_true_iff_two_pow_le F f.mBits hlt).mpr hF

theorem FAddV6.close_add_d1_top2_fields (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1))
    (hzero : (FAddV3.closeSumAbsolute f manX manY false 1).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY false 1).getLsbD (f.mBits + 2) = true) :
    (FAddV3.close f rm signX false expY manX manY 1).man =
        (FAddV3.closeSumAbsolute f manX manY false 1).extractLsb' 2 f.mBits ∧
      (FAddV3.close f rm signX false expY manX manY 1).roundBit =
        (FAddV3.closeSumAbsolute f manX manY false 1).getLsbD 1 ∧
      (FAddV3.close f rm signX false expY manX manY 1).stickyBit =
        (FAddV3.closeSumAbsolute f manX manY false 1).getLsbD 0 := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY false 1).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f manX manY false 1).toNat == 0
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  unfold FAddV3.close
  simp only [hzfalse, hbit2, Bool.false_eq_true, ite_false, ite_true]
  simp

theorem FAddV6.close_add_d1_top1_fields (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1))
    (hzero : (FAddV3.closeSumAbsolute f manX manY false 1).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY false 1).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY false 1).getLsbD (f.mBits + 1) = true) :
    (FAddV3.close f rm signX false expY manX manY 1).man =
        (FAddV3.closeSumAbsolute f manX manY false 1).extractLsb' 1 f.mBits ∧
      (FAddV3.close f rm signX false expY manX manY 1).roundBit =
        (FAddV3.closeSumAbsolute f manX manY false 1).getLsbD 0 ∧
      (FAddV3.close f rm signX false expY manX manY 1).stickyBit = false := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY false 1).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f manX manY false 1).toNat == 0
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  unfold FAddV3.close
  simp only [hzfalse, hbit2, hbit1, Bool.false_eq_true, ite_false, ite_true]
  simp

theorem FAddV6.close_add_d0_top1_fields (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1))
    (hzero : (FAddV3.closeSumAbsolute f manX manY false 0).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 1) = true) :
    (FAddV3.close f rm signX false expY manX manY 0).man =
        (FAddV3.closeSumAbsolute f manX manY false 0).extractLsb' 1 f.mBits ∧
      (FAddV3.close f rm signX false expY manX manY 0).roundBit =
        (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD 0 ∧
      (FAddV3.close f rm signX false expY manX manY 0).stickyBit = false := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  unfold FAddV3.close
  simp only [hzfalse, hbit2, hbit1, Bool.false_eq_true, ite_false, ite_true]
  simp

theorem FAddV6.close_add_d0_normal_fields (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1))
    (hzero : (FAddV3.closeSumAbsolute f manX manY false 0).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 1) = false)
    (hnotsub : FAddV3.closeOutputSubnormal f expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f manX manY false 0)) = false) :
    (FAddV3.close f rm signX false expY manX manY 0).man =
        FAddV3.closeNormalMan f
          (FAddV3.closeSumAbsolute f manX manY false 0).toNat
          (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f manX manY false 0)) ∧
      (FAddV3.close f rm signX false expY manX manY 0).roundBit = false ∧
      (FAddV3.close f rm signX false expY manX manY 0).stickyBit = false := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  unfold FAddV3.close
  simp only [hzfalse, hbit2, hbit1, hnotsub, Bool.false_eq_true, ite_false]
  simp

theorem FAddV4.closeWide_add_d1_top2_exp (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1))
    (hzero : (FAddV3.closeSumAbsolute f manX manY false 1).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY false 1).getLsbD (f.mBits + 2) = true) :
    (FAddV4.closeWide f rm signX false expY manX manY 1).exp =
      FAddV4.wideExp f expY + BitVec.ofNat (f.eBits + 1) 2 := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY false 1).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f manX manY false 1).toNat == 0
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  unfold FAddV4.closeWide
  simp [hzfalse, hbit2]

theorem FAddV4.closeWide_add_d1_top1_exp (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1))
    (hzero : (FAddV3.closeSumAbsolute f manX manY false 1).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY false 1).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY false 1).getLsbD (f.mBits + 1) = true) :
    (FAddV4.closeWide f rm signX false expY manX manY 1).exp =
      FAddV4.wideExp f expY + BitVec.ofNat (f.eBits + 1) 1 := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY false 1).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f manX manY false 1).toNat == 0
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  have hbit2e : (FAddV3.closeSumAbsolute f manX manY false 1)[f.mBits + 2] = false := by
    rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 2 < f.mBits + 3)]
    exact hbit2
  have hbit1e : (FAddV3.closeSumAbsolute f manX manY false 1)[f.mBits + 1] = true := by
    rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 1 < f.mBits + 3)]
    exact hbit1
  simp [FAddV4.closeWide, hzfalse, hbit2e, hbit1e]

theorem FAddV4.closeWide_add_d0_top1_exp (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1))
    (hzero : (FAddV3.closeSumAbsolute f manX manY false 0).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 1) = true) :
    (FAddV4.closeWide f rm signX false expY manX manY 0).exp =
      FAddV4.wideExp f expY + BitVec.ofNat (f.eBits + 1) 1 := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  have hbit2e : (FAddV3.closeSumAbsolute f manX manY false 0)[f.mBits + 2] = false := by
    rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 2 < f.mBits + 3)]
    exact hbit2
  have hbit1e : (FAddV3.closeSumAbsolute f manX manY false 0)[f.mBits + 1] = true := by
    rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 1 < f.mBits + 3)]
    exact hbit1
  simp [FAddV4.closeWide, hzfalse, hbit2e, hbit1e]

theorem FAddV4.closeWide_add_d0_normal_exp (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1))
    (hzero : (FAddV3.closeSumAbsolute f manX manY false 0).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 1) = false)
    (hnotsub : FAddV3.closeOutputSubnormal f expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f manX manY false 0)) = false) :
    (FAddV4.closeWide f rm signX false expY manX manY 0).exp =
      BitVec.setWidth (f.eBits + 1)
        (FAddV3.closeExpNorm f expY
          (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f manX manY false 0))) := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  have hbit2e : (FAddV3.closeSumAbsolute f manX manY false 0)[f.mBits + 2] = false := by
    rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 2 < f.mBits + 3)]
    exact hbit2
  have hbit1e : (FAddV3.closeSumAbsolute f manX manY false 0)[f.mBits + 1] = false := by
    rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 1 < f.mBits + 3)]
    exact hbit1
  simp [FAddV4.closeWide, hzfalse, hbit2e, hbit1e, hnotsub]

theorem FAddV3.closeExpNorm_zero_setWidth_eq (f : Format) (hf : f.Valid)
    (expY : BitVec f.eBits) (hYlo : f.eMin ≤ expY.toInt)
    (hYhi : expY.toInt ≤ f.eMax) :
    BitVec.setWidth (f.eBits + 1) (FAddV3.closeExpNorm f expY 0) =
      FAddV4.wideExp f expY := by
  apply BitVec.toInt_inj.mp
  have hclose : (FAddV3.closeExpNorm f expY 0).toInt = expY.toInt := by
    have h := FAddV3.close_expNorm_toInt f hf expY 0 hYlo hYhi (by omega : 0 ≤ f.mBits)
    unfold FAddV3.closeExpNorm
    simpa using h
  have hw : 2 ≤ f.eBits := hf.1
  have hpowE : ((2 ^ f.eBits : Nat) : Int) =
      2 * (2 : Int) ^ (f.eBits - 1) := by
    have h : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) :=
      pow_two_eq_two_mul_pred f.eBits (by omega : 1 ≤ f.eBits)
    exact_mod_cast h
  have hbI : (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := bias_intCast f
  have hemin : f.eMin = 1 - (f.bias : Int) := rfl
  have hem : f.eMax = (f.bias : Int) := rfl
  have hboundLo :
      -((2 ^ f.eBits : Nat) : Int) ≤ (FAddV3.closeExpNorm f expY 0).toInt := by
    rw [hclose, hpowE]
    omega
  have hboundHi :
      (FAddV3.closeExpNorm f expY 0).toInt < ((2 ^ f.eBits : Nat) : Int) := by
    rw [hclose, hpowE]
    omega
  have hwidth : f.eBits + 1 ≤
      Nat.max f.eBits (log2Ceil (f.mBits + 2) + 1) + 1 :=
    Nat.add_le_add_right (Nat.le_max_left _ _) 1
  have hset := toInt_setWidth_eq
    (w := Nat.max f.eBits (log2Ceil (f.mBits + 2) + 1) + 1)
    (v := f.eBits + 1) (by omega) hwidth (FAddV3.closeExpNorm f expY 0)
    hboundLo hboundHi
  rw [hset, hclose, FAddV4.wideExp_toInt f hf expY]

theorem FAddV6.far_fields_of_add_small_d1 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hd1 : (FAddV3.sortOperands f a b).d = 1)
    (hsub : (FAddV3.sortOperands f a b).subtract = false) (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let u := FAddV3.unrounded f rm a b
    let w := FAddV4.unrounded f rm a b
    FAddV6.farResSign f s = u.sign ∧
      FAddV6.farResExp f s = w.exp ∧
      FAddV6.farResMan f s = u.man ∧
      FAddV6.farRoundBitAfterShift f s = u.roundBit ∧
      FAddV6.farStickyBitAfterShift f s = u.stickyBit := by
  intro s u w
  let s3 := FAddV3.sortOperands f a b
  let A := FAddV3.closeSumAbsolute f s3.manX s3.manY false 1
  let F := FAddV3.farSum f s3.manX s3.manY false 1
  let G := FAddV3.farGuardBit f (FAddV3.manYSigned f s3.manY false) 1
  have hs3d : s3.d = 1 := by simpa [s3] using hd1
  have hsubS : s3.subtract = false := by simpa [s3] using hsub
  have hnotboth : ¬ (FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true ∧
      FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true) := by
    intro hboth
    have hd0 := FAddV3.sortOperands_d_eq_zero_of_bothSubnormal f a b hboth.1 hboth.2
    have hd0s : s3.d = 0 := by simpa [s3] using hd0
    omega
  have hle : s3.d ≤ 1 := by omega
  have hlower : 2 ^ f.mBits ≤ F.toNat := by
    have h := FAddV6.farSum_ge_two_pow_of_add_small_notBoth f a b hb hle hnotboth
    simpa [F, s3, hs3d] using h
  have hA := FAddV6.closeSum_eq_farSum_of_add_small f s3.manX s3.manY 1 (by omega)
  have hA' : A.toNat = 2 * F.toNat + (if G then 1 else 0) := by
    simpa [A, F, G, Nat.pow_one] using hA
  have hg : (if G then 1 else 0) < 2 := by
    cases G <;> simp
  have hApos : 0 < A.toNat := by
    rw [hA']
    have hpowpos := Nat.two_pow_pos f.mBits
    omega
  have hAneqProp : A.toNat ≠ 0 := by omega
  obtain ⟨hA2F1, hA1Fm, hA1F0, hA0G, hAext2, hAext1⟩ := by
    simpa [A, F, G] using FAddV6.close_far_bits_of_add_d1 f s3.manX s3.manY
  have hA2F1A : A.getLsbD (f.mBits + 2) = F.getLsbD (f.mBits + 1) := by
    simpa [A, F] using hA2F1
  have hA1FmA : A.getLsbD (f.mBits + 1) = F.getLsbD f.mBits := by
    simpa [A, F] using hA1Fm
  have hA1F0A : A.getLsbD 1 = F.getLsbD 0 := by
    simpa [A, F] using hA1F0
  have hA0GA : A.getLsbD 0 = G := by
    simpa [A, G] using hA0G
  have hAext2A : A.extractLsb' 2 f.mBits = F.extractLsb' 1 f.mBits := by
    simpa [A, F] using hAext2
  have hAext1A : A.extractLsb' 1 f.mBits = F.extractLsb' 0 f.mBits := by
    simpa [A, F] using hAext1
  have hbothFalse : FAddV6.farBothSubnormal f s = false := by
    unfold FAddV6.farBothSubnormal
    by_cases hb : (s.isSubnormalA && s.isSubnormalB) = true
    · exfalso
      have hsA := (Bool.and_eq_true_iff.mp hb).1
      have hsB := (Bool.and_eq_true_iff.mp hb).2
      have hA' : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
        simpa [s, FAddV6.step1] using hsA
      have hB' : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true := by
        simpa [s, FAddV6.step1] using hsB
      exact hnotboth ⟨hA', hB'⟩
    · cases h : (s.isSubnormalA && s.isSubnormalB) <;> simp_all
  have hfarSumS : FAddV6.farSum f s = F := by
    have h := FAddV6.farSum_eq f a b
    simpa [F, s3, hsubS, hs3d] using h
  have hguardS : FAddV6.farGuardBit f s = G := by
    rw [FAddV6.farGuardBit_eq f a b]
    simp [G, s3, hsubS, hs3d]
  have hfarRoundBit0 : FAddV6.farRoundBit f s = false := by
    rw [FAddV6.farRoundBit_eq f a b]
    simp [s3, hs3d, FAddV3.farRoundBit]
  have hfarStickyBit0 : FAddV6.farStickyBit f s = false := by
    rw [FAddV6.farStickyBit_eq f a b]
    simp [s3, hs3d, FAddV3.farStickyBit, Nat.mod_one]
  have hfarSignS : FAddV6.farResSign f s = s3.signX := by
    rw [FAddV6.farResSign, FAddV6.step1_signX]
  have hleFull : (FAddV3.sortOperands f a b).d ≤ 1 := by omega
  have huSign : u.sign = FAddV3.resultSign f a b rm := by
    simpa [u] using FAddV6.close_unrounded_sign_eq_resultSign f hf a b ha hb hleFull rm
  have hresSign : FAddV3.resultSign f a b rm = s3.signX := by
    simpa [s3] using FAddV6.resultSign_eq_signX_of_add_small f hf a b ha hb hleFull hsub rm
  have hSign : FAddV6.farResSign f s = u.sign := by
    rw [hfarSignS, ← hresSign, ← huSign]
  have hfarExpNorm : FAddV6.farResExp f s = FAddV6.farNormResExp f s := by
    simp [FAddV6.farResExp, hbothFalse]
  have hfarManNorm : FAddV6.farResMan f s = FAddV6.farNormResMan f s := by
    simp [FAddV6.farResMan, hbothFalse]
  have hfarRoundNorm : FAddV6.farRoundBitAfterShift f s = FAddV6.farNormRound f s := by
    simp [FAddV6.farRoundBitAfterShift, hbothFalse]
  have hfarStickyNorm : FAddV6.farStickyBitAfterShift f s = FAddV6.farNormSticky f s := by
    simp [FAddV6.farStickyBitAfterShift, hbothFalse]
  have huClose : u = FAddV3.close f rm s3.signX false s3.expY s3.manX s3.manY 1 := by
    simp [u, FAddV3.unrounded, hsubS, hs3d, s3]
  have hwClose : w = FAddV4.closeWide f rm s3.signX false s3.expY s3.manX s3.manY 1 := by
    simp [w, FAddV4.unrounded, hsubS, hs3d, s3]
  by_cases hfarTop : F.getLsbD (f.mBits + 1) = true
  · have hfarTopE : F[f.mBits + 1] = true := by
      rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 1 < f.mBits + 2)]
      exact hfarTop
    have hA2 : A.getLsbD (f.mBits + 2) = true := by
      rw [hA2F1A, hfarTop]
    have huf := FAddV6.close_add_d1_top2_fields f rm s3.signX s3.expY s3.manX s3.manY
      hAneqProp hA2
    have huMan : u.man = A.extractLsb' 2 f.mBits := by
      rw [huClose]
      exact huf.1
    have huRound : u.roundBit = A.getLsbD 1 := by
      rw [huClose]
      exact huf.2.1
    have huSticky : u.stickyBit = A.getLsbD 0 := by
      rw [huClose]
      exact huf.2.2
    have hfarMan : FAddV6.farResMan f s = u.man := by
      rw [huMan, hAext2A, hfarManNorm]
      unfold FAddV6.farNormResMan
      rw [hfarSumS]
      simp [hfarTopE]
    have hfarRound : FAddV6.farRoundBitAfterShift f s = u.roundBit := by
      rw [huRound, hA1F0A, hfarRoundNorm]
      unfold FAddV6.farNormRound
      rw [hfarSumS]
      simp [hfarTopE]
    have hfarSticky : FAddV6.farStickyBitAfterShift f s = u.stickyBit := by
      rw [huSticky, hA0GA, hfarStickyNorm]
      unfold FAddV6.farNormSticky
      rw [hfarSumS]
      simp [hfarTopE]
      rw [hfarStickyBit0, hfarRoundBit0, hguardS]
      simp
    have hfarExpWide : FAddV6.farResExp f s =
        FAddV4.wideExp f s3.expX + BitVec.ofNat (f.eBits + 1) 1 := by
      rw [hfarExpNorm]
      unfold FAddV6.farNormResExp
      rw [hfarSumS]
      simp [hfarTopE, s, s3, FAddV6.step1_expX, FAddV4.wideExp]
    have hwExp : w.exp =
        FAddV4.wideExp f s3.expY + BitVec.ofNat (f.eBits + 1) 2 := by
      rw [hwClose]
      exact FAddV4.closeWide_add_d1_top2_exp f rm s3.signX s3.expY s3.manX s3.manY
        hAneqProp hA2
    have hfarExp : FAddV6.farResExp f s = w.exp := by
      apply BitVec.toInt_inj.mp
      rw [hfarExpWide, hwExp]
      have hXlo := FAddV3.sortOperands_expX_ge_eMin f hf a b ha hb
      have hXhi := FAddV3.sortOperands_expX_le_eMax f hf a b ha hb
      have hYlo := FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
      have hYhi := FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
      rw [FAddV4.wideExp_add_one_toInt f hf s3.expX hXlo hXhi,
        FAddV4.wideExp_add_two_toInt f hf s3.expY hYlo hYhi]
      have hdiff := FAddV3.sortOperands_expX_eq_expY_add_d f hf a b ha hb
      have hdiffS : s3.expX.toInt = s3.expY.toInt + 1 := by
        simpa [s3, hs3d] using hdiff
      rw [hdiffS]
      omega
    exact ⟨hSign, hfarExp, hfarMan, hfarRound, hfarSticky⟩
  · have hfarTopFalse : F.getLsbD (f.mBits + 1) = false := by
      cases h : F.getLsbD (f.mBits + 1)
      · rfl
      · exact absurd h hfarTop
    have hFbitM : F.getLsbD f.mBits = true :=
      FAddV6.farSum_bit_m_of_top_false f F hlower hfarTopFalse
    have hfarTopFalseE : F[f.mBits + 1] = false := by
      rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 1 < f.mBits + 2)]
      exact hfarTopFalse
    have hFbitME : F[f.mBits] = true := by
      rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits < f.mBits + 2)]
      exact hFbitM
    have hA2 : A.getLsbD (f.mBits + 2) = false := by
      rw [hA2F1A, hfarTopFalse]
    have hA1 : A.getLsbD (f.mBits + 1) = true := by
      rw [hA1FmA, hFbitM]
    have huf := FAddV6.close_add_d1_top1_fields f rm s3.signX s3.expY s3.manX s3.manY
      hAneqProp hA2 hA1
    have huMan : u.man = A.extractLsb' 1 f.mBits := by
      rw [huClose]
      exact huf.1
    have huRound : u.roundBit = A.getLsbD 0 := by
      rw [huClose]
      exact huf.2.1
    have huSticky : u.stickyBit = false := by
      rw [huClose]
      exact huf.2.2
    have hfarMan : FAddV6.farResMan f s = u.man := by
      rw [huMan, hAext1A, hfarManNorm]
      unfold FAddV6.farNormResMan
      rw [hfarSumS]
      simp [hfarTopFalseE, hFbitME]
    have hfarRound : FAddV6.farRoundBitAfterShift f s = u.roundBit := by
      rw [huRound, hA0GA, hfarRoundNorm]
      unfold FAddV6.farNormRound
      rw [hfarSumS]
      simp [hfarTopFalseE, hFbitME]
      exact hguardS
    have hfarSticky : FAddV6.farStickyBitAfterShift f s = u.stickyBit := by
      rw [huSticky, hfarStickyNorm]
      unfold FAddV6.farNormSticky
      rw [hfarSumS]
      simp [hfarTopFalseE, hFbitME, hfarStickyBit0, hfarRoundBit0]
    have hfarExpWide : FAddV6.farResExp f s =
        FAddV4.wideExp f s3.expX := by
      rw [hfarExpNorm]
      unfold FAddV6.farNormResExp
      rw [hfarSumS]
      simp [hfarTopFalseE, hFbitME, s, s3, FAddV6.step1_expX, FAddV4.wideExp]
    have hwExp : w.exp =
        FAddV4.wideExp f s3.expY + BitVec.ofNat (f.eBits + 1) 1 := by
      rw [hwClose]
      exact FAddV4.closeWide_add_d1_top1_exp f rm s3.signX s3.expY s3.manX s3.manY
        hAneqProp hA2 hA1
    have hfarExp : FAddV6.farResExp f s = w.exp := by
      apply BitVec.toInt_inj.mp
      rw [hfarExpWide, hwExp]
      have hYlo := FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
      have hYhi := FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
      rw [FAddV4.wideExp_toInt f hf s3.expX,
        FAddV4.wideExp_add_one_toInt f hf s3.expY hYlo hYhi]
      have hdiff := FAddV3.sortOperands_expX_eq_expY_add_d f hf a b ha hb
      have hdiffS : s3.expX.toInt = s3.expY.toInt + 1 := by
        simpa [s3, hs3d] using hdiff
      rw [hdiffS]
    exact ⟨hSign, hfarExp, hfarMan, hfarRound, hfarSticky⟩

theorem FAddV6.far_fields_of_add_small_d0_notBoth (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hd0 : (FAddV3.sortOperands f a b).d = 0)
    (hsub : (FAddV3.sortOperands f a b).subtract = false)
    (hnotboth : ¬ (FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true ∧
      FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true))
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let u := FAddV3.unrounded f rm a b
    let w := FAddV4.unrounded f rm a b
    FAddV6.farResSign f s = u.sign ∧
      FAddV6.farResExp f s = w.exp ∧
      FAddV6.farResMan f s = u.man ∧
      FAddV6.farRoundBitAfterShift f s = u.roundBit ∧
      FAddV6.farStickyBitAfterShift f s = u.stickyBit := by
  intro s u w
  let s3 := FAddV3.sortOperands f a b
  let A := FAddV3.closeSumAbsolute f s3.manX s3.manY false 0
  let F := FAddV3.farSum f s3.manX s3.manY false 0
  have hs3d : s3.d = 0 := by simpa [s3] using hd0
  have hsubS : s3.subtract = false := by simpa [s3] using hsub
  have hle : s3.d ≤ 1 := by omega
  have hlower : 2 ^ f.mBits ≤ F.toNat := by
    have h := FAddV6.farSum_ge_two_pow_of_add_small_notBoth f a b hb hle hnotboth
    simpa [F, s3, hs3d] using h
  have hArel := FAddV6.closeSum_eq_farSum_of_add_small f s3.manX s3.manY 0 (by omega)
  have hA : A.toNat = F.toNat := by
    simpa [A, F, FAddV3.farGuardBit] using hArel
  have hApos : 0 < A.toNat := by
    rw [hA]
    have hpowpos := Nat.two_pow_pos f.mBits
    omega
  have hAneqProp : A.toNat ≠ 0 := by omega
  have hA2false : A.getLsbD (f.mBits + 2) = false := by
    apply FAddV6.getLsbD_false_of_toNat_lt A (f.mBits + 2)
    rw [hA]
    exact F.isLt
  have hA1F1 : A.getLsbD (f.mBits + 1) = F.getLsbD (f.mBits + 1) :=
    FAddV6.getLsbD_eq_of_toNat_eq hA (f.mBits + 1)
  have hAFm : A.getLsbD f.mBits = F.getLsbD f.mBits :=
    FAddV6.getLsbD_eq_of_toNat_eq hA f.mBits
  have hAF0 : A.getLsbD 0 = F.getLsbD 0 :=
    FAddV6.getLsbD_eq_of_toNat_eq hA 0
  have hAext1 : A.extractLsb' 1 f.mBits = F.extractLsb' 1 f.mBits :=
    FAddV6.extractLsb'_eq_of_toNat_eq hA 1 f.mBits
  have hAext0 : A.extractLsb' 0 f.mBits = F.extractLsb' 0 f.mBits :=
    FAddV6.extractLsb'_eq_of_toNat_eq hA 0 f.mBits
  have hbothFalse : FAddV6.farBothSubnormal f s = false := by
    unfold FAddV6.farBothSubnormal
    by_cases hb' : (s.isSubnormalA && s.isSubnormalB) = true
    · exfalso
      have hsA := (Bool.and_eq_true_iff.mp hb').1
      have hsB := (Bool.and_eq_true_iff.mp hb').2
      have hA' : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true := by
        simpa [s, FAddV6.step1] using hsA
      have hB' : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true := by
        simpa [s, FAddV6.step1] using hsB
      exact hnotboth ⟨hA', hB'⟩
    · cases h : (s.isSubnormalA && s.isSubnormalB) <;> simp_all
  have hfarSumS : FAddV6.farSum f s = F := by
    have h := FAddV6.farSum_eq f a b
    simpa [F, s3, hsubS, hs3d] using h
  have hfarGuard0 : FAddV6.farGuardBit f s = false := by
    rw [FAddV6.farGuardBit_eq f a b]
    simp [s3, hs3d, FAddV3.farGuardBit]
  have hfarRound0 : FAddV6.farRoundBit f s = false := by
    rw [FAddV6.farRoundBit_eq f a b]
    simp [s3, hs3d, FAddV3.farRoundBit]
  have hfarSticky0 : FAddV6.farStickyBit f s = false := by
    rw [FAddV6.farStickyBit_eq f a b]
    simp [s3, hsubS, hs3d, FAddV3.farStickyBit, Nat.mod_one]
  have hfarSignS : FAddV6.farResSign f s = s3.signX := by
    rw [FAddV6.farResSign, FAddV6.step1_signX]
  have hleFull : (FAddV3.sortOperands f a b).d ≤ 1 := by omega
  have huSign : u.sign = FAddV3.resultSign f a b rm := by
    simpa [u] using FAddV6.close_unrounded_sign_eq_resultSign f hf a b ha hb hleFull rm
  have hresSign : FAddV3.resultSign f a b rm = s3.signX := by
    simpa [s3] using FAddV6.resultSign_eq_signX_of_add_small f hf a b ha hb hleFull hsub rm
  have hSign : FAddV6.farResSign f s = u.sign := by
    rw [hfarSignS, ← hresSign, ← huSign]
  have hfarExpNorm : FAddV6.farResExp f s = FAddV6.farNormResExp f s := by
    simp [FAddV6.farResExp, hbothFalse]
  have hfarManNorm : FAddV6.farResMan f s = FAddV6.farNormResMan f s := by
    simp [FAddV6.farResMan, hbothFalse]
  have hfarRoundNorm : FAddV6.farRoundBitAfterShift f s = FAddV6.farNormRound f s := by
    simp [FAddV6.farRoundBitAfterShift, hbothFalse]
  have hfarStickyNorm : FAddV6.farStickyBitAfterShift f s = FAddV6.farNormSticky f s := by
    simp [FAddV6.farStickyBitAfterShift, hbothFalse]
  have huClose : u = FAddV3.close f rm s3.signX false s3.expY s3.manX s3.manY 0 := by
    simp [u, FAddV3.unrounded, hsubS, hs3d, s3]
  have hwClose : w = FAddV4.closeWide f rm s3.signX false s3.expY s3.manX s3.manY 0 := by
    simp [w, FAddV4.unrounded, hsubS, hs3d, s3]
  have hYlo : f.eMin ≤ s3.expY.toInt := by
    simpa [s3] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s3.expY.toInt ≤ f.eMax := by
    simpa [s3] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hexpXY : s3.expX = s3.expY := by
    apply BitVec.toInt_inj.mp
    have hdiff := FAddV3.sortOperands_expX_eq_expY_add_d f hf a b ha hb
    simpa [s3, hs3d] using hdiff
  by_cases hfarTop : F.getLsbD (f.mBits + 1) = true
  · have hfarTopE : F[f.mBits + 1] = true := by
      rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 1 < f.mBits + 2)]
      exact hfarTop
    have hA1 : A.getLsbD (f.mBits + 1) = true := by
      rw [hA1F1, hfarTop]
    have huf := FAddV6.close_add_d0_top1_fields f rm s3.signX s3.expY s3.manX s3.manY
      hAneqProp hA2false hA1
    have huMan : u.man = A.extractLsb' 1 f.mBits := by
      rw [huClose]
      exact huf.1
    have huRound : u.roundBit = A.getLsbD 0 := by
      rw [huClose]
      exact huf.2.1
    have huSticky : u.stickyBit = false := by
      rw [huClose]
      exact huf.2.2
    have hfarMan : FAddV6.farResMan f s = u.man := by
      rw [huMan, hAext1, hfarManNorm]
      unfold FAddV6.farNormResMan
      rw [hfarSumS]
      simp [hfarTopE]
    have hfarRound : FAddV6.farRoundBitAfterShift f s = u.roundBit := by
      rw [huRound, hAF0, hfarRoundNorm]
      unfold FAddV6.farNormRound
      rw [hfarSumS]
      simp [hfarTopE]
    have hfarSticky : FAddV6.farStickyBitAfterShift f s = u.stickyBit := by
      rw [hfarStickyNorm, huSticky]
      unfold FAddV6.farNormSticky
      rw [hfarSumS]
      simp [hfarTopE, hfarSticky0, hfarRound0, hfarGuard0]
    have hfarExpWide : FAddV6.farResExp f s =
        FAddV4.wideExp f s3.expX + BitVec.ofNat (f.eBits + 1) 1 := by
      rw [hfarExpNorm]
      unfold FAddV6.farNormResExp
      rw [hfarSumS]
      simp [hfarTopE, s, s3, FAddV6.step1_expX, FAddV4.wideExp]
    have hwExp : w.exp =
        FAddV4.wideExp f s3.expY + BitVec.ofNat (f.eBits + 1) 1 := by
      rw [hwClose]
      exact FAddV4.closeWide_add_d0_top1_exp f rm s3.signX s3.expY s3.manX s3.manY
        hAneqProp hA2false hA1
    have hfarExp : FAddV6.farResExp f s = w.exp := by
      rw [hfarExpWide, hwExp, hexpXY]
    exact ⟨hSign, hfarExp, hfarMan, hfarRound, hfarSticky⟩
  · have hfarTopFalse : F.getLsbD (f.mBits + 1) = false := by
      cases h : F.getLsbD (f.mBits + 1)
      · rfl
      · exact absurd h hfarTop
    have hfarTopFalseE : F[f.mBits + 1] = false := by
      rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 1 < f.mBits + 2)]
      exact hfarTopFalse
    have hFbitM : F.getLsbD f.mBits = true :=
      FAddV6.farSum_bit_m_of_top_false f F hlower hfarTopFalse
    have hFbitME : F[f.mBits] = true := by
      rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits < f.mBits + 2)]
      exact hFbitM
    have hA1 : A.getLsbD (f.mBits + 1) = false := by
      rw [hA1F1, hfarTopFalse]
    have hAm : A.getLsbD f.mBits = true := by
      rw [hAFm, hFbitM]
    have hleadA : FAddV3.closeLeadingZeros f A = 0 :=
      FAddV3.closeLeadingZeros_eq_zero_of_bit_m_true f A hAm
    have hleadFull : FAddV3.closeLeadingZeros f
        (FAddV3.closeSumAbsolute f s3.manX s3.manY false 0) = 0 := by
      simpa [A] using hleadA
    have hout : FAddV3.closeOutputSubnormal f s3.expY
        (FAddV3.closeLeadingZeros f A) = false := by
      rw [hleadA]
      exact FAddV3.closeOutputSubnormal_false_of_leadingZeros_zero f hf s3.expY hYlo hYhi
    have houtFull : FAddV3.closeOutputSubnormal f s3.expY
        (FAddV3.closeLeadingZeros f
          (FAddV3.closeSumAbsolute f s3.manX s3.manY false 0)) = false := by
      simpa [A] using hout
    have huf := FAddV6.close_add_d0_normal_fields f rm s3.signX s3.expY s3.manX s3.manY
      hAneqProp hA2false hA1 houtFull
    have huMan : u.man = F.extractLsb' 0 f.mBits := by
      rw [huClose]
      have hman := huf.1
      rw [hman, hleadFull]
      apply BitVec.toNat_inj.mp
      rw [FAddV3.closeNormalMan, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
      simp [Nat.shiftLeft_zero, Nat.shiftRight_zero]
      have hAFull : (FAddV3.closeSumAbsolute f s3.manX s3.manY false 0).toNat = F.toNat := by
        simpa [A] using hA
      rw [hAFull]
    have huRound : u.roundBit = false := by
      rw [huClose]
      exact huf.2.1
    have huSticky : u.stickyBit = false := by
      rw [huClose]
      exact huf.2.2
    have hfarMan : FAddV6.farResMan f s = u.man := by
      rw [huMan, hfarManNorm]
      unfold FAddV6.farNormResMan
      rw [hfarSumS]
      simp [hfarTopFalseE, hFbitME]
    have hfarRound : FAddV6.farRoundBitAfterShift f s = u.roundBit := by
      rw [huRound, hfarRoundNorm]
      unfold FAddV6.farNormRound
      rw [hfarSumS]
      simp [hfarTopFalseE, hFbitME, hfarGuard0]
    have hfarSticky : FAddV6.farStickyBitAfterShift f s = u.stickyBit := by
      rw [huSticky, hfarStickyNorm]
      unfold FAddV6.farNormSticky
      rw [hfarSumS]
      simp [hfarTopFalseE, hFbitME, hfarSticky0, hfarRound0]
    have hfarExpWide : FAddV6.farResExp f s = FAddV4.wideExp f s3.expX := by
      rw [hfarExpNorm]
      unfold FAddV6.farNormResExp
      rw [hfarSumS]
      simp [hfarTopFalseE, hFbitME, s, s3, FAddV6.step1_expX, FAddV4.wideExp]
    have hwExp : w.exp = FAddV4.wideExp f s3.expY := by
      rw [hwClose]
      have h := FAddV4.closeWide_add_d0_normal_exp f rm s3.signX s3.expY s3.manX s3.manY
        hAneqProp hA2false hA1 houtFull
      rw [h, hleadFull]
      exact FAddV3.closeExpNorm_zero_setWidth_eq f hf s3.expY hYlo hYhi
    have hfarExp : FAddV6.farResExp f s = w.exp := by
      rw [hfarExpWide, hwExp, hexpXY]
    exact ⟨hSign, hfarExp, hfarMan, hfarRound, hfarSticky⟩

theorem FAddV3.manActualOf_lt_two_pow_of_subnormal (f : Format)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (h : FAddV3.isSubnormalField f e m = true) :
    (FAddV3.manActualOf f e m).toNat < 2 ^ f.mBits := by
  rw [FAddV3.manActualOf_toNat]
  simp [h]
  exact m.isLt

theorem FAddV4.ofInt_eMin_wide_toInt (f : Format) (hf : f.Valid) :
    (BitVec.ofInt (f.eBits + 1) f.eMin).toInt = f.eMin := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 1))
  · unfold Format.eMin
    have hw : 2 ≤ f.eBits := hf.1
    have hw1 : 1 ≤ f.eBits := by omega
    have hbI : (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := bias_intCast f
    have hpow : ((2 ^ (f.eBits + 1) : Nat) : Int) =
        2 * ((2 ^ f.eBits : Nat) : Int) := by
      have h : 2 ^ (f.eBits + 1) = 2 * 2 ^ f.eBits := by
        rw [Nat.pow_succ, Nat.mul_comm]
      exact_mod_cast h
    have hpowE : ((2 ^ f.eBits : Nat) : Int) =
        2 * (2 : Int) ^ (f.eBits - 1) :=
      two_pow_intCast_eq_mul f.eBits hw1
    have hX : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
      have hNat : 2 ≤ 2 ^ (f.eBits - 1) := by
        have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
          (show 1 ≤ f.eBits - 1 by omega)
        simpa using h
      exact_mod_cast hNat
    rw [hbI, hpow, hpowE]
    omega
  · unfold Format.eMin
    have hw : 2 ≤ f.eBits := hf.1
    have hw1 : 1 ≤ f.eBits := by omega
    have hbI : (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := bias_intCast f
    have hpow : ((2 ^ (f.eBits + 1) : Nat) : Int) =
        2 * ((2 ^ f.eBits : Nat) : Int) := by
      have h : 2 ^ (f.eBits + 1) = 2 * 2 ^ f.eBits := by
        rw [Nat.pow_succ, Nat.mul_comm]
      exact_mod_cast h
    have hpowE : ((2 ^ f.eBits : Nat) : Int) =
        2 * (2 : Int) ^ (f.eBits - 1) :=
      two_pow_intCast_eq_mul f.eBits hw1
    have hX : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
      have hNat : 2 ≤ 2 ^ (f.eBits - 1) := by
        have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
          (show 1 ≤ f.eBits - 1 by omega)
        simpa using h
      exact_mod_cast hNat
    rw [hbI, hpow, hpowE]
    omega

theorem FAddV4.wideExp_ofInt_eMin_eq (f : Format) (hf : f.Valid) :
    FAddV4.wideExp f (BitVec.ofInt f.eBits f.eMin) =
      BitVec.ofInt (f.eBits + 1) f.eMin := by
  apply BitVec.toInt_inj.mp
  rw [FAddV4.wideExp_toInt f hf, FAddV3.ofInt_eMin_toInt f hf,
    FAddV4.ofInt_eMin_wide_toInt f hf]

theorem FAddV3.sortOperands_expY_eq_of_bothSubnormal (f : Format)
    (a b : BitVec f.width)
    (haSub : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true)
    (hbSub : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true) :
    (FAddV3.sortOperands f a b).expY = BitVec.ofInt f.eBits f.eMin := by
  dsimp [FAddV3.sortOperands]
  split <;> simp [FAddV3.expActualOf, haSub, hbSub]

theorem FAddV3.closeLeadingZeros_pos_of_lt (f : Format)
    (x : BitVec (f.mBits + 3)) (hxpos : 0 < x.toNat) (hxlt : x.toNat < 2 ^ f.mBits) :
    0 < FAddV3.closeLeadingZeros f x := by
  unfold FAddV3.closeLeadingZeros
  have hloglt : Nat.log2 x.toNat < f.mBits := by
    rw [Nat.log2_lt (by omega : x.toNat ≠ 0)]
    exact hxlt
  have hmod : x.toNat % 2 ^ (f.mBits + 1) = x.toNat := by
    apply Nat.mod_eq_of_lt
    have hpow : 2 ^ f.mBits ≤ 2 ^ (f.mBits + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2)
        (by omega : f.mBits ≤ f.mBits + 1)
    omega
  rw [hmod]
  omega

theorem FAddV6.close_add_d0_subnormal_fields (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1))
    (hzero : (FAddV3.closeSumAbsolute f manX manY false 0).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 1) = false)
    (hout : FAddV3.closeOutputSubnormal f expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f manX manY false 0)) = true) :
    (FAddV3.close f rm signX false expY manX manY 0).man =
        FAddV3.closeSubnormalMan f
          (FAddV3.closeSumAbsolute f manX manY false 0).toNat
          (FAddV3.closeLeftShift f expY) ∧
      (FAddV3.close f rm signX false expY manX manY 0).roundBit = false ∧
      (FAddV3.close f rm signX false expY manX manY 0).stickyBit = false := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  unfold FAddV3.close
  simp only [hzfalse, hbit2, hbit1, hout, Bool.false_eq_true, ite_false, ite_true]
  simp

theorem FAddV4.closeWide_add_d0_subnormal_exp (f : Format) (rm : RoundingMode)
    (signX : Bool) (expY : BitVec f.eBits)
    (manX manY : BitVec (f.mBits + 1))
    (hzero : (FAddV3.closeSumAbsolute f manX manY false 0).toNat ≠ 0)
    (hbit2 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 2) = false)
    (hbit1 : (FAddV3.closeSumAbsolute f manX manY false 0).getLsbD (f.mBits + 1) = false)
    (hout : FAddV3.closeOutputSubnormal f expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f manX manY false 0)) = true) :
    (FAddV4.closeWide f rm signX false expY manX manY 0).exp =
      BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
  have hzfalse : ((FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f manX manY false 0).toNat == 0
    · rfl
    · exfalso
      exact hzero (by simpa using h)
  have hbit2e : (FAddV3.closeSumAbsolute f manX manY false 0)[f.mBits + 2] = false := by
    rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 2 < f.mBits + 3)]
    exact hbit2
  have hbit1e : (FAddV3.closeSumAbsolute f manX manY false 0)[f.mBits + 1] = false := by
    rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits + 1 < f.mBits + 3)]
    exact hbit1
  simp [FAddV4.closeWide, hzfalse, hbit2e, hbit1e, hout]

theorem FAddV3.closeNormalMan_zero_eq_extract (f : Format)
    (A : BitVec (f.mBits + 3)) (F : BitVec (f.mBits + 2))
    (h : A.toNat = F.toNat) :
    FAddV3.closeNormalMan f A.toNat 0 = F.extractLsb' 0 f.mBits := by
  apply BitVec.toNat_inj.mp
  rw [FAddV3.closeNormalMan, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
  simp [Nat.shiftLeft_zero, Nat.shiftRight_zero, h]

theorem FAddV3.closeSubnormalMan_zero_eq_extract (f : Format)
    (A : BitVec (f.mBits + 3)) (F : BitVec (f.mBits + 2))
    (h : A.toNat = F.toNat) :
    FAddV3.closeSubnormalMan f A.toNat 0 = F.extractLsb' 0 f.mBits := by
  apply BitVec.toNat_inj.mp
  rw [FAddV3.closeSubnormalMan, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
  simp [Nat.shiftLeft_zero, Nat.shiftRight_zero, h]

theorem FAddV6.far_fields_of_add_small_bothSubnormal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : (FAddV3.sortOperands f a b).subtract = false)
    (hboth : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true ∧
      FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true)
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let u := FAddV3.unrounded f rm a b
    let w := FAddV4.unrounded f rm a b
    FAddV6.farResSign f s = u.sign ∧
      FAddV6.farResExp f s = w.exp ∧
      FAddV6.farResMan f s = u.man ∧
      FAddV6.farRoundBitAfterShift f s = u.roundBit ∧
      FAddV6.farStickyBitAfterShift f s = u.stickyBit := by
  intro s u w
  let s3 := FAddV3.sortOperands f a b
  let A := FAddV3.closeSumAbsolute f s3.manX s3.manY false 0
  let F := FAddV3.farSum f s3.manX s3.manY false 0
  have hd0 : s3.d = 0 := by
    have h := FAddV3.sortOperands_d_eq_zero_of_bothSubnormal f a b hboth.1 hboth.2
    simpa [s3] using h
  have hsubS : s3.subtract = false := by simpa [s3] using hsub
  have hle : s3.d ≤ 1 := by omega
  have hbothTrue : FAddV6.farBothSubnormal f s = true := by
    simp [FAddV6.farBothSubnormal, s, FAddV6.step1, hboth.1, hboth.2]
  have hArel := FAddV6.closeSum_eq_farSum_of_add_small f s3.manX s3.manY 0 (by omega)
  have hA : A.toNat = F.toNat := by
    simpa [A, F, FAddV3.farGuardBit] using hArel
  have hXpos : 0 < s3.manX.toNat := by
    dsimp [s3]
    rw [FAddV3.sortOperands_manX]
    split
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f b hb
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f a ha
  have hYpos : 0 < s3.manY.toNat := by
    dsimp [s3]
    rw [FAddV3.sortOperands_manY]
    split
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f a ha
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f b hb
  have hmanXlt : s3.manX.toNat < 2 ^ f.mBits := by
    dsimp [s3]
    rw [FAddV3.sortOperands_manX]
    split
    · exact FAddV3.manActualOf_lt_two_pow_of_subnormal f (f.expField b) (f.manField b) hboth.2
    · exact FAddV3.manActualOf_lt_two_pow_of_subnormal f (f.expField a) (f.manField a) hboth.1
  have hmanYlt : s3.manY.toNat < 2 ^ f.mBits := by
    dsimp [s3]
    rw [FAddV3.sortOperands_manY]
    split
    · exact FAddV3.manActualOf_lt_two_pow_of_subnormal f (f.expField a) (f.manField a) hboth.1
    · exact FAddV3.manActualOf_lt_two_pow_of_subnormal f (f.expField b) (f.manField b) hboth.2
  have hFtoNat := FAddV6.farSum_toNat_of_add_small f s3.manX s3.manY 0
  have hFsum : F.toNat = s3.manX.toNat + s3.manY.toNat := by
    simpa [F] using hFtoNat
  have hApos : 0 < A.toNat := by
    rw [hA, hFsum]
    omega
  have hAneqProp : A.toNat ≠ 0 := by omega
  have hFlt_plus : F.toNat < 2 ^ (f.mBits + 1) := by
    rw [hFsum]
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hFbit1false : F.getLsbD (f.mBits + 1) = false :=
    FAddV6.getLsbD_false_of_toNat_lt F (f.mBits + 1) hFlt_plus
  have hA2false : A.getLsbD (f.mBits + 2) = false := by
    apply FAddV6.getLsbD_false_of_toNat_lt A (f.mBits + 2)
    rw [hA]
    have hpow : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 2) := by
      rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
      have hpos := Nat.two_pow_pos (f.mBits + 1)
      omega
    omega
  have hA1false : A.getLsbD (f.mBits + 1) = false := by
    rw [FAddV6.getLsbD_eq_of_toNat_eq hA (f.mBits + 1), hFbit1false]
  have hAFm : A.getLsbD f.mBits = F.getLsbD f.mBits :=
    FAddV6.getLsbD_eq_of_toNat_eq hA f.mBits
  have hfarSumS : FAddV6.farSum f s = F := by
    have h := FAddV6.farSum_eq f a b
    simpa [F, s3, hsubS, hd0] using h
  have hfarSignS : FAddV6.farResSign f s = s3.signX := by
    rw [FAddV6.farResSign, FAddV6.step1_signX]
  have hleFull : (FAddV3.sortOperands f a b).d ≤ 1 := by omega
  have huSign : u.sign = FAddV3.resultSign f a b rm := by
    simpa [u] using FAddV6.close_unrounded_sign_eq_resultSign f hf a b ha hb hleFull rm
  have hresSign : FAddV3.resultSign f a b rm = s3.signX := by
    simpa [s3] using FAddV6.resultSign_eq_signX_of_add_small f hf a b ha hb hleFull hsub rm
  have hSign : FAddV6.farResSign f s = u.sign := by
    rw [hfarSignS, ← hresSign, ← huSign]
  have huClose : u = FAddV3.close f rm s3.signX false s3.expY s3.manX s3.manY 0 := by
    simp [u, FAddV3.unrounded, hsubS, hd0, s3]
  have hwClose : w = FAddV4.closeWide f rm s3.signX false s3.expY s3.manX s3.manY 0 := by
    simp [w, FAddV4.unrounded, hsubS, hd0, s3]
  have hYlo : f.eMin ≤ s3.expY.toInt := by
    simpa [s3] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s3.expY.toInt ≤ f.eMax := by
    simpa [s3] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hYeq : s3.expY = BitVec.ofInt f.eBits f.eMin :=
    FAddV3.sortOperands_expY_eq_of_bothSubnormal f a b hboth.1 hboth.2
  have hYtoInt : s3.expY.toInt = f.eMin := by
    rw [hYeq]
    exact FAddV3.ofInt_eMin_toInt f hf
  have hfarManF : FAddV6.farResMan f s = F.extractLsb' 0 f.mBits := by
    simp [FAddV6.farResMan, hbothTrue, hfarSumS]
  have hfarRoundFalse : FAddV6.farRoundBitAfterShift f s = false := by
    simp [FAddV6.farRoundBitAfterShift, hbothTrue]
  have hfarStickyFalse : FAddV6.farStickyBitAfterShift f s = false := by
    simp [FAddV6.farStickyBitAfterShift, hbothTrue]
  by_cases hFbitM : F.getLsbD f.mBits = true
  · have hFbitME : F[f.mBits] = true := by
      rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits < f.mBits + 2)]
      exact hFbitM
    have hAm : A.getLsbD f.mBits = true := by
      rw [hAFm, hFbitM]
    have hleadA : FAddV3.closeLeadingZeros f A = 0 :=
      FAddV3.closeLeadingZeros_eq_zero_of_bit_m_true f A hAm
    have hleadFull : FAddV3.closeLeadingZeros f
        (FAddV3.closeSumAbsolute f s3.manX s3.manY false 0) = 0 := by
      simpa [A] using hleadA
    have hout : FAddV3.closeOutputSubnormal f s3.expY
        (FAddV3.closeLeadingZeros f A) = false := by
      rw [hleadA]
      exact FAddV3.closeOutputSubnormal_false_of_leadingZeros_zero f hf s3.expY hYlo hYhi
    have houtFull : FAddV3.closeOutputSubnormal f s3.expY
        (FAddV3.closeLeadingZeros f
          (FAddV3.closeSumAbsolute f s3.manX s3.manY false 0)) = false := by
      simpa [A] using hout
    have huf := FAddV6.close_add_d0_normal_fields f rm s3.signX s3.expY s3.manX s3.manY
      hAneqProp hA2false hA1false houtFull
    have huMan : u.man = F.extractLsb' 0 f.mBits := by
      rw [huClose]
      have hman := huf.1
      rw [hman, hleadFull]
      have hAFull : (FAddV3.closeSumAbsolute f s3.manX s3.manY false 0).toNat = F.toNat := by
        simpa [A] using hA
      exact FAddV3.closeNormalMan_zero_eq_extract f
        (FAddV3.closeSumAbsolute f s3.manX s3.manY false 0) F hAFull
    have huRound : u.roundBit = false := by
      rw [huClose]
      exact huf.2.1
    have huSticky : u.stickyBit = false := by
      rw [huClose]
      exact huf.2.2
    have hfarExp : FAddV6.farResExp f s = BitVec.ofInt (f.eBits + 1) f.eMin := by
      rw [FAddV6.farResExp, hfarSumS]
      simp [hbothTrue, hFbitME]
    have hwExp : w.exp = BitVec.ofInt (f.eBits + 1) f.eMin := by
      rw [hwClose]
      have h := FAddV4.closeWide_add_d0_normal_exp f rm s3.signX s3.expY s3.manX s3.manY
        hAneqProp hA2false hA1false houtFull
      rw [h, hleadFull]
      rw [FAddV3.closeExpNorm_zero_setWidth_eq f hf s3.expY hYlo hYhi, hYeq,
        FAddV4.wideExp_ofInt_eMin_eq f hf]
    exact ⟨hSign, hfarExp.trans hwExp.symm, hfarManF.trans huMan.symm,
      hfarRoundFalse.trans huRound.symm, hfarStickyFalse.trans huSticky.symm⟩
  · have hFbitMfalse : F.getLsbD f.mBits = false := by
      cases h : F.getLsbD f.mBits
      · rfl
      · exact absurd h hFbitM
    have hFbitMfalseE : F[f.mBits] = false := by
      rw [← BitVec.getLsbD_eq_getElem (by omega : f.mBits < f.mBits + 2)]
      exact hFbitMfalse
    have hFlt_m : F.toNat < 2 ^ f.mBits := by
      by_cases hge : 2 ^ f.mBits ≤ F.toNat
      · have hbit := (getLsbD_eq_true_iff_two_pow_le F f.mBits hFlt_plus).mpr hge
        rw [hFbitMfalse] at hbit
        cases hbit
      · omega
    have hAlt_m : A.toNat < 2 ^ f.mBits := by
      rw [hA]
      exact hFlt_m
    have hleadPos : 0 < FAddV3.closeLeadingZeros f A :=
      FAddV3.closeLeadingZeros_pos_of_lt f A hApos hAlt_m
    have hExpNorm' : (FAddV3.closeExpNorm f s3.expY
        (FAddV3.closeLeadingZeros f A)).toInt =
        s3.expY.toInt - (FAddV3.closeLeadingZeros f A : Int) := by
      have h := FAddV3.close_expNorm_toInt f hf s3.expY
        (FAddV3.closeLeadingZeros f A) hYlo hYhi (FAddV3.closeLeadingZeros_le_mBits f A)
      unfold FAddV3.closeExpNorm
      simpa using h
    have hlt : (FAddV3.closeExpNorm f s3.expY
        (FAddV3.closeLeadingZeros f A)).toInt < f.eMin := by
      rw [hExpNorm', hYtoInt]
      have hpos : (0 : Int) < (FAddV3.closeLeadingZeros f A : Int) := by
        exact_mod_cast hleadPos
      omega
    have hout : FAddV3.closeOutputSubnormal f s3.expY
        (FAddV3.closeLeadingZeros f A) = true := by
      unfold FAddV3.closeOutputSubnormal
      simp [hlt]
    have houtFull : FAddV3.closeOutputSubnormal f s3.expY
        (FAddV3.closeLeadingZeros f
          (FAddV3.closeSumAbsolute f s3.manX s3.manY false 0)) = true := by
      simpa [A] using hout
    have huf := FAddV6.close_add_d0_subnormal_fields f rm s3.signX s3.expY s3.manX s3.manY
      hAneqProp hA2false hA1false houtFull
    have hleft0 : FAddV3.closeLeftShift f s3.expY = 0 := by
      rw [hYeq]
      simp [FAddV3.closeLeftShift]
    have huMan : u.man = F.extractLsb' 0 f.mBits := by
      rw [huClose]
      have hman := huf.1
      rw [hman, hleft0]
      have hAFull : (FAddV3.closeSumAbsolute f s3.manX s3.manY false 0).toNat = F.toNat := by
        simpa [A] using hA
      exact FAddV3.closeSubnormalMan_zero_eq_extract f
        (FAddV3.closeSumAbsolute f s3.manX s3.manY false 0) F hAFull
    have huRound : u.roundBit = false := by
      rw [huClose]
      exact huf.2.1
    have huSticky : u.stickyBit = false := by
      rw [huClose]
      exact huf.2.2
    have hfarExp : FAddV6.farResExp f s =
        BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
      rw [FAddV6.farResExp, hfarSumS]
      simp [hbothTrue, hFbitMfalseE]
    have hwExp : w.exp = BitVec.ofInt (f.eBits + 1) (-(f.bias : Int)) := by
      rw [hwClose]
      exact FAddV4.closeWide_add_d0_subnormal_exp f rm s3.signX s3.expY s3.manX s3.manY
        hAneqProp hA2false hA1false houtFull
    exact ⟨hSign, hfarExp.trans hwExp.symm, hfarManF.trans huMan.symm,
      hfarRoundFalse.trans huRound.symm, hfarStickyFalse.trans huSticky.symm⟩

theorem FAddV6.signExtend_add_one_toInt (f : Format)
    (x : BitVec (f.eBits + 1)) :
    (BitVec.signExtend (f.eBits + 2) x + BitVec.ofNat (f.eBits + 2) 1).toInt =
      x.toInt + 1 := by
  rw [BitVec.toInt_add]
  have hse : (BitVec.signExtend (f.eBits + 2) x).toInt = x.toInt :=
    toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) x
  have hof : (BitVec.ofNat (f.eBits + 2) 1).toInt = 1 :=
    FAddV4.ofNat_one_toInt (f.eBits + 2) (by omega)
  rw [hse, hof]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.eBits + 2))
  · have hxlo : -((2 ^ f.eBits : Nat) : Int) ≤ x.toInt := by
      simpa using (BitVec.le_toInt (x := x))
    have hxhi : x.toInt ≤ ((2 ^ f.eBits : Nat) : Int) - 1 := by
      simpa using (BitVec.toInt_le (x := x))
    have hP : ((2 ^ (f.eBits + 2) : Nat) : Int) =
        4 * ((2 ^ f.eBits : Nat) : Int) := by
      have hNat : 2 ^ (f.eBits + 2) = 4 * 2 ^ f.eBits := by
        rw [Nat.pow_add]
        have h4 : (2 : Nat) ^ 2 = 4 := by decide
        rw [h4, Nat.mul_comm]
      exact_mod_cast hNat
    rw [hP]
    omega
  · have hxlo : -((2 ^ f.eBits : Nat) : Int) ≤ x.toInt := by
      simpa using (BitVec.le_toInt (x := x))
    have hxhi : x.toInt ≤ ((2 ^ f.eBits : Nat) : Int) - 1 := by
      simpa using (BitVec.toInt_le (x := x))
    have hP : ((2 ^ (f.eBits + 2) : Nat) : Int) =
        4 * ((2 ^ f.eBits : Nat) : Int) := by
      have hNat : 2 ^ (f.eBits + 2) = 4 * 2 ^ f.eBits := by
        rw [Nat.pow_add]
        have h4 : (2 : Nat) ^ 2 = 4 := by decide
        rw [h4, Nat.mul_comm]
      exact_mod_cast hNat
    rw [hP]
    omega

theorem FAddV6.finite_correct_of_far_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (s : FAddV6.Step1 f)
    (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f) (st : FAddV6.Step3 f)
    (U R q : Nat)
    (hU : u = FAddV3.unrounded f rm a b)
    (hW : w = FAddV4.unrounded f rm a b)
    (hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R)
    (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + u.man.toNat)
    (hWexp : w.exp.toInt = (U : Int) + f.eMin)
    (hSign : u.sign = FAddV3.resultSign f a b rm)
    (hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R))
    (hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0))
    (hstSign : st.resSign = FAddV6.farResSign f s)
    (hstMan : st.resManFinal = FAddV6.farResManFinal f s rm)
    (hstExp : st.expAdj = FAddV6.farExpAdj f s rm)
    (hstRound : st.roundBitAfterShift = FAddV6.farRoundBitAfterShift f s)
    (hstSticky : st.stickyBitAfterShift = FAddV6.farStickyBitAfterShift f s)
    (hfarSign : FAddV6.farResSign f s = u.sign)
    (hfarExp : FAddV6.farResExp f s = w.exp)
    (hfarMan : FAddV6.farResMan f s = u.man)
    (hfarRound : FAddV6.farRoundBitAfterShift f s = u.roundBit)
    (hfarSticky : FAddV6.farStickyBitAfterShift f s = u.stickyBit) :
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  have hUle := FAddV6.U_le_of_state f hf a b ha hb U R q u hV hq
  have hWlo : f.eMin ≤ w.exp.toInt := by
    rw [hWexp]
    omega
  have hWle : w.exp.toInt ≤ f.eMax + 1 := by
    rw [hWexp]
    have hspan := FAddV3.eMax_eq_eMin_add f hf
    have hUleInt : (U : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
      exact_mod_cast hUle
    omega
  have hinc : FAddV6.farIncrement f s rm = FAddV4.roundIncrement f rm u := by
    unfold FAddV6.farIncrement FAddV4.roundIncrement
    rw [hfarSign, hfarRound, hfarSticky, hfarMan]
  have hcarry : FAddV6.farCarryAfterPlus f s rm = FAddV4.roundCarry f rm u := by
    unfold FAddV6.farCarryAfterPlus FAddV6.farResManAfterPlus FAddV4.roundCarry
    rw [hinc, hfarMan]
  have hManSt : st.resManFinal =
      if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits := by
    rw [hstMan]
    unfold FAddV6.farResManFinal FAddV6.farResManAfterPlus
    rw [hcarry, hinc, hfarMan]
  have hExpAdj : st.expAdj.toInt =
      w.exp.toInt + (if FAddV4.roundCarry f rm u then 1 else 0) := by
    rw [hstExp]
    unfold FAddV6.farExpAdj
    rw [hcarry, hfarExp]
    by_cases hc : FAddV4.roundCarry f rm u = true
    · simp only [hc, ite_true]
      exact FAddV6.signExtend_add_one_toInt f w.exp
    · have hcf : FAddV4.roundCarry f rm u = false := by
        cases h : FAddV4.roundCarry f rm u <;> simp_all
      simp only [hcf, Bool.false_eq_true, ite_false]
      have hse := toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
        (by omega : f.eBits + 1 ≤ f.eBits + 2) w.exp
      rw [hse]
      simp
  have hwide : (if FAddV4.roundCarry f rm u then
      w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp).toInt =
      w.exp.toInt + (if FAddV4.roundCarry f rm u then 1 else 0) := by
    by_cases hc : FAddV4.roundCarry f rm u = true
    · simp only [hc, ite_true]
      rw [FAddV4.wideAddOne_toInt_of_range f hf w.exp hWlo hWle]
    · have hcf : FAddV4.roundCarry f rm u = false := by
        cases h : FAddV4.roundCarry f rm u <;> simp_all
      simp [hcf]
  have hOverflowEq : FAddV6.finiteOverflow f st = FAddV5.finiteOverflow f rm u w := by
    unfold FAddV6.finiteOverflow FAddV5.finiteOverflow
    dsimp only
    rw [hExpAdj, hwide]
  have hSignSt : st.resSign = u.sign := hstSign.trans hfarSign
  have hRoundSt : st.roundBitAfterShift = u.roundBit := hstRound.trans hfarRound
  have hStickySt : st.stickyBitAfterShift = u.stickyBit := hstSticky.trans hfarSticky
  exact FAddV6.finite_correct_of_state f hf a b ha hb rm u w U R q st
    hV hR hq hWexp hSign hrb hsb hU hW
    hSignSt hRoundSt hStickySt hOverflowEq hExpAdj hManSt

theorem FAddV6.finite_correct_of_far_exact_state (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (s : FAddV6.Step1 f)
    (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f) (st : FAddV6.Step3 f)
    (hU : u = FAddV3.unrounded f rm a b)
    (hW : w = FAddV4.unrounded f rm a b)
    (hWexp : w.exp.toInt = -(f.bias : Int))
    (hrb : u.roundBit = false)
    (hsb : u.stickyBit = false)
    (hSign : u.sign = FAddV3.resultSign f a b rm)
    (hVlt : FAddV3.resultMagnitude f a b < 2 ^ f.mBits)
    (hUman : u.man.toNat = FAddV3.resultMagnitude f a b)
    (hstSign : st.resSign = FAddV6.farResSign f s)
    (hstMan : st.resManFinal = FAddV6.farResManFinal f s rm)
    (hstExp : st.expAdj = FAddV6.farExpAdj f s rm)
    (hstRound : st.roundBitAfterShift = FAddV6.farRoundBitAfterShift f s)
    (hstSticky : st.stickyBitAfterShift = FAddV6.farStickyBitAfterShift f s)
    (hfarSign : FAddV6.farResSign f s = u.sign)
    (hfarExp : FAddV6.farResExp f s = w.exp)
    (hfarMan : FAddV6.farResMan f s = u.man)
    (hfarRound : FAddV6.farRoundBitAfterShift f s = u.roundBit)
    (hfarSticky : FAddV6.farStickyBitAfterShift f s = u.stickyBit) :
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  have hcarryFalse : FAddV4.roundCarry f rm u = false :=
    FAddV4.roundCarry_false f rm u hrb hsb
  have hincFalse : FAddV4.roundIncrement f rm u = false := by
    have hlogic := FAddV6.roundingLogic_false_of_round_sticky_false rm u.sign
      (u.man.getLsbD 0)
    simpa [FAddV4.roundIncrement, hrb, hsb] using hlogic
  have hinc : FAddV6.farIncrement f s rm = FAddV4.roundIncrement f rm u := by
    unfold FAddV6.farIncrement FAddV4.roundIncrement
    rw [hfarSign, hfarRound, hfarSticky, hfarMan]
  have hcarry : FAddV6.farCarryAfterPlus f s rm = FAddV4.roundCarry f rm u := by
    unfold FAddV6.farCarryAfterPlus FAddV6.farResManAfterPlus FAddV4.roundCarry
    rw [hinc, hfarMan]
  have hnoCarryIf : (BitVec.zeroExtend (f.mBits + 1) u.man +
      BitVec.ofNat (f.mBits + 1)
        (if FAddV4.roundIncrement f rm u then 1 else 0)).getLsbD f.mBits = false := by
    have h := hcarryFalse
    unfold FAddV4.roundCarry at h
    simpa using h
  have hnoCarry : (BitVec.zeroExtend (f.mBits + 1) u.man +
      BitVec.ofNat (f.mBits + 1) (if false then 1 else 0)).getLsbD f.mBits = false := by
    simp
  have hExtract : (BitVec.zeroExtend (f.mBits + 1) u.man +
      BitVec.ofNat (f.mBits + 1) 0).extractLsb' 0 f.mBits = u.man := by
    have h := FAddV6.extract_rounded_man_eq f hf u.man false hnoCarry
    simpa using h
  have hLHS : st.resManFinal = u.man := by
    rw [hstMan]
    unfold FAddV6.farResManFinal FAddV6.farResManAfterPlus
    rw [hcarry, hinc, hfarMan, hcarryFalse, hincFalse]
    simpa using hExtract
  have hRHS : (if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits) =
      u.man := by
    rw [hcarryFalse, hincFalse]
    simpa using hExtract
  have hManSt : st.resManFinal =
      if FAddV4.roundCarry f rm u then BitVec.ofNat f.mBits 0
      else
        (BitVec.zeroExtend (f.mBits + 1) u.man +
          BitVec.ofNat (f.mBits + 1)
            (if FAddV4.roundIncrement f rm u then 1 else 0)).extractLsb' 0 f.mBits := by
    rw [hLHS, hRHS]
  have hExpAdj : st.expAdj.toInt =
      w.exp.toInt + (if FAddV4.roundCarry f rm u then 1 else 0) := by
    rw [hstExp]
    unfold FAddV6.farExpAdj
    rw [hcarry, hcarryFalse, hfarExp]
    simp only [Bool.false_eq_true, ite_false]
    have hse := toInt_signExtend_of_le (by omega : 1 ≤ f.eBits + 1)
      (by omega : f.eBits + 1 ≤ f.eBits + 2) w.exp
    rw [hse]
    simp
  have hOverflowEq : FAddV6.finiteOverflow f st = FAddV5.finiteOverflow f rm u w := by
    unfold FAddV6.finiteOverflow FAddV5.finiteOverflow
    dsimp only
    rw [hExpAdj, hcarryFalse]
    simp only [Bool.false_eq_true, ite_false]
    rw [hWexp]
    simp
  have hSignSt : st.resSign = u.sign := hstSign.trans hfarSign
  have hRoundSt : st.roundBitAfterShift = u.roundBit := hstRound.trans hfarRound
  have hStickySt : st.stickyBitAfterShift = u.stickyBit := hstSticky.trans hfarSticky
  exact FAddV6.finite_correct_of_exact_state f hf a b ha hb rm u w st
    hWexp hrb hsb hSign hVlt hUman hU hW
    hSignSt hRoundSt hStickySt hOverflowEq hExpAdj hManSt

theorem FAddV6.closeSumAbsolute_ne_zero_of_add (f : Format)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV3.sortOperands f a b).subtract = false) :
    (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).toNat ≠ 0 := by
  let s3 := FAddV3.sortOperands f a b
  change (FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d).toNat ≠ 0
  have hd : s3.d ≤ 1 := by simpa [s3] using hle
  have hsubS : s3.subtract = false := by simpa [s3] using hsub
  have hXpos : 0 < s3.manX.toNat := by
    dsimp [s3]
    rw [FAddV3.sortOperands_manX]
    split
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f b hb
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f a ha
  have hto := FAddV6.closeSumAbsolute_toNat_of_add_small f s3.manX s3.manY s3.d hd
  have hto' : (FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d).toNat =
      s3.manX.toNat * 2 ^ s3.d + s3.manY.toNat := by
    simpa [hsubS] using hto
  rw [hto']
  have hpowpos := Nat.two_pow_pos s3.d
  have hmul : 0 < s3.manX.toNat * 2 ^ s3.d := Nat.mul_pos hXpos hpowpos
  omega

theorem FAddV3.resultMagnitude_eq_farSum_of_bothSubnormal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hd0 : (FAddV3.sortOperands f a b).d = 0)
    (hsub : (FAddV3.sortOperands f a b).subtract = false)
    (hboth : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true ∧
      FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true) :
    FAddV3.resultMagnitude f a b =
      (FAddV3.farSum f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY false 0).toNat := by
  let s3 := FAddV3.sortOperands f a b
  have hd0s : s3.d = 0 := by simpa [s3] using hd0
  have hsubS : s3.subtract = false := by simpa [s3] using hsub
  have hle : s3.d ≤ 1 := by omega
  have hYeq : s3.expY = BitVec.ofInt f.eBits f.eMin :=
    FAddV3.sortOperands_expY_eq_of_bothSubnormal f a b hboth.1 hboth.2
  have hscale : FAddV3.scaleActual f s3.expY = 0 := by
    rw [hYeq]
    unfold FAddV3.scaleActual
    rw [FAddV3.ofInt_eMin_toInt f hf]
    simp
  have hMag := FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
  have hMag' : FAddV3.resultMagnitude f a b =
      (FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d).toNat *
        2 ^ FAddV3.scaleActual f s3.expY := by
    simpa [s3] using hMag
  have hArel := FAddV6.closeSum_eq_farSum_of_add_small f s3.manX s3.manY 0 (by omega)
  have hA : (FAddV3.closeSumAbsolute f s3.manX s3.manY s3.subtract s3.d).toNat =
      (FAddV3.farSum f s3.manX s3.manY false 0).toNat := by
    simpa [s3, hsubS, hd0s, FAddV3.farGuardBit] using hArel
  rw [hMag', hA, hscale, Nat.pow_zero, Nat.mul_one]

theorem FAddV6.add_small_d1_finite_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hd1 : (FAddV3.sortOperands f a b).d = 1)
    (hsub : (FAddV3.sortOperands f a b).subtract = false)
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  let s3 := FAddV3.sortOperands f a b
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  let A := FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
    (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
    (FAddV3.sortOperands f a b).d
  let F := FAddV3.farSum f (FAddV3.sortOperands f a b).manX
    (FAddV3.sortOperands f a b).manY false 1
  have hd1s : s3.d = 1 := by simpa [s3] using hd1
  have hsubS : s3.subtract = false := by simpa [s3] using hsub
  have hle : s3.d ≤ 1 := by omega
  have hleFull : (FAddV3.sortOperands f a b).d ≤ 1 := by omega
  have hstep := FAddV6.step3_eq_far_of_add f a b hsub rm
  dsimp only at hstep
  obtain ⟨_, hstSign0, hstMan0, hstExp0, hstRound0, hstSticky0⟩ := hstep
  have hstSign : st.resSign = FAddV6.farResSign f s := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstSign0
  have hstMan : st.resManFinal = FAddV6.farResManFinal f s rm := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstMan0
  have hstExp : st.expAdj = FAddV6.farExpAdj f s rm := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstExp0
  have hstRound : st.roundBitAfterShift = FAddV6.farRoundBitAfterShift f s := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstRound0
  have hstSticky : st.stickyBitAfterShift = FAddV6.farStickyBitAfterShift f s := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstSticky0
  obtain ⟨hfarSign, hfarExp, hfarMan, hfarRound, hfarSticky⟩ := by
    simpa [s, u, w] using
      (FAddV6.far_fields_of_add_small_d1 f hf a b ha hb hd1 hsub rm)
  have hbits := FAddV6.close_far_bits_of_add_d1 f s3.manX s3.manY
  obtain ⟨hA2F1, hA1Fm, _, _, _, _⟩ := by
    simpa [A, F, hsubS, hd1s] using hbits
  have hA2F1AF : A.getLsbD (f.mBits + 2) = F.getLsbD (f.mBits + 1) := by
    simpa [A, F, s3, hsubS, hd1s] using hA2F1
  have hA1FmAF : A.getLsbD (f.mBits + 1) = F.getLsbD f.mBits := by
    simpa [A, F, s3, hsubS, hd1s] using hA1Fm
  have hnotboth : ¬ (FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true ∧
      FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true) := by
    intro hboth
    have hd0 := FAddV3.sortOperands_d_eq_zero_of_bothSubnormal f a b hboth.1 hboth.2
    omega
  have hlower : 2 ^ f.mBits ≤ F.toNat := by
    have h := FAddV6.farSum_ge_two_pow_of_add_small_notBoth f a b hb hleFull hnotboth
    simpa [F, hd1] using h
  by_cases hbit2 : A.getLsbD (f.mBits + 2) = true
  · obtain ⟨U, R, q, hSignU, _, hV, hR, hq, hWexp, hrb, hsb⟩ :=
      FAddV4.close_top2_state_global f hf a b ha hb hleFull rm hbit2
    exact FAddV6.finite_correct_of_far_state f hf a b ha hb rm s u w st U R q
      rfl rfl hV hR hq hWexp hSignU hrb hsb
      hstSign hstMan hstExp hstRound hstSticky
      hfarSign hfarExp hfarMan hfarRound hfarSticky
  · have hbit2false : A.getLsbD (f.mBits + 2) = false := by
      cases h : A.getLsbD (f.mBits + 2)
      · rfl
      · exact absurd h hbit2
    have hF1false : F.getLsbD (f.mBits + 1) = false := by
      rw [← hA2F1AF]
      exact hbit2false
    have hFbitM : F.getLsbD f.mBits = true :=
      FAddV6.farSum_bit_m_of_top_false f F hlower hF1false
    have hbit1 : A.getLsbD (f.mBits + 1) = true := by
      rw [hA1FmAF]
      exact hFbitM
    obtain ⟨U, R, q, hSignU, _, hV, hR, hq, hWexp, hrb, hsb⟩ :=
      FAddV4.close_top1_state_global f hf a b ha hb hleFull rm hbit2false hbit1
    exact FAddV6.finite_correct_of_far_state f hf a b ha hb rm s u w st U R q
      rfl rfl hV hR hq hWexp hSignU hrb hsb
      hstSign hstMan hstExp hstRound hstSticky
      hfarSign hfarExp hfarMan hfarRound hfarSticky

theorem FAddV6.add_small_d0_notBoth_finite_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hd0 : (FAddV3.sortOperands f a b).d = 0)
    (hsub : (FAddV3.sortOperands f a b).subtract = false)
    (hnotboth : ¬ (FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true ∧
      FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true))
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  let s3 := FAddV3.sortOperands f a b
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  let A := FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
    (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
    (FAddV3.sortOperands f a b).d
  let F := FAddV3.farSum f (FAddV3.sortOperands f a b).manX
    (FAddV3.sortOperands f a b).manY false 0
  have hd0s : s3.d = 0 := by simpa [s3] using hd0
  have hsubS : s3.subtract = false := by simpa [s3] using hsub
  have hleFull : (FAddV3.sortOperands f a b).d ≤ 1 := by omega
  have hstep := FAddV6.step3_eq_far_of_add f a b hsub rm
  dsimp only at hstep
  obtain ⟨_, hstSign0, hstMan0, hstExp0, hstRound0, hstSticky0⟩ := hstep
  have hstSign : st.resSign = FAddV6.farResSign f s := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstSign0
  have hstMan : st.resManFinal = FAddV6.farResManFinal f s rm := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstMan0
  have hstExp : st.expAdj = FAddV6.farExpAdj f s rm := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstExp0
  have hstRound : st.roundBitAfterShift = FAddV6.farRoundBitAfterShift f s := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstRound0
  have hstSticky : st.stickyBitAfterShift = FAddV6.farStickyBitAfterShift f s := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstSticky0
  obtain ⟨hfarSign, hfarExp, hfarMan, hfarRound, hfarSticky⟩ := by
    simpa [s, u, w] using
      (FAddV6.far_fields_of_add_small_d0_notBoth f hf a b ha hb hd0 hsub hnotboth rm)
  have hArel := FAddV6.closeSum_eq_farSum_of_add_small f
    (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY 0 (by omega)
  have hA : A.toNat = F.toNat := by
    simpa [A, F, hsub, hd0, FAddV3.farGuardBit] using hArel
  have hAneq : A.toNat ≠ 0 := by
    have h := FAddV6.closeSumAbsolute_ne_zero_of_add f a b ha hb hleFull hsub
    simpa [A] using h
  have hlower : 2 ^ f.mBits ≤ F.toNat := by
    have h := FAddV6.farSum_ge_two_pow_of_add_small_notBoth f a b hb hleFull hnotboth
    simpa [F, hd0] using h
  have hbit2false : A.getLsbD (f.mBits + 2) = false := by
    apply FAddV6.getLsbD_false_of_toNat_lt A (f.mBits + 2)
    rw [hA]
    exact F.isLt
  have hYlo : f.eMin ≤ s3.expY.toInt := by
    simpa [s3] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s3.expY.toInt ≤ f.eMax := by
    simpa [s3] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  by_cases hbit1 : A.getLsbD (f.mBits + 1) = true
  · obtain ⟨U, R, q, hSignU, _, hV, hR, hq, hWexp, hrb, hsb⟩ :=
      FAddV4.close_top1_state_global f hf a b ha hb hleFull rm hbit2false hbit1
    exact FAddV6.finite_correct_of_far_state f hf a b ha hb rm s u w st U R q
      rfl rfl hV hR hq hWexp hSignU hrb hsb
      hstSign hstMan hstExp hstRound hstSticky
      hfarSign hfarExp hfarMan hfarRound hfarSticky
  · have hbit1false : A.getLsbD (f.mBits + 1) = false := by
      cases h : A.getLsbD (f.mBits + 1)
      · rfl
      · exact absurd h hbit1
    have hA1F1 : A.getLsbD (f.mBits + 1) = F.getLsbD (f.mBits + 1) :=
      FAddV6.getLsbD_eq_of_toNat_eq hA (f.mBits + 1)
    have hF1false : F.getLsbD (f.mBits + 1) = false := by
      rw [← hA1F1]
      exact hbit1false
    have hFbitM : F.getLsbD f.mBits = true :=
      FAddV6.farSum_bit_m_of_top_false f F hlower hF1false
    have hAm : A.getLsbD f.mBits = true := by
      rw [FAddV6.getLsbD_eq_of_toNat_eq hA f.mBits]
      exact hFbitM
    have hleadA : FAddV3.closeLeadingZeros f A = 0 :=
      FAddV3.closeLeadingZeros_eq_zero_of_bit_m_true f A hAm
    have hout : FAddV3.closeOutputSubnormal f s3.expY
        (FAddV3.closeLeadingZeros f A) = false := by
      rw [hleadA]
      exact FAddV3.closeOutputSubnormal_false_of_leadingZeros_zero f hf s3.expY hYlo hYhi
    obtain ⟨U, R, q, hSignU, hV, hR, hq, hWexp, hrb, hsb⟩ :=
      FAddV4.close_normal_state_global f hf a b ha hb hleFull rm
        hAneq hbit2false hbit1false hout
    exact FAddV6.finite_correct_of_far_state f hf a b ha hb rm s u w st U R q
      rfl rfl hV hR hq hWexp hSignU hrb hsb
      hstSign hstMan hstExp hstRound hstSticky
      hfarSign hfarExp hfarMan hfarRound hfarSticky

theorem FAddV6.add_small_bothSubnormal_finite_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : (FAddV3.sortOperands f a b).subtract = false)
    (hboth : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true ∧
      FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true)
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  let s3 := FAddV3.sortOperands f a b
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  let A := FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
    (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
    (FAddV3.sortOperands f a b).d
  let F := FAddV3.farSum f (FAddV3.sortOperands f a b).manX
    (FAddV3.sortOperands f a b).manY false 0
  have hd0 : s3.d = 0 := by
    have h := FAddV3.sortOperands_d_eq_zero_of_bothSubnormal f a b hboth.1 hboth.2
    simpa [s3] using h
  have hd0Full : (FAddV3.sortOperands f a b).d = 0 := by simpa [s3] using hd0
  have hsubS : s3.subtract = false := by simpa [s3] using hsub
  have hleFull : (FAddV3.sortOperands f a b).d ≤ 1 := by omega
  have hbothTrue : FAddV6.farBothSubnormal f s = true := by
    simp [FAddV6.farBothSubnormal, s, FAddV6.step1, hboth.1, hboth.2]
  have hstep := FAddV6.step3_eq_far_of_add f a b hsub rm
  dsimp only at hstep
  obtain ⟨_, hstSign0, hstMan0, hstExp0, hstRound0, hstSticky0⟩ := hstep
  have hstSign : st.resSign = FAddV6.farResSign f s := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstSign0
  have hstMan : st.resManFinal = FAddV6.farResManFinal f s rm := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstMan0
  have hstExp : st.expAdj = FAddV6.farExpAdj f s rm := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstExp0
  have hstRound : st.roundBitAfterShift = FAddV6.farRoundBitAfterShift f s := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstRound0
  have hstSticky : st.stickyBitAfterShift = FAddV6.farStickyBitAfterShift f s := by
    simpa [s, far, close, st, FAddV6.step2Far] using hstSticky0
  obtain ⟨hfarSign, hfarExp, hfarMan, hfarRound, hfarSticky⟩ := by
    simpa [s, u, w] using
      (FAddV6.far_fields_of_add_small_bothSubnormal f hf a b ha hb hsub hboth rm)
  have hArel := FAddV6.closeSum_eq_farSum_of_add_small f
    (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY 0 (by omega)
  have hA : A.toNat = F.toNat := by
    simpa [A, F, hsub, hd0Full, FAddV3.farGuardBit] using hArel
  have hAeqFull : (FAddV3.closeSumAbsolute f (FAddV3.sortOperands f a b).manX
      (FAddV3.sortOperands f a b).manY (FAddV3.sortOperands f a b).subtract
      (FAddV3.sortOperands f a b).d).toNat =
      (FAddV3.farSum f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY false 0).toNat := by
    simpa [A, F] using hA
  have hAneq : A.toNat ≠ 0 := by
    have h := FAddV6.closeSumAbsolute_ne_zero_of_add f a b ha hb hleFull hsub
    simpa [A] using h
  have hApos : 0 < A.toNat := by omega
  have hXpos : 0 < s3.manX.toNat := by
    dsimp [s3]
    rw [FAddV3.sortOperands_manX]
    split
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f b hb
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f a ha
  have hYpos : 0 < s3.manY.toNat := by
    dsimp [s3]
    rw [FAddV3.sortOperands_manY]
    split
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f a ha
    · exact FAddV3.manActualOf_pos_of_finiteNonzero f b hb
  have hmanXlt : s3.manX.toNat < 2 ^ f.mBits := by
    dsimp [s3]
    rw [FAddV3.sortOperands_manX]
    split
    · exact FAddV3.manActualOf_lt_two_pow_of_subnormal f (f.expField b) (f.manField b) hboth.2
    · exact FAddV3.manActualOf_lt_two_pow_of_subnormal f (f.expField a) (f.manField a) hboth.1
  have hmanYlt : s3.manY.toNat < 2 ^ f.mBits := by
    dsimp [s3]
    rw [FAddV3.sortOperands_manY]
    split
    · exact FAddV3.manActualOf_lt_two_pow_of_subnormal f (f.expField a) (f.manField a) hboth.1
    · exact FAddV3.manActualOf_lt_two_pow_of_subnormal f (f.expField b) (f.manField b) hboth.2
  have hFtoNat := FAddV6.farSum_toNat_of_add_small f
    (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY 0
  have hFsum : F.toNat = s3.manX.toNat + s3.manY.toNat := by
    simpa [F, s3] using hFtoNat
  have hFlt_plus : F.toNat < 2 ^ (f.mBits + 1) := by
    rw [hFsum]
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hFbit1false : F.getLsbD (f.mBits + 1) = false :=
    FAddV6.getLsbD_false_of_toNat_lt F (f.mBits + 1) hFlt_plus
  have hA2false : A.getLsbD (f.mBits + 2) = false := by
    apply FAddV6.getLsbD_false_of_toNat_lt A (f.mBits + 2)
    rw [hA]
    exact F.isLt
  have hA1false : A.getLsbD (f.mBits + 1) = false := by
    rw [FAddV6.getLsbD_eq_of_toNat_eq hA (f.mBits + 1), hFbit1false]
  have hAFm : A.getLsbD f.mBits = F.getLsbD f.mBits :=
    FAddV6.getLsbD_eq_of_toNat_eq hA f.mBits
  have hfarSumS : FAddV6.farSum f s = F := by
    have h := FAddV6.farSum_eq f a b
    simpa [F, hsub, hd0Full] using h
  have hYlo : f.eMin ≤ s3.expY.toInt := by
    simpa [s3] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s3.expY.toInt ≤ f.eMax := by
    simpa [s3] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hYeq : s3.expY = BitVec.ofInt f.eBits f.eMin :=
    FAddV3.sortOperands_expY_eq_of_bothSubnormal f a b hboth.1 hboth.2
  have hYtoInt : s3.expY.toInt = f.eMin := by
    rw [hYeq]
    exact FAddV3.ofInt_eMin_toInt f hf
  by_cases hFbitM : F.getLsbD f.mBits = true
  · have hAm : A.getLsbD f.mBits = true := by
      rw [hAFm, hFbitM]
    have hleadA : FAddV3.closeLeadingZeros f A = 0 :=
      FAddV3.closeLeadingZeros_eq_zero_of_bit_m_true f A hAm
    have hout : FAddV3.closeOutputSubnormal f s3.expY
        (FAddV3.closeLeadingZeros f A) = false := by
      rw [hleadA]
      exact FAddV3.closeOutputSubnormal_false_of_leadingZeros_zero f hf s3.expY hYlo hYhi
    obtain ⟨U, R, q, hSignU, hV, hR, hq, hWexp, hrb, hsb⟩ :=
      FAddV4.close_normal_state_global f hf a b ha hb hleFull rm
        hAneq hA2false hA1false hout
    exact FAddV6.finite_correct_of_far_state f hf a b ha hb rm s u w st U R q
      rfl rfl hV hR hq hWexp hSignU hrb hsb
      hstSign hstMan hstExp hstRound hstSticky
      hfarSign hfarExp hfarMan hfarRound hfarSticky
  · have hFbitMfalse : F.getLsbD f.mBits = false := by
      cases h : F.getLsbD f.mBits
      · rfl
      · exact absurd h hFbitM
    have hFlt_m : F.toNat < 2 ^ f.mBits := by
      by_cases hge : 2 ^ f.mBits ≤ F.toNat
      · have hbit := (getLsbD_eq_true_iff_two_pow_le F f.mBits hFlt_plus).mpr hge
        rw [hFbitMfalse] at hbit
        cases hbit
      · omega
    have hAlt_m : A.toNat < 2 ^ f.mBits := by
      rw [hA]
      exact hFlt_m
    have hleadPos : 0 < FAddV3.closeLeadingZeros f A :=
      FAddV3.closeLeadingZeros_pos_of_lt f A hApos hAlt_m
    have hExpNorm' : (FAddV3.closeExpNorm f s3.expY
        (FAddV3.closeLeadingZeros f A)).toInt =
        s3.expY.toInt - (FAddV3.closeLeadingZeros f A : Int) := by
      have h := FAddV3.close_expNorm_toInt f hf s3.expY
        (FAddV3.closeLeadingZeros f A) hYlo hYhi (FAddV3.closeLeadingZeros_le_mBits f A)
      unfold FAddV3.closeExpNorm
      simpa using h
    have hlt : (FAddV3.closeExpNorm f s3.expY
        (FAddV3.closeLeadingZeros f A)).toInt < f.eMin := by
      rw [hExpNorm', hYtoInt]
      have hpos : (0 : Int) < (FAddV3.closeLeadingZeros f A : Int) := by
        exact_mod_cast hleadPos
      omega
    have hout : FAddV3.closeOutputSubnormal f s3.expY
        (FAddV3.closeLeadingZeros f A) = true := by
      unfold FAddV3.closeOutputSubnormal
      simp [hlt]
    obtain ⟨hVlt, hWexp, hrb, hsb⟩ :=
      FAddV4.close_subnormal_state_global f hf a b ha hb hleFull rm
        hAneq hA2false hA1false hout
    have hSign : u.sign = FAddV3.resultSign f a b rm := by
      simpa [u] using FAddV6.close_unrounded_sign_eq_resultSign f hf a b ha hb hleFull rm
    have hfarManF : FAddV6.farResMan f s = F.extractLsb' 0 f.mBits := by
      simp [FAddV6.farResMan, hbothTrue, hfarSumS]
    have hMag := FAddV3.resultMagnitude_eq_farSum_of_bothSubnormal f hf a b ha hb hd0Full hsub hboth
    have hMagF : FAddV3.resultMagnitude f a b = F.toNat := by
      simpa [F] using hMag
    have hUman : u.man.toNat = FAddV3.resultMagnitude f a b := by
      have huManEq : u.man = F.extractLsb' 0 f.mBits := hfarMan.symm.trans hfarManF
      rw [huManEq, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
        Nat.mod_eq_of_lt hFlt_m, hMagF]
    exact FAddV6.finite_correct_of_far_exact_state f hf a b ha hb rm s u w st
      rfl rfl hWexp hrb hsb hSign hVlt hUman
      hstSign hstMan hstExp hstRound hstSticky
      hfarSign hfarExp hfarMan hfarRound hfarSticky

theorem FAddV6.add_small_finite_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1)
    (hsub : (FAddV3.sortOperands f a b).subtract = false)
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  by_cases hd1 : (FAddV3.sortOperands f a b).d = 1
  · exact FAddV6.add_small_d1_finite_correct f hf a b ha hb hd1 hsub rm
  · have hd0 : (FAddV3.sortOperands f a b).d = 0 := by omega
    by_cases hboth : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = true ∧
        FAddV3.isSubnormalField f (f.expField b) (f.manField b) = true
    · exact FAddV6.add_small_bothSubnormal_finite_correct f hf a b ha hb hsub hboth rm
    · exact FAddV6.add_small_d0_notBoth_finite_correct f hf a b ha hb hd0 hsub hboth rm

theorem FAddV6.finite_correct_of_finiteNonzero (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b ∧
      FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
  intro s far close st
  by_cases hfar : 2 ≤ (FAddV3.sortOperands f a b).d
  · exact FAddV6.far_finite_correct f hf a b ha hb hfar rm
  · have hle : (FAddV3.sortOperands f a b).d ≤ 1 := by omega
    by_cases hsub : (FAddV3.sortOperands f a b).subtract = true
    · exact FAddV6.close_finite_correct f hf a b ha hb hle hsub rm
    · have hsubf : (FAddV3.sortOperands f a b).subtract = false := by
        cases h : (FAddV3.sortOperands f a b).subtract <;> simp_all
      exact FAddV6.add_small_finite_correct f hf a b ha hb hle hsubf rm

theorem FAddV6.step1_isNaNA (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).isNaNA = f.isNaN a := rfl

theorem FAddV6.step1_isNaNB (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).isNaNB = f.isNaN b := rfl

theorem FAddV6.step1_isSNaNA (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).isSNaNA = f.isSNaN a := rfl

theorem FAddV6.step1_isSNaNB (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).isSNaNB = f.isSNaN b := rfl

theorem FAddV6.step1_isInfA (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).isInfA = f.isInf a := rfl

theorem FAddV6.step1_isInfB (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).isInfB = f.isInf b := rfl

theorem FAddV6.step1_isZeroA (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).isZeroA = f.isZero a := rfl

theorem FAddV6.step1_isZeroB (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).isZeroB = f.isZero b := rfl

theorem FAddV6.step1_signA (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).signA = (f.signField a).getLsbD 0 := rfl

theorem FAddV6.step1_signB (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).signB = (f.signField b).getLsbD 0 := rfl

theorem FAddV6.step1_expA (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).expA = f.expField a := rfl

theorem FAddV6.step1_expB (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).expB = f.expField b := rfl

theorem FAddV6.step1_manA (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).manA = f.manField a := rfl

theorem FAddV6.step1_manB (f : Format) (a b : BitVec f.width) :
    (FAddV6.step1 f a b).manB = f.manField b := rfl

theorem FAddV6.signField_eq_ofBool (f : Format) (x : BitVec f.width) :
    BitVec.ofBool ((f.signField x).getLsbD 0) = f.signField x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  simp

theorem FAddV6.signField_eq_ofBoolElem (f : Format) (x : BitVec f.width) :
    BitVec.ofBool ((f.signField x)[0]) = f.signField x := by
  rw [← BitVec.getLsbD_eq_getElem (by omega : 0 < 1)]
  exact FAddV6.signField_eq_ofBool f x

theorem Format.isInf_eq_false_of_isNaN (f : Format) (x : BitVec f.width)
    (h : f.isNaN x = true) : f.isInf x = false := by
  unfold Format.isNaN at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hman : (f.manField x).toNat ≠ 0 := h.2
  unfold Format.isInf
  simp [hman]

theorem Format.isSNaN_eq_false_of_isInf (f : Format) (x : BitVec f.width)
    (h : f.isInf x = true) : f.isSNaN x = false := by
  unfold Format.isInf at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hman : (f.manField x).toNat = 0 := h.2
  unfold Format.isSNaN Format.isNaN
  simp [hman]

set_option linter.unusedSimpArgs false

theorem FAddV6.step4_result_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    (FAddV6.step4 f s st rm).1 =
      FAddV4.select f a b rm (FAddV4.finiteResult f rm a b) := by
  intro s far close st
  by_cases hNaN : f.isNaN a || f.isNaN b
  · rcases (by simpa [Bool.or_eq_true] using hNaN : f.isNaN a = true ∨ f.isNaN b = true) with hNa | hNb
    · simp_all [FAddV6.step4, FAddV4.select, FAddV4.qNaN, s,
        FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isInfA,
        FAddV6.step1_isInfB, FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
        FAddV6.step1_signA, FAddV6.step1_signB, FAddV6.step1_expA,
        FAddV6.step1_expB, FAddV6.step1_manA, FAddV6.step1_manB,
        FAddV6.signField_eq_ofBool, hNaN, hNa]
    · simp_all [FAddV6.step4, FAddV4.select, FAddV4.qNaN, s,
        FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isInfA,
        FAddV6.step1_isInfB, FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
        FAddV6.step1_signA, FAddV6.step1_signB, FAddV6.step1_expA,
        FAddV6.step1_expB, FAddV6.step1_manA, FAddV6.step1_manB,
        FAddV6.signField_eq_ofBool, hNaN, hNb]
  · have hNaF : f.isNaN a = false := by cases h : f.isNaN a <;> simp_all
    have hNbF : f.isNaN b = false := by cases h : f.isNaN b <;> simp_all
    by_cases hInfBoth : f.isInf a && f.isInf b
    · have hIa : f.isInf a = true := (Bool.and_eq_true_iff.mp hInfBoth).1
      have hIb : f.isInf b = true := (Bool.and_eq_true_iff.mp hInfBoth).2
      by_cases hsign : (f.signField a)[0] = (f.signField b)[0]
      · simp_all [FAddV6.step4, FAddV4.select, FAddV4.inf, s,
          FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isInfA,
          FAddV6.step1_isInfB, FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
          FAddV6.step1_signA, FAddV6.step1_signB, FAddV6.step1_expA,
          FAddV6.step1_expB, FAddV6.step1_manA, FAddV6.step1_manB,
          FAddV6.signField_eq_ofBool, hNaN, hInfBoth, hIa, hIb, hsign]
      · simp_all [FAddV6.step4, FAddV4.select, FAddV4.qNaN, s,
          FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isInfA,
          FAddV6.step1_isInfB, FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
          FAddV6.step1_signA, FAddV6.step1_signB, FAddV6.step1_expA,
          FAddV6.step1_expB, FAddV6.step1_manA, FAddV6.step1_manB,
          FAddV6.signField_eq_ofBool, hNaN, hInfBoth, hIa, hIb, hsign]
    · by_cases hIa : f.isInf a
      · have hIb : f.isInf b = false := by cases h : f.isInf b <;> simp_all
        simp_all [FAddV6.step4, FAddV4.select, FAddV4.inf, s,
          FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isInfA,
          FAddV6.step1_isInfB, FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
          FAddV6.step1_signA, FAddV6.step1_signB, FAddV6.step1_expA,
          FAddV6.step1_expB, FAddV6.step1_manA, FAddV6.step1_manB,
          FAddV6.signField_eq_ofBool, hNaN, hInfBoth, hIa, hIb]
      · have hIaf : f.isInf a = false := by cases h : f.isInf a <;> simp_all
        by_cases hIb : f.isInf b
        · have hIaF : f.isInf a = false := hIaf
          simp_all [FAddV6.step4, FAddV4.select, FAddV4.inf, s,
            FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isInfA,
            FAddV6.step1_isInfB, FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
            FAddV6.step1_signA, FAddV6.step1_signB, FAddV6.step1_expA,
            FAddV6.step1_expB, FAddV6.step1_manA, FAddV6.step1_manB,
            FAddV6.signField_eq_ofBool, hNaN, hInfBoth, hIaF, hIb]
        · have hIbf : f.isInf b = false := by cases h : f.isInf b <;> simp_all
          by_cases hZeroBoth : f.isZero a && f.isZero b
          · have hZa : f.isZero a = true := (Bool.and_eq_true_iff.mp hZeroBoth).1
            have hZb : f.isZero b = true := (Bool.and_eq_true_iff.mp hZeroBoth).2
            by_cases hsign : (f.signField a)[0] = (f.signField b)[0]
            · simp_all [FAddV6.step4, FAddV4.select, FAddV4.zero, s,
                FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isInfA,
                FAddV6.step1_isInfB, FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
                FAddV6.step1_signA, FAddV6.step1_signB, FAddV6.step1_expA,
                FAddV6.step1_expB, FAddV6.step1_manA, FAddV6.step1_manB,
                FAddV6.signField_eq_ofBool, hNaN, hInfBoth, hIaf, hIbf,
                hZeroBoth, hZa, hZb, hsign]
            · simp_all [FAddV6.step4, FAddV4.select, FAddV4.zero, s,
                FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isInfA,
                FAddV6.step1_isInfB, FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
                FAddV6.step1_signA, FAddV6.step1_signB, FAddV6.step1_expA,
                FAddV6.step1_expB, FAddV6.step1_manA, FAddV6.step1_manB,
                FAddV6.signField_eq_ofBool, hNaN, hInfBoth, hIaf, hIbf,
                hZeroBoth, hZa, hZb, hsign]
          · by_cases hZa : f.isZero a
            · have hZb : f.isZero b = false := by cases h : f.isZero b <;> simp_all
              simp_all [FAddV6.step4, FAddV4.select, FAddV4.copyOperand, s,
                FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isInfA,
                FAddV6.step1_isInfB, FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
                FAddV6.step1_signA, FAddV6.step1_signB, FAddV6.step1_expA,
                FAddV6.step1_expB, FAddV6.step1_manA, FAddV6.step1_manB,
                FAddV6.signField_eq_ofBool, FAddV6.signField_eq_ofBoolElem,
                hNaN, hInfBoth, hIaf, hIbf, hZa, hZb]
            · have hZaf : f.isZero a = false := by cases h : f.isZero a <;> simp_all
              by_cases hZb : f.isZero b
              · have hZaF : f.isZero a = false := hZaf
                simp_all [FAddV6.step4, FAddV4.select, FAddV4.copyOperand, s,
                  FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isInfA,
                  FAddV6.step1_isInfB, FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
                  FAddV6.step1_signA, FAddV6.step1_signB, FAddV6.step1_expA,
                  FAddV6.step1_expB, FAddV6.step1_manA, FAddV6.step1_manB,
                  FAddV6.signField_eq_ofBool, FAddV6.signField_eq_ofBoolElem,
                  hNaN, hInfBoth, hIaf, hIbf, hZaF, hZb]
              · have hZbf : f.isZero b = false := by cases h : f.isZero b <;> simp_all
                have hfin := FAddV6.finite_correct_of_finiteNonzero f hf a b
                  (FAddV4.finiteNonzero_of_not_special f a hZaf hIaf hNaF)
                  (FAddV4.finiteNonzero_of_not_special f b hZbf hIbf hNbF) rm
                have hfinRes : FAddV6.finiteRes f st rm = FAddV4.finiteResult f rm a b := by
                  simpa [s, far, close, st] using hfin.1
                have hstep : (FAddV6.step4 f s st rm).1 = FAddV6.finiteRes f st rm := by
                  simp [FAddV6.step4, s,
                    FAddV6.step1_isNaNA, FAddV6.step1_isNaNB,
                    FAddV6.step1_isInfA, FAddV6.step1_isInfB,
                    FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
                    hNaF, hNbF, hIaf, hIbf, hZaf, hZbf]
                rw [hstep, hfinRes]
                simp [FAddV4.select, s,
                  FAddV6.step1_isNaNA, FAddV6.step1_isNaNB,
                  FAddV6.step1_isInfA, FAddV6.step1_isInfB,
                  FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
                  hNaF, hNbF, hIaf, hIbf, hZaf, hZbf]

theorem FAddV6.step4_flags_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) :
    let s := FAddV6.step1 f a b
    let far := FAddV6.step2Far f s rm
    let close := FAddV6.step2Close f s rm
    let st := FAddV6.step3 f s far close
    (FAddV6.step4 f s st rm).2 = FAddV5.specFlags f a b rm := by
  intro s far close st
  by_cases hNaN : f.isNaN a || f.isNaN b
  · rcases (by simpa [Bool.or_eq_true] using hNaN : f.isNaN a = true ∨ f.isNaN b = true) with hNa | hNb
    · have hIa : f.isInf a = false := Format.isInf_eq_false_of_isNaN f a hNa
      have hFinA : f.isFiniteNonzeroB a = false := by simp [Format.isFiniteNonzeroB, hNa]
      simp_all [FAddV6.step4, FAddV5.specFlags, Flags.zero, s,
        FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isSNaNA,
        FAddV6.step1_isSNaNB, FAddV6.step1_isInfA, FAddV6.step1_isInfB,
        hNaN, hNa, hIa, hFinA]
    · have hIb : f.isInf b = false := Format.isInf_eq_false_of_isNaN f b hNb
      have hFinB : f.isFiniteNonzeroB b = false := by simp [Format.isFiniteNonzeroB, hNb]
      simp_all [FAddV6.step4, FAddV5.specFlags, Flags.zero, s,
        FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isSNaNA,
        FAddV6.step1_isSNaNB, FAddV6.step1_isInfA, FAddV6.step1_isInfB,
        hNaN, hNb, hIb, hFinB]
  · have hNaF : f.isNaN a = false := by cases h : f.isNaN a <;> simp_all
    have hNbF : f.isNaN b = false := by cases h : f.isNaN b <;> simp_all
    have hSNa : f.isSNaN a = false := by simp [Format.isSNaN, hNaF]
    have hSNb : f.isSNaN b = false := by simp [Format.isSNaN, hNbF]
    by_cases hInfBoth : f.isInf a && f.isInf b
    · have hIa : f.isInf a = true := (Bool.and_eq_true_iff.mp hInfBoth).1
      have hIb : f.isInf b = true := (Bool.and_eq_true_iff.mp hInfBoth).2
      have hFinA : f.isFiniteNonzeroB a = false := by simp [Format.isFiniteNonzeroB, hIa]
      have hFinB : f.isFiniteNonzeroB b = false := by simp [Format.isFiniteNonzeroB, hIb]
      by_cases hsign : (f.signField a)[0] = (f.signField b)[0]
      · have hsignBool : ((f.signField a)[0] !=
            (f.signField b)[0]) = false := by simp [hsign]
        simp_all [FAddV6.step4, FAddV5.specFlags, Flags.zero, s,
          FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isSNaNA,
          FAddV6.step1_isSNaNB, FAddV6.step1_isInfA, FAddV6.step1_isInfB,
          FAddV6.step1_signA, FAddV6.step1_signB,
          hNaF, hNbF, hSNa, hSNb, hInfBoth, hIa, hIb, hFinA, hFinB,
          hsign, hsignBool]
      · have hsignBool : ((f.signField a)[0] !=
            (f.signField b)[0]) = true := by
          cases ha : (f.signField a)[0] <;>
            cases hb : (f.signField b)[0] <;> simp_all
        simp_all [FAddV6.step4, FAddV5.specFlags, Flags.zero, s,
          FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isSNaNA,
          FAddV6.step1_isSNaNB, FAddV6.step1_isInfA, FAddV6.step1_isInfB,
          FAddV6.step1_signA, FAddV6.step1_signB,
          hNaF, hNbF, hSNa, hSNb, hInfBoth, hIa, hIb, hFinA, hFinB,
          hsign, hsignBool]
    · by_cases hIa : f.isInf a
      · have hIb : f.isInf b = false := by cases h : f.isInf b <;> simp_all
        have hFinA : f.isFiniteNonzeroB a = false := by simp [Format.isFiniteNonzeroB, hIa]
        simp_all [FAddV6.step4, FAddV5.specFlags, Flags.zero, s,
          FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isSNaNA,
          FAddV6.step1_isSNaNB, FAddV6.step1_isInfA, FAddV6.step1_isInfB,
          hNaF, hNbF, hSNa, hSNb, hInfBoth, hIa, hIb, hFinA]
      · have hIaf : f.isInf a = false := by cases h : f.isInf a <;> simp_all
        by_cases hIb : f.isInf b
        · have hFinB : f.isFiniteNonzeroB b = false := by simp [Format.isFiniteNonzeroB, hIb]
          simp_all [FAddV6.step4, FAddV5.specFlags, Flags.zero, s,
            FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isSNaNA,
            FAddV6.step1_isSNaNB, FAddV6.step1_isInfA, FAddV6.step1_isInfB,
            hNaF, hNbF, hSNa, hSNb, hInfBoth, hIa, hIaf, hIb, hFinB]
        · have hIbf : f.isInf b = false := by cases h : f.isInf b <;> simp_all
          by_cases hZeroBoth : f.isZero a && f.isZero b
          · have hZa : f.isZero a = true := (Bool.and_eq_true_iff.mp hZeroBoth).1
            have hZb : f.isZero b = true := (Bool.and_eq_true_iff.mp hZeroBoth).2
            have hFinA : f.isFiniteNonzeroB a = false := by simp [Format.isFiniteNonzeroB, hZa]
            simp_all [FAddV6.step4, FAddV5.specFlags, Flags.zero, s,
              FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isSNaNA,
              FAddV6.step1_isSNaNB, FAddV6.step1_isInfA, FAddV6.step1_isInfB,
              FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
              hNaF, hNbF, hSNa, hSNb, hInfBoth, hIa, hIaf, hIb, hIbf,
              hZeroBoth, hZa, hZb, hFinA]
            split <;> simp
          · by_cases hZa : f.isZero a
            · have hZb : f.isZero b = false := by cases h : f.isZero b <;> simp_all
              have hFinA : f.isFiniteNonzeroB a = false := by simp [Format.isFiniteNonzeroB, hZa]
              simp_all [FAddV6.step4, FAddV5.specFlags, Flags.zero, s,
                FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isSNaNA,
                FAddV6.step1_isSNaNB, FAddV6.step1_isInfA, FAddV6.step1_isInfB,
                FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
                hNaF, hNbF, hSNa, hSNb, hInfBoth, hIa, hIaf, hIb, hIbf,
                hZeroBoth, hZa, hZb, hFinA]
            · have hZaf : f.isZero a = false := by cases h : f.isZero a <;> simp_all
              by_cases hZb : f.isZero b
              · have hFinB : f.isFiniteNonzeroB b = false := by simp [Format.isFiniteNonzeroB, hZb]
                simp_all [FAddV6.step4, FAddV5.specFlags, Flags.zero, s,
                  FAddV6.step1_isNaNA, FAddV6.step1_isNaNB, FAddV6.step1_isSNaNA,
                  FAddV6.step1_isSNaNB, FAddV6.step1_isInfA, FAddV6.step1_isInfB,
                  FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
                  hNaF, hNbF, hSNa, hSNb, hInfBoth, hIa, hIaf, hIb, hIbf,
                  hZeroBoth, hZa, hZaf, hZb, hFinB]
              · have hZbf : f.isZero b = false := by cases h : f.isZero b <;> simp_all
                have hfin := FAddV6.finite_correct_of_finiteNonzero f hf a b
                  (FAddV4.finiteNonzero_of_not_special f a hZaf hIaf hNaF)
                  (FAddV4.finiteNonzero_of_not_special f b hZbf hIbf hNbF) rm
                have hfinFlags : FAddV6.finiteFlags f st = FAddV5.specFlags f a b rm := by
                  simpa [s, far, close, st] using hfin.2
                have hstep : (FAddV6.step4 f s st rm).2 = FAddV6.finiteFlags f st := by
                  simp [FAddV6.step4, s,
                    FAddV6.step1_isNaNA, FAddV6.step1_isNaNB,
                    FAddV6.step1_isInfA, FAddV6.step1_isInfB,
                    FAddV6.step1_isZeroA, FAddV6.step1_isZeroB,
                    hNaF, hNbF, hIaf, hIbf, hZaf, hZbf]
                rw [hstep, hfinFlags]

theorem FAddV6_correct : FAddV6_correct_statement := by
  unfold FAddV6_correct_statement
  intro f hf a b rm tm
  let s := FAddV6.step1 f a b
  let far := FAddV6.step2Far f s rm
  let close := FAddV6.step2Close f s rm
  let st := FAddV6.step3 f s far close
  have hstepRes := FAddV6.step4_result_correct f hf a b rm
  have hstepRes' : (FAddV6.step4 f s st rm).1 =
      FAddV4.select f a b rm (FAddV4.finiteResult f rm a b) := by
    simpa [s, far, close, st] using hstepRes
  have hstepFlags := FAddV6.step4_flags_correct f hf a b rm
  have hstepFlags' : (FAddV6.step4 f s st rm).2 = FAddV5.specFlags f a b rm := by
    simpa [s, far, close, st] using hstepFlags
  have h4 := FAddV4_correct f hf a b rm tm
  have hsel : FAddV4.select f a b rm (FAddV4.finiteResult f rm a b) =
      FAddV4.spec f a b rm := by
    have hfst := congrArg Prod.fst h4
    simpa [FAddV4] using hfst
  change FAddV6.step4 f s st rm = FAddV6.spec f a b rm
  apply Prod.ext
  · simpa [FAddV6.spec, FAddV6.specResult, FAddV5.specResult] using
      hstepRes'.trans hsel
  · simpa [FAddV6.spec, FAddV6.specFlags] using hstepFlags'

end Fpu
