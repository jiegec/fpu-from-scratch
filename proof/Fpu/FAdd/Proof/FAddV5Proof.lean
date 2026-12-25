import Fpu.FAdd.Spec.FAddV5Spec
import Fpu.FAdd.Proof.FAddV4Proof
import Fpu.BasicLemmas

/-!
# FAddV5 correctness proof
-/

namespace Fpu

/-- Overflow-flag equivalence and the discarded-bit characterization, on a
normalized finite state. -/
theorem FAddV5.finite_flags_of_state (f : Format) (hf : f.Valid)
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
    (FAddV5.finiteOverflow f rm u w =
        decide (FAddV3.specExp f a b rm > 2 ^ f.eBits - 2)) ∧
      ((u.roundBit || u.stickyBit) = decide (FAddV3.specR f a b ≠ 0)) := by
  constructor
  · have hov := FAddV4.overflow_iff_of_state f hf a b ha hb rm u w U R q
      hV hR hq hWexp hSign hrb hsb
    unfold FAddV5.finiteOverflow
    by_cases h : f.eMax < (if FAddV4.roundCarry f rm u then
        w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp).toInt
    · have h' : FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 := hov.mp h
      simp [h, h']
    · have h' : ¬ FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 :=
        fun hh => h (hov.mpr hh)
      simp [h, h']
  · have hRspec := FAddV3.specR_eq_of_state f a b u U R q hV hR hq
    have hround := FAddV4.round_sticky_iff_R f u U R hR hrb hsb
    rw [hRspec]
    by_cases hR0 : R = 0
    · have hb : (u.roundBit || u.stickyBit) = false := by
        cases h : (u.roundBit || u.stickyBit) <;> simp_all
      simp [hR0, hb]
    · have hroundT : (u.roundBit || u.stickyBit) = true := by
        simpa using hround.mpr hR0
      simp [hR0, hroundT]

/-- A zero/subnormal exact result has no overflow and no discarded bits. -/
theorem FAddV5.finiteOverflow_false (f : Format) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f)
    (hWexp : w.exp.toInt = -(f.bias : Int))
    (hrb : u.roundBit = false) (hsb : u.stickyBit = false) :
    FAddV5.finiteOverflow f rm u w = false := by
  have hcarry : FAddV4.roundCarry f rm u = false :=
    FAddV4.roundCarry_false f rm u hrb hsb
  unfold FAddV5.finiteOverflow
  have hnotov : ¬ f.eMax < (if FAddV4.roundCarry f rm u then
      w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp).toInt := by
    rw [hcarry]
    simp only [Bool.false_eq_true, ite_false]
    rw [hWexp]
    have hb0 : (0 : Int) ≤ (f.bias : Int) := Int.natCast_nonneg _
    change ¬ (f.bias : Int) < -(f.bias : Int)
    omega
  simp [hnotov]

/-- Flag relations on zero/subnormal exact results. -/
theorem FAddV5.finite_flags_of_exact (f : Format)
    (a b : BitVec f.width) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f)
    (hWexp : w.exp.toInt = -(f.bias : Int))
    (hrb : u.roundBit = false) (hsb : u.stickyBit = false)
    (hspec0 : FAddV3.specExp f a b rm = 0)
    (hspecR0 : FAddV3.specR f a b = 0) :
    (FAddV5.finiteOverflow f rm u w =
        decide (FAddV3.specExp f a b rm > 2 ^ f.eBits - 2)) ∧
      ((u.roundBit || u.stickyBit) = decide (FAddV3.specR f a b ≠ 0)) := by
  have hfalse := FAddV5.finiteOverflow_false f rm u w hWexp hrb hsb
  constructor
  · rw [hfalse, hspec0]
    simp
  · rw [hspecR0, hrb, hsb]
    simp

/-- The implementation overflow condition and discarded bits agree with the
V3 specification on every finite nonzero input. -/
theorem FAddV5.finite_flags_relations (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    (FAddV5.finiteOverflow f rm (FAddV3.unrounded f rm a b)
        (FAddV4.unrounded f rm a b) =
      decide (FAddV3.specExp f a b rm > 2 ^ f.eBits - 2)) ∧
    (((FAddV3.unrounded f rm a b).roundBit ||
        (FAddV3.unrounded f rm a b).stickyBit) =
      decide (FAddV3.specR f a b ≠ 0)) := by
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  change (FAddV5.finiteOverflow f rm u w =
      decide (FAddV3.specExp f a b rm > 2 ^ f.eBits - 2)) ∧
    ((u.roundBit || u.stickyBit) = decide (FAddV3.specR f a b ≠ 0))
  by_cases hfar : 2 ≤ (FAddV3.sortOperands f a b).d
  · obtain ⟨U, R, q, hSign, hU, hV, hR, hq, hWexp, hrb, hsb⟩ :=
      FAddV4.far_state_global f hf a b ha hb hfar rm
    exact FAddV5.finite_flags_of_state f hf a b ha hb rm u w U R q
      hV hR hq hWexp hSign hrb hsb
  · have hle : (FAddV3.sortOperands f a b).d ≤ 1 := by omega
    let sumAbs := FAddV3.closeSumAbsolute f
      (FAddV3.sortOperands f a b).manX (FAddV3.sortOperands f a b).manY
      (FAddV3.sortOperands f a b).subtract (FAddV3.sortOperands f a b).d
    by_cases hzero : sumAbs.toNat = 0
    · obtain ⟨hMag0, hWexp, hrb, hsb⟩ :=
        FAddV4.close_zero_state_global f hf a b ha hb hle rm (by simpa [sumAbs] using hzero)
      have hVlt : FAddV3.resultMagnitude f a b < 2 ^ f.mBits := by
        rw [hMag0]
        exact Nat.two_pow_pos f.mBits
      have hspec0 : FAddV3.specExp f a b rm = 0 :=
        FAddV3.specExp_eq_zero_of_lt f a b rm hVlt
      have hspecR0 : FAddV3.specR f a b = 0 :=
        FAddV3.specR_eq_zero_of_lt f a b hVlt
      exact FAddV5.finite_flags_of_exact f a b rm u w hWexp hrb hsb hspec0 hspecR0
    · by_cases hbit2 : sumAbs.getLsbD (f.mBits + 2) = true
      · obtain ⟨U, R, q, hSign, hU, hV, hR, hq, hWexp, hrb, hsb⟩ :=
          FAddV4.close_top2_state_global f hf a b ha hb hle rm
            (by simpa [sumAbs] using hbit2)
        exact FAddV5.finite_flags_of_state f hf a b ha hb rm u w U R q
          hV hR hq hWexp hSign hrb hsb
      · have hbit2f : sumAbs.getLsbD (f.mBits + 2) = false := by
          cases h : sumAbs.getLsbD (f.mBits + 2) <;> simp_all
        by_cases hbit1 : sumAbs.getLsbD (f.mBits + 1) = true
        · obtain ⟨U, R, q, hSign, hU, hV, hR, hq, hWexp, hrb, hsb⟩ :=
            FAddV4.close_top1_state_global f hf a b ha hb hle rm
              (by simpa [sumAbs] using hbit2f) (by simpa [sumAbs] using hbit1)
          exact FAddV5.finite_flags_of_state f hf a b ha hb rm u w U R q
            hV hR hq hWexp hSign hrb hsb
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
            have hspecR0 : FAddV3.specR f a b = 0 :=
              FAddV3.specR_eq_zero_of_lt f a b hVlt
            exact FAddV5.finite_flags_of_exact f a b rm u w hWexp hrb hsb hspec0 hspecR0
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
            exact FAddV5.finite_flags_of_state f hf a b ha hb rm u w U R q
              hV hR hq hWexp hSign hrb hsb


theorem FAddV5.flags_eq_specFlags (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) :
    FAddV5.flags f a b rm = FAddV5.specFlags f a b rm := by
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · have hfinA : f.isFiniteNonzeroB a = true := (Bool.and_eq_true_iff.mp hfin).1
    have hfinB : f.isFiniteNonzeroB b = true := (Bool.and_eq_true_iff.mp hfin).2
    have ha : f.isFiniteNonzero a := (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
    have hb : f.isFiniteNonzero b := (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
    have hrel := FAddV5.finite_flags_relations f hf a b ha hb rm
    unfold FAddV5.flags FAddV5.specFlags
    simp [hfin, hrel.1, hrel.2]
  · have hfinFalse : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false := by
      cases h : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b)
      · rfl
      · exact absurd h hfin
    unfold FAddV5.flags FAddV5.specFlags
    simp [hfinFalse]

theorem FAddV5_correct : FAddV5_correct_statement := by
  unfold FAddV5_correct_statement
  intro f hf a b rm tm
  have h4 := FAddV4_correct f hf a b rm tm
  have hflags := FAddV5.flags_eq_specFlags f hf a b rm
  simp [FAddV5, FAddV5.spec, FAddV5.specResult, h4, hflags]

end Fpu
