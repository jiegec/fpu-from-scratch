import Fpu.FDiv.Impl.FDivV4
import Fpu.FDiv.Spec.FDivV4Spec
import Fpu.FDiv.Proof.FDivV3Proof
import Fpu.BasicLemmas
import Lean.Elab.Tactic.Omega

/-!
# Correctness of FDivV4

The finite nonzero path is the proven V3 rounding path.  This file establishes
that overflow detection agrees with the V3 specification and that the
special-value selector chooses the same canonical result as the specification.
-/

namespace Fpu

/-- The format bias is at least one. -/
theorem FDivV4.bias_pos (f : Format) (hf : f.Valid) : 1 ≤ f.bias := by
  have hw : 1 ≤ f.eBits - 1 := by
    have := hf.1
    omega
  have hp : 2 ≤ 2 ^ (f.eBits - 1) := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2) hw
    simpa using h
  unfold Format.bias
  omega

/-- `2^eBits - 2 = 2 * bias`. -/
theorem FDivV4.two_bias_nat (f : Format) (hf : f.Valid) :
    2 ^ f.eBits - 2 = 2 * f.bias := by
  have hw1 : 1 ≤ f.eBits := by
    have := hf.1
    omega
  have hpow : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) := by
    calc
      2 ^ f.eBits = 2 ^ ((f.eBits - 1) + 1) := by
        congr 1
        omega
      _ = 2 ^ (f.eBits - 1) * 2 := Nat.pow_succ 2 (f.eBits - 1)
      _ = 2 * 2 ^ (f.eBits - 1) := Nat.mul_comm _ _
  have hp : 1 ≤ 2 ^ (f.eBits - 1) := Nat.one_le_two_pow
  unfold Format.bias
  rw [hpow]
  omega


/-- `FDivV4.resSignOf` agrees with the V3 specification's sign. -/
theorem FDivV4.resSignOf_eq_spec (f : Format) (a b : BitVec f.width) :
    FDivV4.resSignOf f a b = FDivV3.specSignOf f a b := rfl

/-- A non-special operand (not zero, infinity, or NaN) is finite nonzero. -/
theorem FDivV4.finiteNonzero_of_not_special (f : Format) (x : BitVec f.width)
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

/-- The normal-path hardware carry equals the specification's carry criterion. -/
theorem FDivV4.carry_normal_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode)
    (hsub : FDivV3.outputSubnormal f a b = false) :
    FDivV3.carryAfterPlusOf f a b rm =
      decide (FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
        = 2 ^ (f.mBits + 1)) := by
  have hq := FDivV3.specQ_bounds f hf a b ha hb
  have hM := FDivV3.resManAfterShift_toNat_normal f hf a b ha hb hsub
  have hinc := FDivV3.incrementNat_eq_normal f hf a b ha hb rm hsub
  unfold FDivV3.carryAfterPlusOf
  rw [hM, hinc]
  apply decide_eq_decide.mpr
  constructor <;> intro h <;> omega

/-- Hardware overflow detection agrees with the specification's overflow
criterion on finite nonzero operands. -/
theorem FDivV4.overflow_iff (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV3.expDivAdjAfterPlus f a b rm > (f.eMax : Int)
      ↔ FDivV3.specExp f a b rm > 2 ^ f.eBits - 2 := by
  have hout := FDivV3.outputSubnormal_eq_spec f hf a b ha hb
  have hbias_nat := FDivV4.bias_pos f hf
  have hbias_int : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hbias_nat
  have hmax_nat := FDivV4.two_bias_nat f hf
  by_cases hsub : FDivV3.outputSubnormal f a b = true
  · have hsub_spec : FDivV3.specSubnormal f a b = true := by
      rw [← hout]
      exact hsub
    have hmodel_le : FDivV3.expDivAdjAfterPlus f a b rm ≤ -(f.bias : Int) + 1 := by
      unfold FDivV3.expDivAdjAfterPlus FDivV3.expDivAdjAfterShift
      rw [ite_eq_left hsub]
      by_cases hc : FDivV3.carryAfterPlusOf f a b rm = true
      · rw [ite_eq_left hc]
        omega
      · have hnot : ¬ (FDivV3.carryAfterPlusOf f a b rm = true) := hc
        rw [ite_eq_right hnot]
        omega
    have hmodel_not : ¬ FDivV3.expDivAdjAfterPlus f a b rm > (f.eMax : Int) := by
      have hemax : (f.eMax : Int) = (f.bias : Int) := rfl
      omega
    have hspec_le_one : FDivV3.specExp f a b rm ≤ 1 := by
      unfold FDivV3.specExp
      rw [ite_eq_left hsub_spec]
      dsimp only
      by_cases h : FDivV3.specSubMan f a b
          + FDivV3.subnormalIncrement f a b rm = 2 ^ f.mBits
      · rw [ite_eq_left h]
        omega
      · rw [ite_eq_right h]
        omega
    have hmax_ge : 2 ≤ 2 ^ f.eBits - 2 := by
      rw [hmax_nat]
      omega
    have hspec_not : ¬ FDivV3.specExp f a b rm > 2 ^ f.eBits - 2 := by omega
    constructor
    · intro h
      exact absurd h hmodel_not
    · intro h
      exact absurd h hspec_not
  · have hsub_false : FDivV3.outputSubnormal f a b = false :=
      Bool.eq_false_iff.mpr hsub
    have hsub_spec_false : FDivV3.specSubnormal f a b = false := by
      rw [← hout]
      exact hsub_false
    have hsub_spec_not : ¬ (FDivV3.specSubnormal f a b = true) :=
      Bool.eq_false_iff.mp hsub_spec_false
    have hnot : ¬ (FDivV3.outputSubnormal f a b = true) := hsub
    have hq := FDivV3.specQ_bounds f hf a b ha hb
    have hM := FDivV3.resManAfterShift_toNat_normal f hf a b ha hb hsub_false
    have hinc := FDivV3.incrementNat_eq_normal f hf a b ha hb rm hsub_false
    have hcarry := FDivV4.carry_normal_eq f hf a b ha hb rm hsub_false
    have hspec_adj : FDivV3.expAdj f a b = FDivV3.specExpAdj f a b :=
      FDivV3.expAdj_eq_spec f hf a b ha hb
    have hge : (f.eMin : Int) ≤ FDivV3.specExpAdj f a b := by
      have hnotlt : ¬ (FDivV3.expAdj f a b < (f.eMin : Int)) := by
        intro hlt
        have : FDivV3.outputSubnormal f a b = true := by
          unfold FDivV3.outputSubnormal
          exact decide_eq_true hlt
        rw [this] at hsub
        exact hsub rfl
      rw [hspec_adj] at hnotlt
      omega
    have hcarryInt :
        (if FDivV3.carryAfterPlusOf f a b rm then (1 : Int) else 0)
          = (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
              = 2 ^ (f.mBits + 1) then (1 : Int) else 0) := by
      by_cases hc : FDivV3.carryAfterPlusOf f a b rm = true
      · have hprop : FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
            = 2 ^ (f.mBits + 1) := by
          have := (Bool.eq_iff_iff.mp hcarry).mp hc
          exact of_decide_eq_true this
        rw [ite_eq_left hc, ite_eq_left hprop]
      · have hnotc : ¬ (FDivV3.carryAfterPlusOf f a b rm = true) := hc
        have hprop : ¬ (FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
            = 2 ^ (f.mBits + 1)) := by
          intro heq
          apply hc
          rw [hcarry]
          exact decide_eq_true heq
        rw [ite_eq_right hnotc, ite_eq_right hprop]
    have hmodel : FDivV3.expDivAdjAfterPlus f a b rm =
        FDivV3.specExpAdj f a b
          + (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
              = 2 ^ (f.mBits + 1) then (1 : Int) else 0) := by
      unfold FDivV3.expDivAdjAfterPlus FDivV3.expDivAdjAfterShift
      rw [ite_eq_right hnot, hspec_adj, hcarryInt]
    have hspecExp : FDivV3.specExp f a b rm =
        (FDivV3.specExpAdj f a b
          + (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
              = 2 ^ (f.mBits + 1) then (1 : Int) else 0)
          + (f.bias : Int)).toNat := by
      unfold FDivV3.specExp
      rw [ite_eq_right hsub_spec_not]
    have hcarry_le : (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
        = 2 ^ (f.mBits + 1) then (1 : Int) else 0) ≤ 1 := by
      split <;> omega
    have hnonneg : (0 : Int) ≤ FDivV3.specExpAdj f a b
        + (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
            = 2 ^ (f.mBits + 1) then (1 : Int) else 0)
        + (f.bias : Int) := by
      have hemin : (f.eMin : Int) = 1 - (f.bias : Int) := rfl
      omega
    have htoNat : (((FDivV3.specExpAdj f a b
          + (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
              = 2 ^ (f.mBits + 1) then (1 : Int) else 0)
          + (f.bias : Int)).toNat) : Int) =
        FDivV3.specExpAdj f a b
          + (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
              = 2 ^ (f.mBits + 1) then (1 : Int) else 0)
          + (f.bias : Int) :=
      Int.toNat_of_nonneg hnonneg
    have hRHS : (FDivV3.specExpAdj f a b
          + (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
              = 2 ^ (f.mBits + 1) then (1 : Int) else 0)
          + (f.bias : Int)).toNat > 2 ^ f.eBits - 2
        ↔ (2 * (f.bias : Int) < FDivV3.specExpAdj f a b
          + (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
              = 2 ^ (f.mBits + 1) then (1 : Int) else 0)
          + (f.bias : Int)) := by
      rw [hmax_nat]
      constructor
      · intro h
        have h' : ((2 * f.bias : Nat) : Int) <
            (((FDivV3.specExpAdj f a b
              + (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
                  = 2 ^ (f.mBits + 1) then (1 : Int) else 0)
              + (f.bias : Int)).toNat) : Int) := by exact_mod_cast h
        have hc : ((2 * f.bias : Nat) : Int) = 2 * (f.bias : Int) := by
          rw [Int.natCast_mul]
          simp
        rwa [htoNat, hc] at h'
      · intro h
        have hc : ((2 * f.bias : Nat) : Int) = 2 * (f.bias : Int) := by
          rw [Int.natCast_mul]
          simp
        have h' : ((2 * f.bias : Nat) : Int) <
            (((FDivV3.specExpAdj f a b
              + (if FDivV3.specQ f a b + FDivV3.normalIncrement f a b rm
                  = 2 ^ (f.mBits + 1) then (1 : Int) else 0)
              + (f.bias : Int)).toNat) : Int) := by
          rw [htoNat, hc]
          exact h
        exact Int.ofNat_lt.mp h'
    rw [hspecExp, hmodel, hRHS]
    have hemax : (f.eMax : Int) = (f.bias : Int) := rfl
    rw [hemax]
    constructor <;> intro h <;> omega

/-- Finite-path model and specification agree on finite nonzero operands. -/
theorem FDivV4.finiteResult_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV4.finiteResult f a b rm = FDivV4.finiteSpec f a b rm := by
  have hover : FDivV4.overflowOf f a b rm =
      decide (FDivV3.specExp f a b rm > 2 ^ f.eBits - 2) := by
    unfold FDivV4.overflowOf
    exact decide_eq_decide.mpr (FDivV4.overflow_iff f hf a b ha hb rm)
  unfold FDivV4.finiteResult FDivV4.finiteSpec
  rw [hover]
  by_cases hov : decide (FDivV3.specExp f a b rm > 2 ^ f.eBits - 2) = true
  · have hprop : FDivV3.specExp f a b rm > 2 ^ f.eBits - 2 :=
      of_decide_eq_true hov
    rw [ite_eq_left hov, ite_eq_left hprop, FDivV4.resSignOf_eq_spec]
  · have hnot : ¬ (FDivV3.specExp f a b rm > 2 ^ f.eBits - 2) := by
      intro h
      apply hov
      exact decide_eq_true h
    rw [ite_eq_right hov, ite_eq_right hnot, FDivV4.resSignOf_eq_spec]
    have hexp := FDivV3.resExpOf_eq_spec f hf a b ha hb rm
    have hman := FDivV3.resManFinalOf_eq_spec f hf a b ha hb rm
    rw [hman, hexp]
    unfold FDivV3.spec
    rfl

/-- FDivV4 computes the specified result for all inputs (special values,
normal and subnormal finite values, and overflow), with flags clear. -/
theorem FDivV4_correct : FDivV4_correct_statement := by
  unfold FDivV4_correct_statement
  intro f hf a b rm tm
  unfold FDivV4 FDivV4.spec
  congr 1
  unfold FDivV4.select
  by_cases hza : f.isZero a = true
  · simp [hza]
  · have hzaf : f.isZero a = false := Bool.eq_false_iff.mpr hza
    by_cases hia : f.isInf a = true
    · simp [hzaf, hia]
    · have hiaf : f.isInf a = false := Bool.eq_false_iff.mpr hia
      by_cases hna : f.isNaN a = true
      · simp [hzaf, hiaf, hna]
      · have hnaf : f.isNaN a = false := Bool.eq_false_iff.mpr hna
        by_cases hzb : f.isZero b = true
        · simp [hzaf, hiaf, hnaf, hzb]
        · have hzbf : f.isZero b = false := Bool.eq_false_iff.mpr hzb
          by_cases hib : f.isInf b = true
          · simp [hzaf, hiaf, hnaf, hzbf, hib]
          · have hibf : f.isInf b = false := Bool.eq_false_iff.mpr hib
            by_cases hnb : f.isNaN b = true
            · simp [hzaf, hiaf, hnaf, hzbf, hibf, hnb]
            · have hnbf : f.isNaN b = false := Bool.eq_false_iff.mpr hnb
              have hfinA := FDivV4.finiteNonzero_of_not_special f a hzaf hiaf hnaf
              have hfinB := FDivV4.finiteNonzero_of_not_special f b hzbf hibf hnbf
              simp [hzaf, hiaf, hnaf, hzbf, hibf, hnbf]
              exact FDivV4.finiteResult_eq_spec f hf a b hfinA hfinB rm

end Fpu
