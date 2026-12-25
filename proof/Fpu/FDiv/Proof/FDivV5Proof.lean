import Fpu.FDiv.Impl.FDivV5
import Fpu.FDiv.Spec.FDivV5Spec
import Fpu.FDiv.Proof.FDivV4Proof
import Fpu.FDiv.Proof.FDivV3Proof
import Fpu.BasicLemmas
import Lean.Elab.Tactic.Omega

/-!
# Correctness of FDivV5

The result path is V4.  The flag proof relates the hardware tiny/inexact
conditions to the V3 mathematical exact quotient remainders.
-/

namespace Fpu

/-- On a finite nonzero input, the V4 overflow bit is the specification's
overflow predicate. -/
theorem FDivV5.overflowOf_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV4.overflowOf f a b rm =
      decide (FDivV3.specExp f a b rm > 2 ^ f.eBits - 2) := by
  unfold FDivV4.overflowOf
  exact decide_eq_decide.mpr (FDivV4.overflow_iff f hf a b ha hb rm)

/-- On the subnormal branch, the shifted round/sticky bits encode the scaled
subnormal remainder. -/
theorem FDivV5.sub_bits_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : FDivV3.outputSubnormal f a b = true) :
    (FDivV3.roundBitAfterShift f a b
        || FDivV3.stickyBitAfterShift f a b) =
      (decide (FDivV3.specSubDen f a b
          ≤ 2 * FDivV3.specSubRem f a b)
        || decide (2 * FDivV3.specSubRem f a b
          % FDivV3.specSubDen f a b ≠ 0)) := by
  have hB : 0 < FDivV3.manActual f b :=
    FDivV3.manActual_pos f hf b hb
  have hrem : FDivV3.specRem f a b < FDivV3.manActual f b :=
    FDivV3.specRem_lt f hf a b ha hb
  have hshift : FDivV3.rightShift f a b = FDivV3.specShift f a b :=
    FDivV3.rightShift_eq_spec f hf a b ha hb
  have hr : 1 ≤ FDivV3.specShift f a b := by
    rw [← hshift]
    exact FDivV3.rightShift_pos f hf a b ha hb hsub
  have hqeq : FDivV3.normalizedQ f a b = FDivV3.specQ f a b :=
    FDivV3.normalizedQ_eq_specQ f hf a b ha hb
  have hround : FDivV3.roundBitAfterShift f a b =
      decide (FDivV3.specSubDen f a b ≤ 2 * FDivV3.specSubRem f a b) := by
    unfold FDivV3.roundBitAfterShift
    rw [ite_eq_left hsub, hqeq, hshift]
    change decide (FDivV3.specQ f a b / 2 ^ (FDivV3.specShift f a b - 1)
        % 2 = 1) = decide (FDivV3.manActual f b * 2 ^ FDivV3.specShift f a b
          ≤ 2 * ((FDivV3.specQ f a b % 2 ^ FDivV3.specShift f a b)
            * FDivV3.manActual f b + FDivV3.specRem f a b))
    rw [FDivV3.div_mod_two_bit_eq _ _ hr]
    rw [FDivV3.sub_round_eq _ _ _ _ hB hrem hr]
  have hsticky : FDivV3.stickyBitAfterShift f a b =
      decide (2 * FDivV3.specSubRem f a b
        % FDivV3.specSubDen f a b ≠ 0) := by
    unfold FDivV3.stickyBitAfterShift
    rw [ite_eq_left hsub, hqeq, hshift]
    change (FDivV3.oldStickyBit f a b || FDivV3.oldRoundBit f a b
        || decide (FDivV3.specQ f a b
          % 2 ^ (FDivV3.specShift f a b - 1) ≠ 0)) = _
    rw [FDivV3.oldStickyBit_eq f hf a b ha hb,
      FDivV3.oldRoundBit_eq f hf a b ha hb]
    change (decide (2 * FDivV3.specRem f a b
          % FDivV3.manActual f b ≠ 0)
        || decide (FDivV3.manActual f b ≤ 2 * FDivV3.specRem f a b)
        || decide (FDivV3.specQ f a b
          % 2 ^ (FDivV3.specShift f a b - 1) ≠ 0)) = _
    rw [Bool.or_comm (decide (2 * FDivV3.specRem f a b
          % FDivV3.manActual f b ≠ 0))
        (decide (FDivV3.manActual f b ≤ 2 * FDivV3.specRem f a b))]
    rw [FDivV2.bool_nonzero (FDivV3.manActual f b)
      (FDivV3.specRem f a b) hB hrem]
    rw [FDivV3.sub_sticky_eq (FDivV3.manActual f b) (FDivV3.specQ f a b)
      (FDivV3.specRem f a b) (FDivV3.specShift f a b) hB hrem hr]
    rfl
  rw [hround, hsticky]

/-- The discard-nonzero condition of the finite path agrees with the
specification's remainder-nonzero condition. -/
theorem FDivV5.discard_iff (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FDivV3.roundBitAfterShift f a b
        || FDivV3.stickyBitAfterShift f a b) =
      decide (FDivV5.specRemainder f a b ≠ 0) := by
  by_cases hsub : FDivV3.outputSubnormal f a b = true
  · have hsub_spec : FDivV3.specSubnormal f a b = true := by
      rw [← FDivV3.outputSubnormal_eq_spec f hf a b ha hb]
      exact hsub
    have hB : 0 < FDivV3.manActual f b :=
      FDivV3.manActual_pos f hf b hb
    have hDpos : 0 < FDivV3.specSubDen f a b := by
      unfold FDivV3.specSubDen
      exact Nat.mul_pos hB (Nat.two_pow_pos _)
    have hTlt : FDivV3.specSubRem f a b < FDivV3.specSubDen f a b :=
      FDivV3.specSubRem_lt f hf a b ha hb
    rw [FDivV5.sub_bits_eq f hf a b ha hb hsub]
    have hnonzero := FDivV2.bool_nonzero (FDivV3.specSubDen f a b)
      (FDivV3.specSubRem f a b) hDpos hTlt
    rw [hnonzero]
    unfold FDivV5.specRemainder
    rw [ite_eq_left hsub_spec]
  · have hsub_false : FDivV3.outputSubnormal f a b = false :=
      Bool.eq_false_iff.mpr hsub
    have hsub_spec_false : FDivV3.specSubnormal f a b = false := by
      rw [← FDivV3.outputSubnormal_eq_spec f hf a b ha hb]
      exact hsub_false
    have hnot : ¬ (FDivV3.outputSubnormal f a b = true) := hsub
    have hB : 0 < FDivV3.manActual f b :=
      FDivV3.manActual_pos f hf b hb
    have hrem : FDivV3.specRem f a b < FDivV3.manActual f b :=
      FDivV3.specRem_lt f hf a b ha hb
    have hrb : FDivV3.roundBitAfterShift f a b = FDivV3.oldRoundBit f a b := by
      unfold FDivV3.roundBitAfterShift
      rw [ite_eq_right hnot]
    have hsb : FDivV3.stickyBitAfterShift f a b = FDivV3.oldStickyBit f a b := by
      unfold FDivV3.stickyBitAfterShift
      rw [ite_eq_right hnot]
    rw [hrb, hsb, FDivV3.oldRoundBit_eq f hf a b ha hb,
      FDivV3.oldStickyBit_eq f hf a b ha hb]
    rw [FDivV2.bool_nonzero (FDivV3.manActual f b)
      (FDivV3.specRem f a b) hB hrem]
    unfold FDivV5.specRemainder
    rw [ite_eq_right (by rw [← FDivV3.outputSubnormal_eq_spec f hf a b ha hb]; exact hnot)]

/-- The hardware after-rounding tininess signal agrees with the specification
on finite nonzero inputs. -/
theorem FDivV5.tinyAfterRound_eq_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV5.tinyAfterRound f a b rm =
      FDivV5.specTinyAfterRound f a b rm := by
  have hadj : FDivV3.expAdj f a b = FDivV3.specExpAdj f a b :=
    FDivV3.expAdj_eq_spec f hf a b ha hb
  have hq := FDivV3.specQ_bounds f hf a b ha hb
  have hstep := FDivV3.step3Man_toNat f hf a b ha hb
  have hB : 0 < FDivV3.manActual f b :=
    FDivV3.manActual_pos f hf b hb
  have hrem : FDivV3.specRem f a b < FDivV3.manActual f b :=
    FDivV3.specRem_lt f hf a b ha hb
  have hcond :
      decide ((FDivV3.step3Man f a b).toNat = 2 ^ f.mBits - 1)
        = decide (FDivV3.specQ f a b = 2 ^ (f.mBits + 1) - 1) := by
    apply decide_eq_decide.mpr
    constructor <;> intro h <;> omega
  have hlogic := FDivV2.roundingLogic_eq rm
    (FDivV3.specSignOf f a b)
    (FDivV3.manActual f b) (FDivV3.specQ f a b)
    (FDivV3.specRem f a b) hB hrem
  have hlogicEq :
      (FDivV2.roundingLogic rm (FDivV3.resSignOf f a b)
          (FDivV3.oldRoundBit f a b) (FDivV3.oldStickyBit f a b)
          ((FDivV3.step3Man f a b).getLsbD 0))
        = FDivV2.roundIncrementBool rm (FDivV3.specSignOf f a b)
            (FDivV3.manActual f b) (FDivV3.specQ f a b)
            (FDivV3.specRem f a b) := by
    rw [FDivV3.resSignOf_eq_spec, FDivV3.oldRoundBit_eq f hf a b ha hb,
      FDivV3.oldStickyBit_eq f hf a b ha hb,
      FDivV3.step3ManLsb_eq f hf a b ha hb]
    exact hlogic
  have hnotlogic :
      (! FDivV2.roundIncrementBool rm (FDivV3.specSignOf f a b)
          (FDivV3.manActual f b) (FDivV3.specQ f a b)
          (FDivV3.specRem f a b))
        = decide (FDivV3.normalIncrement f a b rm = 0) := by
    by_cases hc : FDivV2.roundIncrementBool rm (FDivV3.specSignOf f a b)
        (FDivV3.manActual f b) (FDivV3.specQ f a b)
        (FDivV3.specRem f a b) = true
    · have hnorm : FDivV3.normalIncrement f a b rm = 1 := by
        unfold FDivV3.normalIncrement FDivV2.roundIncrement
        simp [hc]
      rw [hc]
      simp [hnorm]
    · have hcf : FDivV2.roundIncrementBool rm (FDivV3.specSignOf f a b)
          (FDivV3.manActual f b) (FDivV3.specQ f a b)
          (FDivV3.specRem f a b) = false := Bool.eq_false_iff.mpr hc
      have hnorm : FDivV3.normalIncrement f a b rm = 0 := by
        unfold FDivV3.normalIncrement FDivV2.roundIncrement
        simp [hcf]
      rw [hcf]
      simp [hnorm]
  unfold FDivV5.tinyAfterRound FDivV5.specTinyAfterRound
  rw [hadj]
  dsimp only
  have hcondIff :
      ((FDivV3.step3Man f a b).toNat = 2 ^ f.mBits - 1)
        ↔ (FDivV3.specQ f a b = 2 ^ (f.mBits + 1) - 1) := by
    constructor <;> intro h <;> omega
  by_cases hlt : FDivV3.specExpAdj f a b < (f.eMin : Int) - 1
  · simp [hlt]
  · by_cases hgt : (f.eMin : Int) - 1 < FDivV3.specExpAdj f a b
    · simp [hlt, hgt]
    · by_cases hcondQ : FDivV3.specQ f a b = 2 ^ (f.mBits + 1) - 1
      · have hcondM : (FDivV3.step3Man f a b).toNat = 2 ^ f.mBits - 1 :=
          hcondIff.mpr hcondQ
        have hnotlogic' : FDivV2.roundIncrementBool rm
            (FDivV3.specSignOf f a b) (FDivV3.manActual f b)
            (FDivV3.specQ f a b) (FDivV3.specRem f a b)
            = ! decide (FDivV3.normalIncrement f a b rm = 0) := by
          have := congrArg Bool.not hnotlogic
          simpa using this
        simpa [hlt, hgt, hcondQ, hcondM, hlogicEq] using hnotlogic'
      · have hcondM : (FDivV3.step3Man f a b).toNat ≠ 2 ^ f.mBits - 1 := by
          intro h
          exact hcondQ (hcondIff.mp h)
        simp [hlt, hgt, hcondQ, hcondM]

/-- Model and specification flags agree for all inputs. -/
theorem FDivV5.flags_eq_specFlags (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) :
    FDivV5.flags f a b rm tm = FDivV5.specFlags f a b rm tm := by
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · have hfinA : f.isFiniteNonzeroB a = true := (Bool.and_eq_true_iff.mp hfin).1
    have hfinB : f.isFiniteNonzeroB b = true := (Bool.and_eq_true_iff.mp hfin).2
    have ha : f.isFiniteNonzero a :=
      (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
    have hb : f.isFiniteNonzero b :=
      (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
    have hover := FDivV5.overflowOf_eq f hf a b ha hb rm
    have hdisc := FDivV5.discard_iff f hf a b ha hb
    have htiny_before :
        FDivV3.outputSubnormal f a b = FDivV3.specSubnormal f a b :=
      FDivV3.outputSubnormal_eq_spec f hf a b ha hb
    have htiny_after := FDivV5.tinyAfterRound_eq_spec f hf a b ha hb rm
    unfold FDivV5.flags FDivV5.specFlags
    simp only [hfin, Bool.true_and, hover, hdisc]
    cases tm with
    | before =>
        simp [htiny_before]
    | after =>
        simp [FDivV5.specTinyAfterRound, htiny_after]
  · have hfinFalse : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfin
    unfold FDivV5.flags FDivV5.specFlags
    simp [hfinFalse]

/-- FDivV5 returns the V4 result and the specified exception flags. -/
theorem FDivV5_correct : FDivV5_correct_statement := by
  unfold FDivV5_correct_statement
  intro f hf a b rm tm
  have h4 := FDivV4_correct f hf a b rm tm
  have hflags := FDivV5.flags_eq_specFlags f hf a b rm tm
  unfold FDivV5 FDivV5.spec FDivV5.specResult
  rw [h4, hflags]

end Fpu
