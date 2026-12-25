import Fpu.FAdd.Proof.FAddV5Proof
import Fpu.FAdd.Spec.FAddV5SpecFloatLib
import Lean.Elab.Tactic.Omega
import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
import FloatLib.Floats.Formats.BinaryInterchange.Model.Lean
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Proof
import FloatLib.Floats.Formats.BinaryInterchange.Status.Proof
import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Classification
import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Rounding
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Directed.Dyadic
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Directed.Runtime
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Proof
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Reference
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.OperationStatus
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Round
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Sum
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Comparison.Overflow
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rounded
import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedProof

set_option linter.style.longFile 0

/-!
# FAddV5 against FloatLib's IEEE-754 specification

This file proves the formal IEEE-754 conformance of FAddV5 against FloatLib, using the
specification definitions in `Fpu.FAdd.Spec.FAddV5SpecFloatLib`.
The intended conclusion compares FAddV5 with FloatLib's reference `Model.add` and its
`status := true` outcome, on the same format, without using a separate numerical test.

The proof covers both the no-padding case `f.pad = 0` and arbitrary padding via
`stripPadFormat` / `stripPadWord`.  For a format `f` and its mapped
FloatLib format `fl = toFloatFormat f hf`, the target is:

```lean
let ours := FAddV5 f a b rm tm
let x := toModel f hf a
let y := toModel f hf b
let ref := Model.add x y (mode := toIEEEMode rm) (status := true)
-- non-NaN results agree word-for-word; NaN results only need both to be NaN
-- and all five flags agree
```

The current file establishes the format and field mapping, the classification
correspondences, the exact-sum/dyadic bridge for finite operands, the quotient-rounding
theorem `roundQuot_eq_roundIncrement`, the packed-magnitude identity
`packedMagnitude_eq_roundQuot`, `roundDyadic_scaled_bits`,
`roundDyadic_addDyadic_bits`, the finite-operand result theorems
`modelAdd_finite_toNat_spec`, `modelAdd_both_zero_toNat_spec`,
`modelAdd_one_zero_left_toNat_spec`, and `modelAdd_one_zero_right_toNat_spec`, and the
NaN/infinity result-agreement theorems `resultAgrees_nan`, `resultAgrees_inf_same`,
`resultAgrees_inf_opposite`, `resultAgrees_inf_left`, and `resultAgrees_inf_right`.
The finite theorems cover all finite operands in the no-padding case and all five
rounding modes: FloatLib's `Model.add` result and the Fpu `FAddV5.specResult` have the
same bit pattern.  `resultAgrees_all` combines all input classes, and
`resultAgrees_impl` connects the actual `FAddV5` implementation to the value of
FloatLib's `status := true` outcome.  For flags, `flags_nonfinite` covers NaN and
infinity operands, while `flags_finite_zero` covers finite operands with at least one
zero.  For finite nonzero operands, `dyadicRoundingOverflows_iff_overflows` identifies
FloatLib's dyadic overflow predicate with the real-valued overflow predicate
`AlgebraicRounding.Overflows`, and `maxFiniteDyadic_toReal_minSub`,
`overflowLimit_toReal_minSub`, and `overflowMidpoint_toReal_minSub` express the three
overflow thresholds in units of the smallest subnormal.  The overflow conditions for all
five directions are now `roundExp_RTZ_gt_iff`, `roundExp_RNE_gt_iff`,
`roundExp_RNA_gt_iff`, `roundExp_RUP_gt_iff`, and `roundExp_RDN_gt_iff`; the nearest
cases use the midpoint arithmetic `midUnits_eq`, `midUnits_bounds`,
`midUnits_le_iff`, `RNE_carry_iff`, and `RNA_carry_iff`, while the directed cases use
`maxFiniteUnits_bounds`, `maxFiniteUnits_lt_iff`, and the directed carry lemmas.  The
canonical thresholds are linked by `overflowMidpoint_le_canonical`,
`overflowLimit_le_canonical`, and `maxFinite_lt_canonical`, and
`dyadicRoundingOverflows_exact_iff` transfers the actual exact-sum overflow predicate to
`FAddV3.roundExp`.  For the finite nonzero inexact comparison, `model_ofFields_toReal_normal`,
`model_ofFields_toReal_subnormal`, `model_ofFields_toNatBits`,
`roundDyadic_eq_ofFields_of_no_overflow`,
`roundDyadic_canonical_eq_ofFields_of_no_overflow`,
`roundFields_value_units_nat`, and `canonical_roundDyadic_toReal` identify the rounded
model with its packed fields and compute its real value from the rounded quotient;
`roundDyadic_exact_toReal` transfers this to the actual exact sum, and
`cmpDyadic_exact_rounded_eq_iff_specR` proves
`cmpDyadic exact rounded = .eq ↔ specR = 0` when there is no overflow.  The flag work is
assembled by `flags_finite_nonzero`, `flags_finite_nonzero_zero_sum`,
`flags_finite_zero`, `flags_nonfinite`, `flags_all`, and `flags_impl`.  Padding is reduced
to the no-padding format by `stripPadFormat` and `stripPadWord`; `specResult_stripPadWord`,
`stripPad_specFlags`, `resultAgreesPad`, and `resultAgreesPad_of_resultAgrees_stripPadWord`
transfer the no-padding result and flag statements.  The final theorem `final_pad` covers
every valid format (including general `eBits` / `mBits` and tf32 padding), all inputs, all
five rounding modes, and both tininess modes; it states the padded result relation
`resultAgreesPad` and equality of all five IEEE status flags.  `final_pad_value` and
`final_pad_plain` state the result relation directly against the plain `Model.add` result
and the flag relation against the `status := true` outcome.
-/

namespace FAddV5IEEE

open Fpu
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The FloatLib format has the same width as the Fpu format when there is no padding. -/
theorem bitWidth_eq (f : Format) (hpad : f.pad = 0) (hf : f.Valid) :
    (toFloatFormat f hf).bitWidth = f.width := by
  unfold toFloatFormat FloatFormat.ieee FloatFormat.bitWidth Format.width
  simp [hpad]

/-- Sign bits agree under the field mapping. -/
theorem signBit_toModel (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    Model.signBit (toModel f hf x) = (f.signField x).getLsbD 0 := by
  unfold toModel
  simp

/-- Exponent fields agree under the field mapping. -/
theorem expField_toModel (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    Model.expField (toModel f hf x) = (f.expField x).toNat := by
  unfold toModel
  rw [Model.expField_ofFields_of_lt]
  exact expField_toNat_lt f x

/-- Fraction fields agree under the field mapping. -/
theorem fracField_toModel (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    Model.fracField (toModel f hf x) = (f.manField x).toNat := by
  unfold toModel
  rw [Model.fracField_ofFields_of_lt]
  exact manField_toNat_lt f x

/-- Natural-number equality and decidability agree as Booleans. -/
theorem nat_beq_eq_decide (a b : Nat) : (a == b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · have hb : (a == b) = false := by
      cases hq : a == b
      · rfl
      · exact absurd (beq_iff_eq.mp hq) h
    simp [hb, h]

/-- Natural-number inequality and the negation of equality agree as Booleans. -/
theorem nat_bne_eq_not_decide (a b : Nat) : (a != b) = !decide (a = b) := by
  change (!(a == b)) = !decide (a = b)
  rw [nat_beq_eq_decide]

theorem encoding_toFloatFormat (f : Format) (hf : f.Valid) :
    (toFloatFormat f hf).encoding = .ieee := rfl

theorem expAllOnesNat_toFloatFormat (f : Format) (hf : f.Valid) :
    (toFloatFormat f hf).expAllOnesNat = 2 ^ f.eBits - 1 := by
  unfold toFloatFormat FloatFormat.ieee FloatFormat.expAllOnesNat
  rfl

theorem fracWidth_toFloatFormat (f : Format) (hf : f.Valid) :
    (toFloatFormat f hf).fracWidth = f.mBits := rfl

theorem exponentBias_toFloatFormat (f : Format) (hf : f.Valid) :
    (toFloatFormat f hf).exponentBias = f.bias := by
  unfold toFloatFormat FloatFormat.ieee FloatFormat.ieeeBias Format.bias
  rfl

theorem minSubnormalExponent_toFloatFormat (f : Format) (hf : f.Valid) :
    (toFloatFormat f hf).minSubnormalExponent = (f.eMin : Int) - f.mBits := by
  unfold toFloatFormat FloatFormat.ieee FloatFormat.ieeeBias FloatFormat.minSubnormalExponent
    FloatFormat.minNormalExponent Format.eMin Format.bias
  rfl

/-- IEEE NaN classification agrees with the Fpu NaN classification. -/
theorem IEEE_isNaN_toModel (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    Model.IEEE.isNaN (toModel f hf x) = f.isNaN x := by
  rw [Model.IEEE.isNaN, expAllOnesNat_toFloatFormat, expField_toModel, fracField_toModel]
  simp [Format.isNaN, nat_beq_eq_decide, nat_bne_eq_not_decide]

/-- NaNs correspond under the field mapping. -/
theorem isNaN_toModel (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    Model.isNaN (toModel f hf x) = f.isNaN x := by
  change Model.IEEE.isNaN (toModel f hf x) = f.isNaN x
  exact IEEE_isNaN_toModel f hf x

/-- Infinities correspond under the field mapping. -/
theorem isInfinite_toModel (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    Model.isInfinite (toModel f hf x) = f.isInf x := by
  change Model.IEEE.isInfinite (toModel f hf x) = f.isInf x
  rw [Model.IEEE.isInfinite, expAllOnesNat_toFloatFormat, expField_toModel, fracField_toModel]
  simp [Format.isInf, nat_beq_eq_decide]

/-- Zeros correspond under the field mapping. -/
theorem isZero_toModel (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    Model.isZero (toModel f hf x) = f.isZero x := by
  change Model.IEEE.isZero (toModel f hf x) = f.isZero x
  rw [Model.IEEE.isZero, expField_toModel, fracField_toModel]
  simp [Format.isZero, nat_beq_eq_decide]

/-- Signaling NaNs correspond under the field mapping. -/
theorem isSignaling_toModel (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    Model.isSignaling (toModel f hf x) = f.isSNaN x := by
  change Model.IEEE.isSignaling (toModel f hf x) = f.isSNaN x
  rw [Model.IEEE.isSignaling, IEEE_isNaN_toModel]
  have hq := Model.and_quietBit_eq_zero_iff (toModel f hf x)
  rw [fracField_toModel, fracWidth_toFloatFormat] at hq
  rw [hq, Format.isSNaN]
  rfl

/-- The Fpu magnitude in minimum-subnormal units is the decoded dyadic scaled to that unit. -/
theorem magnitudeUnits_eq_toDyadic (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (d : FloatLib.Numerics.Dyadic)
    (hd : Model.toDyadic? (toModel f hf x) = some d) :
    FAddV3.magnitudeUnits f x =
      d.significand * 2 ^ (d.exponent - (toFloatFormat f hf).minSubnormalExponent).toNat := by
  have hmin := minSubnormalExponent_toFloatFormat f hf
  have hbias := exponentBias_toFloatFormat f hf
  have hfracw := fracWidth_toFloatFormat f hf
  have hExpM := expField_toModel f hf x
  have hFracM := fracField_toModel f hf x
  rcases Model.toDyadic?_some_cases hd with hzero | hsub | hnorm
  · rcases hzero with ⟨hs, _⟩
    have hMzero := Model.isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero hd hs
    have hzeroF := isZero_toModel f hf x
    rw [hzeroF] at hMzero
    simp [Format.isZero, Bool.and_eq_true] at hMzero
    dsimp [FAddV3.magnitudeUnits]
    simp [hMzero.1, hMzero.2, hs]
  · rcases hsub with ⟨he, _, hs, hdExp⟩
    have he' : (f.expField x).toNat = 0 := by simpa [hExpM] using he
    have hs' : d.significand = (f.manField x).toNat := by simpa [hFracM] using hs
    have hrel : d.exponent - (toFloatFormat f hf).minSubnormalExponent = 0 := by
      rw [hdExp, hmin]
      ring
    dsimp [FAddV3.magnitudeUnits]
    simp [he', hs', hrel]
  · rcases hnorm with ⟨he0, hs, hdExp⟩
    have he0' : (f.expField x).toNat ≠ 0 := by simpa [hExpM] using he0
    have hs' : d.significand = 2 ^ f.mBits + (f.manField x).toNat := by
      rw [hs, hfracw, Model.pow2_eq_two_pow, hFracM]
    have hdExp' : d.exponent = (f.expField x).toNat - f.bias - f.mBits := by
      rw [hdExp, hExpM, hbias, hfracw]
      simp only [Int.ofNat_eq_natCast]
    have hrel : (d.exponent - (toFloatFormat f hf).minSubnormalExponent).toNat =
        (f.expField x).toNat - 1 := by
      rw [hdExp', hmin]
      unfold Format.eMin Format.bias
      have hX : ((f.expField x).toNat : Int) -
          ((2 ^ (f.eBits - 1) - 1 : Nat) : Int) - (f.mBits : Int) -
          ((1 : Int) - ((2 ^ (f.eBits - 1) - 1 : Nat) : Int) - (f.mBits : Int)) =
          ((f.expField x).toNat : Int) - 1 := by
        ring
      have htoNat : (↑(f.expField x).toNat - 1 : Int).toNat =
          (f.expField x).toNat - 1 := by
        have hpos : 1 ≤ (f.expField x).toNat := by omega
        rw [show (↑(f.expField x).toNat - 1 : Int) =
          ((f.expField x).toNat - 1 : Nat) by omega]
        exact Int.toNat_natCast _
      rw [hX, htoNat]
    dsimp [FAddV3.magnitudeUnits]
    rw [hs', hrel]
    simp [he0']

/-- The decoded dyadic has the sign of the mapped word. -/
theorem negative_eq_signField (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (d : FloatLib.Numerics.Dyadic)
    (hd : Model.toDyadic? (toModel f hf x) = some d) :
    d.negative = (f.signField x).getLsbD 0 := by
  rw [Model.sign_eq_signBit_of_toDyadic?_some hd, signBit_toModel]

/-- On the grid of `2^c`, a dyadic's real value is its scaled integer times `2^c`. -/
theorem dyadicUnits_toReal (d : FloatLib.Numerics.Dyadic) (c : Int)
    (h : c ≤ d.exponent) :
    d.toReal = (dyadicUnits d c : ℝ) * (2 : ℝ) ^ c := by
  unfold dyadicUnits
  unfold FloatLib.Numerics.Dyadic.toReal
  have hexp : d.exponent = ((d.exponent - c).toNat : Int) + c := by omega
  conv_lhs => rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  push_cast
  ring

/-- Adding two dyadics on the grid `2^c` keeps the result exponent at least `c`. -/
theorem addDyadic_exponent_ge (d1 d2 : FloatLib.Numerics.Dyadic) (c : Int)
    (h1 : c ≤ d1.exponent) (h2 : c ≤ d2.exponent) (hc : c ≤ 0) :
    c ≤ (Model.addDyadic d1 d2).exponent := by
  unfold Model.addDyadic FloatLib.Numerics.Dyadic.add FloatLib.Numerics.Dyadic.addFields
  dsimp only
  by_cases h1z : d1.significand = 0
  · simp [h1z]
    by_cases h2z : d2.significand = 0
    · simp [h2z]
      exact hc
    · simp [h2z]
      exact h2
  · simp [h1z]
    by_cases h2z : d2.significand = 0
    · simp [h2z]
      exact h1
    · simp [h2z]
      by_cases hle : d1.exponent ≤ d2.exponent
      · simp [hle]
        split_ifs <;> simp_all
      · simp [hle]
        split_ifs <;> simp_all

/-- Scaled dyadic addition is addition of the scaled integer values. -/
theorem dyadicUnits_add (d1 d2 : FloatLib.Numerics.Dyadic) (c : Int)
    (h1 : c ≤ d1.exponent) (h2 : c ≤ d2.exponent) (hc : c ≤ 0) :
    dyadicUnits (Model.addDyadic d1 d2) c =
      dyadicUnits d1 c + dyadicUnits d2 c := by
  let s := Model.addDyadic d1 d2
  have hs : c ≤ s.exponent := addDyadic_exponent_ge d1 d2 c h1 h2 hc
  have hreal_s := dyadicUnits_toReal s c hs
  have hreal_1 := dyadicUnits_toReal d1 c h1
  have hreal_2 := dyadicUnits_toReal d2 c h2
  have hadd : s.toReal = d1.toReal + d2.toReal := by
    simpa [s] using Model.Dyadic.toReal_addDyadic d1 d2
  have hEq : (dyadicUnits s c : ℝ) * (2 : ℝ) ^ c =
      ((dyadicUnits d1 c + dyadicUnits d2 c : Int) : ℝ) * (2 : ℝ) ^ c := by
    rw [← hreal_s, hadd, hreal_1, hreal_2]
    push_cast
    ring
  have hpow : (2 : ℝ) ^ c ≠ 0 := zpow_ne_zero c (by norm_num : (2 : ℝ) ≠ 0)
  exact Int.cast_injective (mul_right_cancel₀ hpow hEq)

/-- The Fpu minimum subnormal exponent is nonpositive. -/
theorem minSubnormalExponent_toFloatFormat_le_zero (f : Format) (hf : f.Valid) :
    (toFloatFormat f hf).minSubnormalExponent ≤ 0 := by
  rw [minSubnormalExponent_toFloatFormat]
  unfold Format.eMin
  have hbias : 1 ≤ f.bias := by
    unfold Format.bias
    have he : 1 ≤ f.eBits - 1 := by
      have hbits : 2 ≤ f.eBits := hf.1
      omega
    have hpow : 2 ≤ 2 ^ (f.eBits - 1) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (f.eBits - 1) := Nat.pow_le_pow_right (by decide) he
    omega
  have hmI : (1 : Int) ≤ (f.mBits : Int) := by exact_mod_cast hf.2
  omega

/-- The Fpu signed exact value is the decoded dyadic's scaled integer value. -/
theorem signedUnits_eq_dyadicUnits (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (d : FloatLib.Numerics.Dyadic)
    (hd : Model.toDyadic? (toModel f hf x) = some d) :
    FAddV3.signedUnits f x =
      dyadicUnits d (toFloatFormat f hf).minSubnormalExponent := by
  have hmag := magnitudeUnits_eq_toDyadic f hf x d hd
  have hneg := negative_eq_signField f hf x d hd
  cases hsign : (f.signField x).getLsbD 0
  · have hdneg : d.negative = false := hneg.trans hsign
    have hsign' : (f.signField x)[0] = false := by
      rw [← BitVec.getLsbD_eq_getElem (by omega)]
      exact hsign
    simp [FAddV3.signedUnits, dyadicUnits, FloatLib.Numerics.Dyadic.signedSignificand,
      hsign', hdneg, hmag]
  · have hdneg : d.negative = true := hneg.trans hsign
    have hsign' : (f.signField x)[0] = true := by
      rw [← BitVec.getLsbD_eq_getElem (by omega)]
      exact hsign
    simp [FAddV3.signedUnits, dyadicUnits, FloatLib.Numerics.Dyadic.signedSignificand,
      hsign', hdneg, hmag]

/-- The Fpu exact signed sum is the scaled integer value of the dyadic sum. -/
theorem exactSum_eq_dyadicSum (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2) :
    FAddV3.exactSum f a b =
      dyadicUnits (Model.addDyadic d1 d2) (toFloatFormat f hf).minSubnormalExponent := by
  let c := (toFloatFormat f hf).minSubnormalExponent
  have hc : c ≤ 0 := minSubnormalExponent_toFloatFormat_le_zero f hf
  have h1exp : c ≤ d1.exponent :=
    (Model.toDyadic?_significand_lt_and_minSubnormalExponent_le (toModel f hf a) hd1).2
  have h2exp : c ≤ d2.exponent :=
    (Model.toDyadic?_significand_lt_and_minSubnormalExponent_le (toModel f hf b) hd2).2
  have hsumUnits := dyadicUnits_add d1 d2 c h1exp h2exp hc
  have hsign1 := signedUnits_eq_dyadicUnits f hf a d1 hd1
  have hsign2 := signedUnits_eq_dyadicUnits f hf b d2 hd2
  unfold FAddV3.exactSum
  rw [hsign1, hsign2]
  exact hsumUnits.symm

private theorem pow_two_succ_eq (u : Nat) (hu : 0 < u) :
    2 ^ u = 2 * 2 ^ (u - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, u = n + 1 := ⟨u - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]

private theorem roundQuot_nearest_eq (q r u : Nat) (hu : 0 < u) (hr : r < 2 ^ u) :
    (if r = 0 then q else if 2 * r < 2 ^ u then q else
      if 2 ^ u < 2 * r then q + 1 else if q % 2 = 0 then q else q + 1)
      = q + if (2 ^ (u - 1) < r ∨ (r = 2 ^ (u - 1) ∧ q % 2 = 1)) then 1 else 0 := by
  have hpow := pow_two_succ_eq u hu
  have hhalf : 0 < 2 ^ (u - 1) := Nat.two_pow_pos _
  by_cases hr0 : r = 0
  · have hcond : ¬ (2 ^ (u - 1) < r ∨ (r = 2 ^ (u - 1) ∧ q % 2 = 1)) := by omega
    have hne : (0 : Nat) ≠ 2 ^ (u - 1) := by omega
    simp [hr0, hcond, hne]
  · by_cases hlt : r < 2 ^ (u - 1)
    · have h2lt : 2 * r < 2 ^ u := by omega
      have hcond : ¬ (2 ^ (u - 1) < r ∨ (r = 2 ^ (u - 1) ∧ q % 2 = 1)) := by omega
      simp [hr0, h2lt, hcond]
    · by_cases heq : r = 2 ^ (u - 1)
      · have h2notlt : ¬ 2 * r < 2 ^ u := by omega
        have h2notgt : ¬ 2 ^ u < 2 * r := by omega
        simp [hr0, h2notlt, h2notgt, heq, hpow]
        by_cases hparity : q % 2 = 0
        · simp [hparity]
        · have hodd : q % 2 = 1 := by omega
          simp [hodd]
      · have hgt : 2 ^ (u - 1) < r := by omega
        have h2notlt : ¬ 2 * r < 2 ^ u := by omega
        have h2gt : 2 ^ u < 2 * r := by omega
        have hcond : 2 ^ (u - 1) < r ∨ (r = 2 ^ (u - 1) ∧ q % 2 = 1) := by omega
        simp [hr0, h2notlt, h2gt, hcond]

private theorem roundQuot_nearestAway_eq (q r u : Nat) (hu : 0 < u) (hr : r < 2 ^ u) :
    (if r = 0 then q else if 2 * r < 2 ^ u then q else q + 1)
      = q + if 2 ^ (u - 1) ≤ r then 1 else 0 := by
  have hpow := pow_two_succ_eq u hu
  have hhalf : 0 < 2 ^ (u - 1) := Nat.two_pow_pos _
  by_cases hr0 : r = 0
  · simp [hr0]
  · by_cases hlt : 2 * r < 2 ^ u
    · have hcond : ¬ 2 ^ (u - 1) ≤ r := by omega
      simp [hr0, hlt, hcond]
    · have hcond : 2 ^ (u - 1) ≤ r := by omega
      simp [hr0, hlt, hcond]

private theorem roundQuot_up_eq (q r : Nat) (sign : Bool) :
    (if r = 0 then q else if sign then q else q + 1)
      = q + if (!sign ∧ 0 < r) then 1 else 0 := by
  cases sign <;> by_cases hr : r = 0 <;> simp [hr]

private theorem roundQuot_down_eq (q r : Nat) (sign : Bool) :
    (if r = 0 then q else if sign then q + 1 else q)
      = q + if (sign ∧ 0 < r) then 1 else 0 := by
  cases sign <;> by_cases hr : r = 0 <;> simp [hr]

theorem roundQuot_eq_roundIncrement (f : Format) (V : Nat) (sign : Bool)
    (rm : Fpu.RoundingMode) :
    let u := Nat.log2 V - f.mBits
    let q := V / 2 ^ u
    let r := V % 2 ^ u
    Model.Policy.roundQuot (toIEEEMode rm).toRoundingMode sign 0 V (2 ^ u)
      = q + FAddV3.roundIncrement rm sign q r u := by
  dsimp only
  by_cases hu0 : Nat.log2 V - f.mBits = 0
  · rw [hu0]
    cases rm <;>
      simp [toIEEEMode, Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool, Nat.mod_one, Nat.div_one]
  · have hu : 0 < Nat.log2 V - f.mBits := Nat.pos_of_ne_zero hu0
    let u := Nat.log2 V - f.mBits
    let q := V / 2 ^ u
    let r := V % 2 ^ u
    have hr : r < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos _)
    cases rm
    · -- RNE
      simp only [toIEEEMode, Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      simp only [beq_iff_eq, decide_eq_true_eq]
      rw [roundQuot_nearest_eq q r u hu hr]
    · -- RTZ
      simp only [toIEEEMode, Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      simp only [beq_iff_eq, decide_eq_true_eq]
      simp
    · -- RUP
      simp only [toIEEEMode, Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      simp only [beq_iff_eq, decide_eq_true_eq]
      rw [roundQuot_up_eq q r sign]
      simp [Bool.and_eq_true, decide_eq_true_eq, q, r, u]
    · -- RDN
      simp only [toIEEEMode, Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      simp only [beq_iff_eq, decide_eq_true_eq]
      rw [roundQuot_down_eq q r sign]
      simp [Bool.and_eq_true, decide_eq_true_eq, q, r, u]
    · -- RNA
      simp only [toIEEEMode, Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      simp only [beq_iff_eq, decide_eq_true_eq]
      rw [roundQuot_nearestAway_eq q r u hu hr]

theorem log2_sub_div_bounds (V m : Nat) (hV : 2 ^ m ≤ V) :
    let e := Nat.log2 V
    let u := e - m
    2 ^ m ≤ V / 2 ^ u ∧ V / 2 ^ u < 2 ^ (m + 1) := by
  have hVne : V ≠ 0 := by
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  have hlog := (Nat.log2_eq_iff hVne).mp rfl
  have he : m ≤ Nat.log2 V := by
    by_contra h
    have hlt : Nat.log2 V + 1 ≤ m := by omega
    have hpow : 2 ^ (Nat.log2 V + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hlt
    omega
  have hu_eq : Nat.log2 V - m + m = Nat.log2 V := by omega
  have hpow : 2 ^ (Nat.log2 V) = 2 ^ (Nat.log2 V - m) * 2 ^ m := by
    conv_lhs => rw [← hu_eq, Nat.pow_add]
  constructor
  · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), Nat.mul_comm, ← hpow]
    exact hlog.1
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have hpow2 : 2 ^ (m + 1) * 2 ^ (Nat.log2 V - m) = 2 ^ (Nat.log2 V + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow2]
    exact hlog.2

theorem log2_sub_eq_zero_of_lt (V m : Nat) (hV : V < 2 ^ m) :
    Nat.log2 V - m = 0 := by
  by_cases hV0 : V = 0
  · simp [hV0]
  have hlog := (Nat.log2_eq_iff hV0).mp rfl
  have hlt : Nat.log2 V < m := by
    by_contra h
    have hle : m ≤ Nat.log2 V := by omega
    have hpow : 2 ^ m ≤ 2 ^ (Nat.log2 V) := Nat.pow_le_pow_right (by decide) hle
    omega
  omega

theorem roundIncrement_zero_rem (rm : Fpu.RoundingMode) (sign : Bool) (q : Nat) :
    FAddV3.roundIncrement rm sign q 0 0 = 0 := by
  cases rm <;> simp [FAddV3.roundIncrement, FAddV3.roundIncrementBool]

theorem packedMagnitude_eq_roundQuot (f : Format) (V : Nat) (sign : Bool)
    (rm : Fpu.RoundingMode) :
    FAddV3.roundExp f V sign rm * 2 ^ f.mBits + FAddV3.roundMant f V sign rm =
      let u := Nat.log2 V - f.mBits
      u * 2 ^ f.mBits +
        (V / 2 ^ u + FAddV3.roundIncrement rm sign (V / 2 ^ u) (V % 2 ^ u) u) := by
  dsimp only
  by_cases hV0 : V = 0
  · subst V
    simp [FAddV3.roundExp, FAddV3.roundMant, roundIncrement_zero_rem]
  · by_cases hVlt : V < 2 ^ f.mBits
    · have hlogsub := log2_sub_eq_zero_of_lt V f.mBits hVlt
      simp [FAddV3.roundExp, FAddV3.roundMant, hV0, hVlt, hlogsub, roundIncrement_zero_rem,
        Nat.mod_one, Nat.div_one]
    · have hVge : 2 ^ f.mBits ≤ V := by omega
      have hb := log2_sub_div_bounds V f.mBits hVge
      dsimp only at hb
      set u := Nat.log2 V - f.mBits
      set q := V / 2 ^ u
      set r := V % 2 ^ u
      have hqlo : 2 ^ f.mBits ≤ q := by simpa [q] using hb.1
      have hqhi : q < 2 ^ (f.mBits + 1) := by simpa [q] using hb.2
      set inc := FAddV3.roundIncrement rm sign q r u
      have hinc_le : inc ≤ 1 := by
        dsimp [inc, FAddV3.roundIncrement]
        by_cases h : FAddV3.roundIncrementBool rm sign q r u <;> simp [h]
      set q' := q + inc
      have hq'ge : 2 ^ f.mBits ≤ q' := by omega
      have hroundExp : FAddV3.roundExp f V sign rm =
          u + 1 + (if q' = 2 ^ (f.mBits + 1) then 1 else 0) := by
        dsimp [FAddV3.roundExp]
        rw [ite_eq_right hV0, ite_eq_right (by omega : ¬ V < 2 ^ f.mBits)]
      have hroundMant : FAddV3.roundMant f V sign rm =
          if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits := by
        dsimp [FAddV3.roundMant]
        rw [ite_eq_right hV0, ite_eq_right (by omega : ¬ V < 2 ^ f.mBits)]
      rw [hroundExp, hroundMant]
      by_cases hcarry : q' = 2 ^ (f.mBits + 1)
      · simp only [hcarry, ite_true]
        have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
        rw [hp]
        ring
      · simp only [hcarry, ite_false]
        set d := q' - 2 ^ f.mBits
        have hqsplit : q' = d + 2 ^ f.mBits := by
          dsimp [d]
          rw [Nat.sub_add_cancel hq'ge]
        rw [hqsplit]
        ring

theorem maxFiniteFracField_toFloatFormat (f : Format) (hf : f.Valid) :
    (toFloatFormat f hf).maxFiniteFracField = 2 ^ f.mBits - 1 := by
  unfold toFloatFormat FloatFormat.ieee FloatFormat.maxFiniteFracField FloatFormat.fracMaskNat
  rfl

theorem maxFiniteExpField_toFloatFormat (f : Format) (hf : f.Valid) :
    (toFloatFormat f hf).maxFiniteExpField = 2 ^ f.eBits - 2 := by
  unfold toFloatFormat FloatFormat.ieee FloatFormat.maxFiniteExpField
    FloatFormat.Encoding.maxFiniteExponent
  rfl

theorem signPos_toFloatFormat (f : Format) (hf : f.Valid) :
    FloatLib.Floats.Formats.BinaryInterchange.KernelPath.signPos (toFloatFormat f hf) =
      f.eBits + f.mBits := by
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.signPos toFloatFormat FloatFormat.ieee
  rfl

theorem maxFinite_toFloatFormat (f : Format) (hf : f.Valid) :
    FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite (toFloatFormat f hf) =
      (2 ^ f.eBits - 2) * 2 ^ f.mBits + (2 ^ f.mBits - 1) := by
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite
  rw [maxFiniteExpField_toFloatFormat f hf, maxFiniteFracField_toFloatFormat f hf,
    fracWidth_toFloatFormat f hf]

theorem roundMant_lt (f : Format) (V : Nat) (sign : Bool) (rm : Fpu.RoundingMode) :
    FAddV3.roundMant f V sign rm < 2 ^ f.mBits := by
  by_cases hV0 : V = 0
  · subst V
    simp [FAddV3.roundMant]
  · by_cases hVlt : V < 2 ^ f.mBits
    · simp [FAddV3.roundMant, hV0, hVlt]
    · have hVge : 2 ^ f.mBits ≤ V := by omega
      have hb := log2_sub_div_bounds V f.mBits hVge
      dsimp only at hb
      dsimp [FAddV3.roundMant]
      rw [ite_eq_right hV0, ite_eq_right (by omega : ¬ V < 2 ^ f.mBits)]
      set u := Nat.log2 V - f.mBits
      set q := V / 2 ^ u
      set r := V % 2 ^ u
      have hqlo : 2 ^ f.mBits ≤ q := by simpa [q] using hb.1
      have hqhi : q < 2 ^ (f.mBits + 1) := by simpa [q] using hb.2
      set inc := FAddV3.roundIncrement rm sign q r u
      have hinc_le : inc ≤ 1 := by
        dsimp [inc, FAddV3.roundIncrement]
        by_cases h : FAddV3.roundIncrementBool rm sign q r u <;> simp [h]
      set q' := q + inc
      have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      have hq'le : q' ≤ 2 ^ (f.mBits + 1) := by omega
      by_cases hcarry : q' = 2 ^ (f.mBits + 1)
      · simp [hcarry]
      · simp only [hcarry, ite_false]
        have hq'lt : q' < 2 ^ f.mBits * 2 := by omega
        omega

theorem roundQuot_add_increment_pos (m V : Nat) (sign : Bool) (rm : Fpu.RoundingMode)
    (hV : V ≠ 0) :
    let u := Nat.log2 V - m
    V / 2 ^ u + FAddV3.roundIncrement rm sign (V / 2 ^ u) (V % 2 ^ u) u ≠ 0 := by
  dsimp only
  by_cases hVlt : V < 2 ^ m
  · have hlogsub := log2_sub_eq_zero_of_lt V m hVlt
    rw [hlogsub]
    simp only [pow_zero, Nat.div_one, Nat.mod_one]
    omega
  · have hVge : 2 ^ m ≤ V := by omega
    have hb := log2_sub_div_bounds V m hVge
    dsimp only at hb
    have hqlo : 2 ^ m ≤ V / 2 ^ (Nat.log2 V - m) := by simpa using hb.1
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    omega

theorem roundExp_le_iff_magnitude_le (f : Format) (hf : f.Valid) (V : Nat)
    (sign : Bool) (rm : Fpu.RoundingMode) :
    FAddV3.roundExp f V sign rm * 2 ^ f.mBits + FAddV3.roundMant f V sign rm
        ≤ FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite (toFloatFormat f hf)
      ↔ FAddV3.roundExp f V sign rm ≤ 2 ^ f.eBits - 2 := by
  have hfrac : FAddV3.roundMant f V sign rm < 2 ^ (toFloatFormat f hf).fracWidth := by
    simpa [fracWidth_toFloatFormat] using roundMant_lt f V sign rm
  change FAddV3.roundExp f V sign rm * 2 ^ (toFloatFormat f hf).fracWidth +
      FAddV3.roundMant f V sign rm ≤
        FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite (toFloatFormat f hf)
      ↔ FAddV3.roundExp f V sign rm ≤ 2 ^ f.eBits - 2
  rw [FloatLib.Floats.Formats.BinaryInterchange.KernelPath.le_maxFinite_iff
    (toFloatFormat f hf) (FAddV3.roundExp f V sign rm) (FAddV3.roundMant f V sign rm) hfrac]
  rw [maxFiniteExpField_toFloatFormat f hf, maxFiniteFracField_toFloatFormat f hf]
  have hle : FAddV3.roundMant f V sign rm ≤ 2 ^ f.mBits - 1 := by
    have := roundMant_lt f V sign rm
    omega
  constructor
  · rintro (h | ⟨h, _⟩) <;> omega
  · intro h
    by_cases hlt : FAddV3.roundExp f V sign rm < 2 ^ f.eBits - 2
    · exact Or.inl hlt
    · have heq : FAddV3.roundExp f V sign rm = 2 ^ f.eBits - 2 := by omega
      exact Or.inr ⟨heq, hle⟩

theorem roundDyadic_scaled_bits (f : Format) (hf : f.Valid) (V : Nat) (hV : V ≠ 0)
    (sign : Bool) (rm : Fpu.RoundingMode) :
    (Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        { negative := sign, significand := V,
          exponent := (toFloatFormat f hf).minSubnormalExponent }).toNatBits
      =
    if FAddV3.roundExp f V sign rm ≤ 2 ^ f.eBits - 2 then
      (if sign then 2 ^ (f.eBits + f.mBits) else 0) +
        (FAddV3.roundExp f V sign rm * 2 ^ f.mBits + FAddV3.roundMant f V sign rm)
    else
      FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundOverflowWord
        (toFloatFormat f hf) (toIEEEMode rm) sign := by
  let t := Nat.log2 V - f.mBits
  let q := V / 2 ^ t
  let r := V % 2 ^ t
  let q' := q + FAddV3.roundIncrement rm sign q r t
  have ht : t = Nat.log2 V + 1 + 0 - (0 + (toFloatFormat f hf).fracWidth + 1) := by
    dsimp [t]
    rw [fracWidth_toFloatFormat]
    omega
  have hq'ne : q' ≠ 0 := by
    dsimp [q', q, r, t]
    simpa using roundQuot_add_increment_pos f.mBits V sign rm hV
  have hmant : q' = Model.Policy.roundQuot (toIEEEMode rm).toRoundingMode sign 0
      (V <<< (0 - (t + 0))) (2 ^ (t + 0 - 0)) := by
    simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_sub, Nat.shiftLeft_zero]
    dsimp [q', q, r, t]
    exact (roundQuot_eq_roundIncrement f V sign rm).symm
  have hmag : t * 2 ^ (toFloatFormat f hf).fracWidth + q' =
      FAddV3.roundExp f V sign rm * 2 ^ f.mBits + FAddV3.roundMant f V sign rm := by
    rw [fracWidth_toFloatFormat]
    simpa [t, q, r, q'] using (packedMagnitude_eq_roundQuot f V sign rm).symm
  have hcond : t * 2 ^ (toFloatFormat f hf).fracWidth + q' ≤
        FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite (toFloatFormat f hf)
        ↔ FAddV3.roundExp f V sign rm ≤ 2 ^ f.eBits - 2 := by
    rw [hmag]
    exact roundExp_le_iff_magnitude_le f hf V sign rm
  have hbits0 := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundDyadic_bits
    (toFloatFormat f hf) (toIEEEMode rm) 0 sign V 0 0 hV t q' ht hmant
  have hbits : (Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        { negative := sign, significand := V,
          exponent := (toFloatFormat f hf).minSubnormalExponent }).toNatBits
      = if q' = 0 then
          FloatLib.Floats.Formats.BinaryInterchange.KernelPath.zeroWord (toFloatFormat f hf) sign
        else if t * 2 ^ (toFloatFormat f hf).fracWidth + q' ≤
            FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite (toFloatFormat f hf) then
          (if sign then 2 ^ (FloatLib.Floats.Formats.BinaryInterchange.KernelPath.signPos
            (toFloatFormat f hf)) else 0) +
            (t * 2 ^ (toFloatFormat f hf).fracWidth + q')
        else FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundOverflowWord
          (toFloatFormat f hf) (toIEEEMode rm) sign := by
    simpa using hbits0
  rw [hbits]
  simp only [hq'ne, ite_false]
  simp only [hcond]
  rw [signPos_toFloatFormat, hmag]

theorem dyadicUnits_eq_zero_iff (d : FloatLib.Numerics.Dyadic) (c : Int) :
    dyadicUnits d c = 0 ↔ d.significand = 0 := by
  unfold dyadicUnits
  rw [Int.mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact (FloatLib.Numerics.Dyadic.signedSignificand_eq_zero d).mp h
    · have hpow : (2 ^ (d.exponent - c).toNat : Int) ≠ 0 := by
        exact_mod_cast (Nat.two_pow_pos _).ne'
      exact absurd h hpow
  · intro h
    left
    exact (FloatLib.Numerics.Dyadic.signedSignificand_eq_zero d).mpr h

theorem dyadicUnits_neg_iff (d : FloatLib.Numerics.Dyadic) (c : Int)
    (hd : d.significand ≠ 0) :
    dyadicUnits d c < 0 ↔ d.negative := by
  have hpow : 0 < (2 ^ (d.exponent - c).toNat : Int) := by
    exact_mod_cast Nat.two_pow_pos _
  unfold dyadicUnits
  rw [Int.mul_neg_iff]
  constructor
  · rintro (⟨_, hbneg⟩ | ⟨hss, _⟩)
    · omega
    · cases h : d.negative
      · simp [FloatLib.Numerics.Dyadic.signedSignificand, h] at hss
        have hpos : (0 : Int) < (d.significand : Int) := by
          exact_mod_cast Nat.pos_of_ne_zero hd
        omega
      · rfl
  · intro hneg
    have hss : d.signedSignificand < 0 := by
      cases h : d.negative
      · simp [h] at hneg
      · simp [FloatLib.Numerics.Dyadic.signedSignificand, h, Nat.pos_of_ne_zero hd]
    exact Or.inr ⟨hss, hpow⟩

theorem dyadicUnits_natAbs (d : FloatLib.Numerics.Dyadic) (c : Int) :
    (dyadicUnits d c).natAbs = d.significand * 2 ^ (d.exponent - c).toNat := by
  unfold dyadicUnits
  rw [Int.natAbs_mul]
  simp

theorem resultMagnitude_eq_dyadicUnits (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2) :
    FAddV3.resultMagnitude f a b =
      (Model.addDyadic d1 d2).significand *
        2 ^ ((Model.addDyadic d1 d2).exponent -
          (toFloatFormat f hf).minSubnormalExponent).toNat := by
  have hexact := exactSum_eq_dyadicSum f hf a b d1 d2 hd1 hd2
  unfold FAddV3.resultMagnitude
  rw [hexact, dyadicUnits_natAbs]

theorem resultSign_eq_dyadicSign (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2) (rm : Fpu.RoundingMode)
    (hsum : (Model.addDyadic d1 d2).significand ≠ 0) :
    FAddV3.resultSign f a b rm = (Model.addDyadic d1 d2).negative := by
  have hexact := exactSum_eq_dyadicSum f hf a b d1 d2 hd1 hd2
  have hne : FAddV3.exactSum f a b ≠ 0 := by
    rw [hexact]
    intro h
    exact hsum ((dyadicUnits_eq_zero_iff _ _).mp h)
  unfold FAddV3.resultSign
  rw [if_neg hne, hexact]
  have hneg := dyadicUnits_neg_iff (Model.addDyadic d1 d2)
    (toFloatFormat f hf).minSubnormalExponent hsum
  cases hd : (Model.addDyadic d1 d2).negative
  · have hnot : ¬ dyadicUnits (Model.addDyadic d1 d2)
        (toFloatFormat f hf).minSubnormalExponent < 0 := by
      rw [hneg]
      simp [hd]
    simp [hnot, hd]
  · have hlt : dyadicUnits (Model.addDyadic d1 d2)
        (toFloatFormat f hf).minSubnormalExponent < 0 := by
      rw [hneg]
      simp [hd]
    simp [hlt, hd]

theorem roundDyadic_addDyadic_eq_scaled (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : Fpu.RoundingMode)
    (hsum : (Model.addDyadic d1 d2).significand ≠ 0) :
    Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        (Model.addDyadic d1 d2)
      = Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
          { negative := FAddV3.resultSign f a b rm,
            significand := FAddV3.resultMagnitude f a b,
            exponent := (toFloatFormat f hf).minSubnormalExponent } := by
  let fl := toFloatFormat f hf
  let c := fl.minSubnormalExponent
  let d := Model.addDyadic d1 d2
  let k := (d.exponent - c).toNat
  have h1exp : c ≤ d1.exponent :=
    (Model.toDyadic?_significand_lt_and_minSubnormalExponent_le (toModel f hf a) hd1).2
  have h2exp : c ≤ d2.exponent :=
    (Model.toDyadic?_significand_lt_and_minSubnormalExponent_le (toModel f hf b) hd2).2
  have hc : c ≤ 0 := minSubnormalExponent_toFloatFormat_le_zero f hf
  have hdexp : c ≤ d.exponent := addDyadic_exponent_ge d1 d2 c h1exp h2exp hc
  have hk_eq : (k : Int) = d.exponent - c := by
    dsimp [k]
    exact Int.toNat_of_nonneg (by omega)
  have hkexp : (k : Int) + c = d.exponent := by omega
  have hshift := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundDyadic_shiftLeft
    fl (toIEEEMode rm) d.negative d.significand k 0 k (le_refl k)
  have hshift' : Model.Internal.Directed.roundDyadic fl (toIEEEMode rm) d =
      Model.Internal.Directed.roundDyadic fl (toIEEEMode rm)
        { negative := d.negative, significand := d.significand <<< k, exponent := c } := by
    simpa [d, c, hkexp] using hshift.symm
  have hsign : FAddV3.resultSign f a b rm = d.negative := by
    dsimp [d]
    exact resultSign_eq_dyadicSign f hf a b d1 d2 hd1 hd2 rm hsum
  have hmag : FAddV3.resultMagnitude f a b = d.significand <<< k := by
    have h := resultMagnitude_eq_dyadicUnits f hf a b d1 d2 hd1 hd2
    dsimp [d, k] at h ⊢
    rw [h, Nat.shiftLeft_eq]
  rw [hshift']
  simp [hsign, hmag, fl, c]

theorem roundDyadic_addDyadic_bits (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : Fpu.RoundingMode)
    (hsum : (Model.addDyadic d1 d2).significand ≠ 0) :
    let V := FAddV3.resultMagnitude f a b
    let sign := FAddV3.resultSign f a b rm
    (Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        (Model.addDyadic d1 d2)).toNatBits
      =
    if FAddV3.roundExp f V sign rm ≤ 2 ^ f.eBits - 2 then
      (if sign then 2 ^ (f.eBits + f.mBits) else 0) +
        (FAddV3.roundExp f V sign rm * 2 ^ f.mBits + FAddV3.roundMant f V sign rm)
    else
      FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundOverflowWord
        (toFloatFormat f hf) (toIEEEMode rm) sign := by
  let fl := toFloatFormat f hf
  let c := fl.minSubnormalExponent
  let d := Model.addDyadic d1 d2
  let V := FAddV3.resultMagnitude f a b
  let sign := FAddV3.resultSign f a b rm
  have hexact := exactSum_eq_dyadicSum f hf a b d1 d2 hd1 hd2
  have hdu : dyadicUnits d c ≠ 0 := by
    intro h
    exact hsum ((dyadicUnits_eq_zero_iff d c).mp h)
  have hVne : V ≠ 0 := by
    dsimp [V]
    unfold FAddV3.resultMagnitude
    rw [hexact]
    exact Int.natAbs_ne_zero.mpr hdu
  have hround := roundDyadic_addDyadic_eq_scaled f hf a b d1 d2 hd1 hd2 rm hsum
  have hbits := roundDyadic_scaled_bits f hf V hVne sign rm
  dsimp [V, sign] at hbits
  rw [hround, hbits]

theorem pack_toNat_pad0 (f : Format) (hpad : f.pad = 0)
    (s : BitVec 1) (e : BitVec f.eBits) (m : BitVec f.mBits) :
    (f.pack s e m).toNat =
      s.toNat * 2 ^ (f.eBits + f.mBits) +
        e.toNat * 2 ^ f.mBits + m.toNat := by
  let W := f.eBits + f.mBits
  let A := 2 ^ W
  have hs : s.toNat < 2 := by simpa using s.isLt
  have he : e.toNat < 2 ^ f.eBits := e.isLt
  have hm : m.toNat < 2 ^ f.mBits := m.isLt
  have hA : A = 2 ^ f.eBits * 2 ^ f.mBits := by
    dsimp [A, W]
    rw [Nat.pow_add]
  have hterm1 : s.toNat * A ≤ A := by
    have hs1 : s.toNat ≤ 1 := by omega
    simpa using Nat.mul_le_mul_right A hs1
  have hterm2 : e.toNat * 2 ^ f.mBits ≤ A - 2 ^ f.mBits := by
    have hle : e.toNat * 2 ^ f.mBits ≤ (2 ^ f.eBits - 1) * 2 ^ f.mBits :=
      Nat.mul_le_mul_right _ (by omega)
    have heq : (2 ^ f.eBits - 1) * 2 ^ f.mBits = A - 2 ^ f.mBits := by
      rw [Nat.sub_mul, Nat.one_mul, ← hA]
    omega
  have hterm3 : m.toNat ≤ 2 ^ f.mBits - 1 := by omega
  have hbound : s.toNat * A + e.toNat * 2 ^ f.mBits + m.toNat < 2 ^ f.width := by
    have hwidth : f.width = W + 1 := by
      unfold Format.width
      rw [hpad]
      dsimp [W]
      omega
    have h2mpos : 1 ≤ 2 ^ f.mBits := Nat.two_pow_pos _
    have hAm : 2 ^ f.mBits ≤ A := by
      dsimp [A, W]
      rw [Nat.pow_add]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have h2A : 2 ^ (W + 1) = A + A := by
      dsimp [A]
      rw [Nat.pow_succ]
      ring
    rw [hwidth, h2A]
    omega
  have hbound' : s.toNat * 2 ^ (f.eBits + f.mBits) +
      e.toNat * 2 ^ f.mBits + m.toNat < 2 ^ f.width := by
    simpa [A, W] using hbound
  unfold Format.pack
  rw [hpad]
  simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound']

theorem isIEEE_toFloatFormat (f : Format) (hf : f.Valid) :
    (toFloatFormat f hf).isIEEE = true := by
  simpa [toFloatFormat] using FloatFormat.isIEEE_ieee f.eBits f.mBits hf.1 (by
    have h : 1 ≤ f.mBits := hf.2
    omega)

theorem inf_toNat_pad0 (f : Format) (hf : f.Valid) (hpad : f.pad = 0) (sign : Bool) :
    (FAddV4.inf f sign).toNat =
      (if sign then 2 ^ (f.eBits + f.mBits) else 0) +
        (2 ^ f.eBits - 1) * 2 ^ f.mBits := by
  have he : 2 ^ f.eBits - 1 < 2 ^ f.eBits := by
    have hpos := Nat.two_pow_pos f.eBits
    omega
  have hm : (0 : Nat) < 2 ^ f.mBits := Nat.two_pow_pos f.mBits
  unfold FAddV4.inf
  rw [pack_toNat_pad0 f hpad]
  simp [BitVec.toNat_ofBool, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hm,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  cases sign <;> simp

theorem maxFinite_toNat_pad0 (f : Format) (hf : f.Valid) (hpad : f.pad = 0) (sign : Bool) :
    (FAddV4.maxFinite f sign).toNat =
      (if sign then 2 ^ (f.eBits + f.mBits) else 0) +
        ((2 ^ f.eBits - 2) * 2 ^ f.mBits + (2 ^ f.mBits - 1)) := by
  have he : 2 ^ f.eBits - 2 < 2 ^ f.eBits := by
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    omega
  have hm : 2 ^ f.mBits - 1 < 2 ^ f.mBits := by
    have hpos := Nat.two_pow_pos f.mBits
    omega
  unfold FAddV4.maxFinite
  rw [pack_toNat_pad0 f hpad]
  simp [BitVec.toNat_ofBool, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hm]
  cases sign <;> simp <;> ring

theorem nativeOverflow_toNat (f : Format) (hf : f.Valid) (sign : Bool) :
    (Model.nativeOverflow (toFloatFormat f hf) sign).toNatBits =
      (if sign then 2 ^ (f.eBits + f.mBits) else 0) +
        (2 ^ f.eBits - 1) * 2 ^ f.mBits := by
  rw [← FloatLib.Floats.Formats.BinaryInterchange.KernelPath.overflowWord_eq
    (toFloatFormat f hf) sign]
  have hlow : (2 ^ f.eBits - 1) * 2 ^ f.mBits < 2 ^ (f.eBits + f.mBits) := by
    have hlt : 2 ^ f.eBits - 1 < 2 ^ f.eBits := by
      have hpos := Nat.two_pow_pos f.eBits
      omega
    have hmul := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos f.mBits)
    simpa [Nat.pow_add] using hmul
  have hsignbit : 2 ^ (f.eBits + f.mBits) < 2 ^ (1 + f.eBits + f.mBits) := by
    have h : f.eBits + f.mBits < 1 + f.eBits + f.mBits := by omega
    exact Nat.pow_lt_pow_right (by decide) h
  have hlow2 : (2 ^ f.eBits - 1) * 2 ^ f.mBits < 2 ^ (1 + f.eBits + f.mBits) :=
    lt_trans hlow hsignbit
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.overflowWord
  cases sign
  · simp [toFloatFormat, FloatFormat.ieee, FloatFormat.bitWidth]
    rw [Nat.mod_eq_of_lt hlow2]
  · simp [toFloatFormat, FloatFormat.ieee, FloatFormat.bitWidth]
    rw [Nat.mod_eq_of_lt hsignbit, Nat.mod_eq_of_lt hlow2]
    have h1 : 2 ^ (f.eBits + f.mBits) = 1 <<< (f.eBits + f.mBits) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [h1, ← Nat.shiftLeft_add_eq_or_of_lt hlow 1, Nat.shiftLeft_eq, Nat.one_mul]

theorem maxFiniteModel_toNat (f : Format) (hf : f.Valid) (sign : Bool) :
    (Model.maxFinite (toFloatFormat f hf) sign).toNatBits =
      (if sign then 2 ^ (f.eBits + f.mBits) else 0) +
        ((2 ^ f.eBits - 2) * 2 ^ f.mBits + (2 ^ f.mBits - 1)) := by
  unfold Model.maxFinite
  rw [FloatLib.Floats.Formats.BinaryInterchange.KernelPath.toNatBits_ofFields
    (toFloatFormat f hf) sign (toFloatFormat f hf).maxFiniteExpField
    (toFloatFormat f hf).maxFiniteFracField
    (FloatFormat.maxFiniteExpField_lt_two_pow _)
    (FloatFormat.maxFiniteFracField_lt_two_pow _)]
  simp [signPos_toFloatFormat, fracWidth_toFloatFormat, maxFiniteExpField_toFloatFormat,
    maxFiniteFracField_toFloatFormat]



theorem overflowResult_eq_if (f : Format) (sign : Bool) (rm : Fpu.RoundingMode) :
    FAddV4.overflowResult f sign rm =
      if (toIEEEMode rm).overflowRoundsMagnitudeUp sign then
        FAddV4.inf f sign
      else
        FAddV4.maxFinite f sign := by
  cases rm <;> cases sign <;>
    simp [FAddV4.overflowResult, toIEEEMode,
      Model.IEEERoundingMode.overflowRoundsMagnitudeUp,
      Model.IEEERoundingMode.roundsAwayFromZero]

theorem overflowResult_toNat_eq_roundOverflowWord (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (sign : Bool) (rm : Fpu.RoundingMode) :
    (FAddV4.overflowResult f sign rm).toNat =
      FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundOverflowWord
        (toFloatFormat f hf) (toIEEEMode rm) sign := by
  have hInf : (FAddV4.inf f sign).toNat =
      (Model.nativeOverflow (toFloatFormat f hf) sign).toNatBits := by
    rw [inf_toNat_pad0 f hf hpad sign, nativeOverflow_toNat f hf sign]
  have hMax : (FAddV4.maxFinite f sign).toNat =
      (Model.maxFinite (toFloatFormat f hf) sign).toNatBits := by
    rw [maxFinite_toNat_pad0 f hf hpad sign, maxFiniteModel_toNat f hf sign]
  rw [overflowResult_eq_if, FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundOverflowWord_eq]
  unfold Model.directedOverflow
  by_cases hup : (toIEEEMode rm).overflowRoundsMagnitudeUp sign
  · simp [hup, hInf]
  · simp [hup, hMax]

theorem finiteSpec_toNat_eq_roundBits (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    (FAddV4.finiteSpec f a b rm).toNat =
      if FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2 then
        (if FAddV3.resultSign f a b rm then 2 ^ (f.eBits + f.mBits) else 0) +
          (FAddV3.specExp f a b rm * 2 ^ f.mBits + FAddV3.specMant f a b rm)
      else
        FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundOverflowWord
          (toFloatFormat f hf) (toIEEEMode rm) (FAddV3.resultSign f a b rm) := by
  by_cases hle : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2
  · have hnot : ¬ (FAddV3.specExp f a b rm > 2 ^ f.eBits - 2) := by omega
    rw [FAddV4.finiteSpec, if_neg hnot, if_pos hle]
    unfold FAddV3.spec
    rw [pack_toNat_pad0 f hpad]
    have hexp_lt : FAddV3.specExp f a b rm < 2 ^ f.eBits := by
      have h2 : 2 ^ f.eBits - 2 < 2 ^ f.eBits := by
        have hbits : 2 ≤ f.eBits := hf.1
        have hpow : 4 ≤ 2 ^ f.eBits := by
          have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
          simpa using h
        omega
      omega
    have hman_lt : FAddV3.specMant f a b rm < 2 ^ f.mBits := by
      dsimp [FAddV3.specMant]
      exact roundMant_lt f (FAddV3.resultMagnitude f a b) (FAddV3.resultSign f a b rm) rm
    simp [BitVec.toNat_ofBool, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hexp_lt,
      Nat.mod_eq_of_lt hman_lt]
    cases FAddV3.resultSign f a b rm <;> simp <;> ring
  · have hgt : FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 := by omega
    rw [FAddV4.finiteSpec, if_pos hgt, if_neg hle]
    exact overflowResult_toNat_eq_roundOverflowWord f hf hpad
      (FAddV3.resultSign f a b rm) rm

theorem modelAdd_finite_nonzero_toNat (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : Fpu.RoundingMode)
    (hsum : (Model.addDyadic d1 d2).significand ≠ 0) :
    (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)).toNatBits =
      (FAddV4.finiteSpec f a b rm).toNat := by
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    (toIEEEMode rm) (toModel f hf a) (toModel f hf b) d1 d2 hd1 hd2
  rw [hadd]
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
  have hne : ((Model.addDyadic d1 d2).significand == 0) = false := by
    simp [hsum]
  rw [hne]
  simp only [Bool.false_eq_true, ite_false]
  rw [roundDyadic_addDyadic_bits f hf a b d1 d2 hd1 hd2 rm hsum]
  rw [finiteSpec_toNat_eq_roundBits f hf hpad a b rm]
  simp only [FAddV3.specExp, FAddV3.specMant]
  rfl

theorem isFiniteNonzeroB_not_zero (f : Format) (x : BitVec f.width)
    (h : f.isFiniteNonzeroB x = true) : f.isZero x = false := by
  cases hz : f.isZero x <;> simp [Format.isFiniteNonzeroB, hz] at h ⊢

theorem isFiniteNonzeroB_not_inf (f : Format) (x : BitVec f.width)
    (h : f.isFiniteNonzeroB x = true) : f.isInf x = false := by
  cases hi : f.isInf x <;> simp [Format.isFiniteNonzeroB, hi] at h ⊢

theorem isFiniteNonzeroB_not_nan (f : Format) (x : BitVec f.width)
    (h : f.isFiniteNonzeroB x = true) : f.isNaN x = false := by
  cases hn : f.isNaN x <;> simp [Format.isFiniteNonzeroB, hn] at h ⊢

theorem FAddV4.select_eq_finite (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode) (finite : BitVec f.width)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false)
    (haz : f.isZero a = false) (hbz : f.isZero b = false) :
    FAddV4.select f a b rm finite = finite := by
  unfold FAddV4.select
  simp [han, hbn, hai, hbi, haz, hbz]

theorem FAddV4.spec_eq_finiteSpec_of_finiteNonzero (f : Format)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true) :
    FAddV4.spec f a b rm = FAddV4.finiteSpec f a b rm := by
  unfold FAddV4.spec
  exact FAddV4.select_eq_finite f a b rm (FAddV4.finiteSpec f a b rm)
    (isFiniteNonzeroB_not_nan f a ha) (isFiniteNonzeroB_not_nan f b hb)
    (isFiniteNonzeroB_not_inf f a ha) (isFiniteNonzeroB_not_inf f b hb)
    (isFiniteNonzeroB_not_zero f a ha) (isFiniteNonzeroB_not_zero f b hb)

theorem modelAdd_finite_nonzero_toNat_spec (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : Fpu.RoundingMode)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hsum : (Model.addDyadic d1 d2).significand ≠ 0) :
    (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)).toNatBits =
      (FAddV5.specResult f a b rm).toNat := by
  rw [modelAdd_finite_nonzero_toNat f hf hpad a b d1 d2 hd1 hd2 rm hsum]
  unfold FAddV5.specResult
  rw [← FAddV4.spec_eq_finiteSpec_of_finiteNonzero f a b rm ha hb]

theorem magnitudeUnits_pos_of_finiteNonzero (f : Format) (x : BitVec f.width)
    (h : f.isFiniteNonzeroB x = true) :
    0 < FAddV3.magnitudeUnits f x := by
  have hz := isFiniteNonzeroB_not_zero f x h
  unfold FAddV3.magnitudeUnits
  dsimp only
  by_cases he : (f.expField x).toNat = 0
  · simp [he]
    have hman : (f.manField x).toNat ≠ 0 := by
      unfold Format.isZero at hz
      simp [he] at hz
      exact hz
    omega
  · have hpos : 0 < (2 ^ f.mBits + (f.manField x).toNat) := by
      have hpow := Nat.two_pow_pos f.mBits
      omega
    have hpow : 0 < 2 ^ ((f.expField x).toNat - 1) := Nat.two_pow_pos _
    simpa [he] using Nat.mul_pos hpos hpow

theorem exactSum_zero_signs_opposite (f : Format) (a b : BitVec f.width)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hsum0 : FAddV3.exactSum f a b = 0) :
    FAddV3.operandSign f a ≠ FAddV3.operandSign f b := by
  have hMa := magnitudeUnits_pos_of_finiteNonzero f a ha
  have hMb := magnitudeUnits_pos_of_finiteNonzero f b hb
  intro hsign
  have hsa : (f.signField a).getLsbD 0 = (f.signField b).getLsbD 0 := by
    simpa [FAddV3.operandSign] using hsign
  unfold FAddV3.exactSum FAddV3.signedUnits at hsum0
  rw [hsa] at hsum0
  cases h : (f.signField b).getLsbD 0
  · rw [h] at hsum0
    simp at hsum0
    omega
  · rw [h] at hsum0
    simp at hsum0
    omega

theorem zeroSumSign_toIEEEMode_of_ne (rm : Fpu.RoundingMode) {s1 s2 : Bool}
    (h : s1 ≠ s2) :
    (toIEEEMode rm).zeroSumSign s1 s2 = decide (rm = Fpu.RoundingMode.RDN) := by
  cases rm <;> cases s1 <;> cases s2 <;>
    simp_all [toIEEEMode, Model.IEEERoundingMode.zeroSumSign]

theorem resultZeroSign_eq_zeroSumSign (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : Fpu.RoundingMode)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hzero : (Model.addDyadic d1 d2).significand = 0) :
    FAddV3.resultZeroSign f a b rm =
      (toIEEEMode rm).zeroSumSign d1.negative d2.negative := by
  have hsum0 : FAddV3.exactSum f a b = 0 := by
    rw [exactSum_eq_dyadicSum f hf a b d1 d2 hd1 hd2]
    exact (dyadicUnits_eq_zero_iff _ _).mpr hzero
  have hsign_opp := exactSum_zero_signs_opposite f a b ha hb hsum0
  have hdne : d1.negative ≠ d2.negative := by
    rw [negative_eq_signField f hf a d1 hd1, negative_eq_signField f hf b d2 hd2]
    exact hsign_opp
  have hbool : (FAddV3.operandSign f a != FAddV3.operandSign f b) = true := by
    simp [bne_iff_ne, hsign_opp]
  unfold FAddV3.resultZeroSign
  rw [hbool]
  simp only [Bool.true_and]
  exact (zeroSumSign_toIEEEMode_of_ne rm hdne).symm

theorem FAddV4.zero_toNat_pad0 (f : Format) (hpad : f.pad = 0) (sign : Bool) :
    (FAddV4.zero f sign).toNat =
      if sign then 2 ^ (f.eBits + f.mBits) else 0 := by
  unfold FAddV4.zero
  rw [pack_toNat_pad0 f hpad]
  simp [BitVec.toNat_ofBool, BitVec.toNat_ofNat]
  cases sign <;> simp

theorem modelZero_toNat (f : Format) (hf : f.Valid) (sign : Bool) :
    (Model.zero (toFloatFormat f hf) sign).toNatBits =
      if sign then 2 ^ (f.eBits + f.mBits) else 0 := by
  rw [← FloatLib.Floats.Formats.BinaryInterchange.KernelPath.zeroWord_eq
    (toFloatFormat f hf) sign]
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.zeroWord
  cases sign <;> simp [toFloatFormat, FloatFormat.ieee,
    FloatLib.Floats.Formats.BinaryInterchange.KernelPath.signPos]

theorem finiteSpec_zero_toNat (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hsum0 : FAddV3.exactSum f a b = 0) :
    (FAddV4.finiteSpec f a b rm).toNat =
      (FAddV4.zero f (FAddV3.resultZeroSign f a b rm)).toNat := by
  have hmag : FAddV3.resultMagnitude f a b = 0 := by
    unfold FAddV3.resultMagnitude
    rw [hsum0]
    rfl
  have hsign : FAddV3.resultSign f a b rm = FAddV3.resultZeroSign f a b rm := by
    unfold FAddV3.resultSign
    rw [hsum0]
    simp
  have hspecExp : FAddV3.specExp f a b rm = 0 := by
    unfold FAddV3.specExp
    rw [hmag]
    simp [FAddV3.roundExp]
  have hspecMant : FAddV3.specMant f a b rm = 0 := by
    unfold FAddV3.specMant
    rw [hmag]
    simp [FAddV3.roundMant]
  have hnot : ¬ (FAddV3.specExp f a b rm > 2 ^ f.eBits - 2) := by
    rw [hspecExp]
    simp
  have hword : FAddV4.finiteSpec f a b rm =
      FAddV4.zero f (FAddV3.resultZeroSign f a b rm) := by
    unfold FAddV4.finiteSpec
    rw [if_neg hnot]
    unfold FAddV3.spec FAddV4.zero
    rw [hspecExp, hspecMant, hsign]
  rw [hword]

theorem modelAdd_finite_zero_toNat_spec (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : Fpu.RoundingMode)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hzero : (Model.addDyadic d1 d2).significand = 0) :
    (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)).toNatBits =
      (FAddV5.specResult f a b rm).toNat := by
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    (toIEEEMode rm) (toModel f hf a) (toModel f hf b) d1 d2 hd1 hd2
  rw [hadd]
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
  have hzeroBool : ((Model.addDyadic d1 d2).significand == 0) = true := by
    simp [hzero]
  rw [hzeroBool]
  simp only [if_true]
  unfold Model.zeroForExactSum
  rw [modelZero_toNat f hf ((toIEEEMode rm).zeroSumSign d1.negative d2.negative)]
  have hsum0 : FAddV3.exactSum f a b = 0 := by
    rw [exactSum_eq_dyadicSum f hf a b d1 d2 hd1 hd2]
    exact (dyadicUnits_eq_zero_iff _ _).mpr hzero
  unfold FAddV5.specResult
  rw [FAddV4.spec_eq_finiteSpec_of_finiteNonzero f a b rm ha hb]
  rw [finiteSpec_zero_toNat f hf hpad a b rm hsum0]
  rw [FAddV4.zero_toNat_pad0 f hpad (FAddV3.resultZeroSign f a b rm)]
  rw [resultZeroSign_eq_zeroSumSign f hf a b d1 d2 hd1 hd2 rm ha hb hzero]

theorem modelAdd_finite_toNat_spec (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : Fpu.RoundingMode)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true) :
    (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)).toNatBits =
      (FAddV5.specResult f a b rm).toNat := by
  by_cases hzero : (Model.addDyadic d1 d2).significand = 0
  · exact modelAdd_finite_zero_toNat_spec f hf hpad a b d1 d2 hd1 hd2 rm ha hb hzero
  · exact modelAdd_finite_nonzero_toNat_spec f hf hpad a b d1 d2 hd1 hd2 rm ha hb hzero

theorem manField_toNat_eq_mod (f : Format) (hpad : f.pad = 0) (x : BitVec f.width) :
    (f.manField x).toNat = x.toNat % 2 ^ f.mBits := by
  unfold Format.manField
  rw [BitVec.extractLsb'_toNat, hpad]
  simp

theorem expField_toNat_eq (f : Format) (hpad : f.pad = 0) (x : BitVec f.width) :
    (f.expField x).toNat = (x.toNat >>> f.mBits) % 2 ^ f.eBits := by
  unfold Format.expField
  rw [BitVec.extractLsb'_toNat, hpad]
  simp

theorem signField_toNat_eq (f : Format) (hpad : f.pad = 0) (x : BitVec f.width) :
    (f.signField x).toNat = x.toNat >>> (f.eBits + f.mBits) := by
  unfold Format.signField
  rw [BitVec.extractLsb'_toNat]
  have hwidth : f.width = 1 + f.eBits + f.mBits := by
    unfold Format.width
    rw [hpad]
    omega
  have hstart : f.width - 1 = f.eBits + f.mBits := by omega
  rw [hstart]
  have hlt : x.toNat >>> (f.eBits + f.mBits) < 2 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hx : x.toNat < 2 ^ (1 + f.eBits + f.mBits) := by
      rw [← hwidth]
      exact x.isLt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (f.eBits + f.mBits))]
    have hpow : 2 * 2 ^ (f.eBits + f.mBits) = 2 ^ (1 + f.eBits + f.mBits) := by
      rw [show 1 + f.eBits + f.mBits = (f.eBits + f.mBits) + 1 by omega, Nat.pow_succ]
      ring
    rw [hpow]
    exact hx
  rw [Nat.mod_eq_of_lt hlt]

theorem pack_fields_nat (e m x : Nat) :
    (x / 2 ^ (e + m)) * 2 ^ (e + m) + ((x / 2 ^ m) % 2 ^ e) * 2 ^ m + (x % 2 ^ m) = x := by
  let W := e + m
  let q := x / 2 ^ W
  let r := x % 2 ^ W
  have hx : x = q * 2 ^ W + r := by
    dsimp [q, r, W]
    exact (Nat.div_add_mod' x (2 ^ (e + m))).symm
  have hW : 2 ^ W = 2 ^ e * 2 ^ m := by
    dsimp [W]
    rw [Nat.pow_add]
  have hrlt : r < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrdivlt : r / 2 ^ m < 2 ^ e := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    rw [hW] at hrlt
    exact hrlt
  have hdiv : x / 2 ^ m = q * 2 ^ e + r / 2 ^ m := by
    rw [hx, hW]
    have hcomm : q * (2 ^ e * 2 ^ m) + r = r + (q * 2 ^ e) * 2 ^ m := by ring
    rw [hcomm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    ring
  have hmod : x % 2 ^ m = r % 2 ^ m := by
    rw [hx, hW]
    have hcomm : q * (2 ^ e * 2 ^ m) + r = r + (q * 2 ^ e) * 2 ^ m := by ring
    rw [hcomm, Nat.add_mul_mod_self_right]
  rw [hdiv, hmod]
  rw [Nat.add_comm (q * 2 ^ e) (r / 2 ^ m), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hrdivlt]
  change (x / 2 ^ W) * 2 ^ W + (r / 2 ^ m) * 2 ^ m + r % 2 ^ m = x
  rw [show x / 2 ^ W = q by rfl, hx]
  have hr : r = (r / 2 ^ m) * 2 ^ m + r % 2 ^ m := by
    exact (Nat.div_add_mod' r (2 ^ m)).symm
  rw [Nat.add_assoc, ← hr]

theorem pack_fields_eq_self (f : Format) (hpad : f.pad = 0) (x : BitVec f.width) :
    f.pack (f.signField x) (f.expField x) (f.manField x) = x := by
  apply BitVec.toNat_inj.mp
  rw [pack_toNat_pad0 f hpad]
  rw [signField_toNat_eq f hpad x, expField_toNat_eq f hpad x, manField_toNat_eq_mod f hpad x]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact pack_fields_nat f.eBits f.mBits x.toNat

theorem isNaN_eq_false_of_isZero (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isZero x = true) : f.isNaN x = false := by
  unfold Format.isZero at h
  simp [Bool.and_eq_true] at h
  have he : (f.expField x).toNat = 0 := h.1
  have hne : 2 ^ f.eBits - 1 ≠ 0 := by
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    omega
  have hne' : (0 : Nat) ≠ 2 ^ f.eBits - 1 := by omega
  unfold Format.isNaN
  simp [he, hne']

theorem isInf_eq_false_of_isZero (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isZero x = true) : f.isInf x = false := by
  unfold Format.isZero at h
  simp [Bool.and_eq_true] at h
  have he : (f.expField x).toNat = 0 := h.1
  have hne : 2 ^ f.eBits - 1 ≠ 0 := by
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    omega
  have hne' : (0 : Nat) ≠ 2 ^ f.eBits - 1 := by omega
  unfold Format.isInf
  simp [he, hne']

theorem bothZeroSign_eq_zeroSumSign (rm : Fpu.RoundingMode) (s1 s2 : Bool) :
    (if s1 = s2 then s1 else decide (rm = Fpu.RoundingMode.RDN)) =
      (toIEEEMode rm).zeroSumSign s1 s2 := by
  cases rm <;> cases s1 <;> cases s2 <;>
    simp [toIEEEMode, Model.IEEERoundingMode.zeroSumSign]

theorem FAddV4.copyOperand_eq_self (f : Format) (hpad : f.pad = 0) (x : BitVec f.width) :
    FAddV4.copyOperand f x = x := by
  unfold FAddV4.copyOperand
  exact pack_fields_eq_self f hpad x

theorem FAddV4.select_both_zero (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode) (finite : BitVec f.width)
    (hza : f.isZero a = true) (hzb : f.isZero b = true)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false) :
    FAddV4.select f a b rm finite =
      FAddV4.zero f (if (f.signField a).getLsbD 0 = (f.signField b).getLsbD 0
        then (f.signField a).getLsbD 0 else decide (rm = Fpu.RoundingMode.RDN)) := by
  unfold FAddV4.select
  simp [han, hbn, hai, hbi, hza, hzb]
  split_ifs <;> rfl

theorem FAddV4.select_one_zero_left (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode) (finite : BitVec f.width)
    (hza : f.isZero a = true) (hzb : f.isZero b = false)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false) :
    FAddV4.select f a b rm finite = FAddV4.copyOperand f b := by
  unfold FAddV4.select
  simp [han, hbn, hai, hbi, hza, hzb]

theorem FAddV4.select_one_zero_right (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode) (finite : BitVec f.width)
    (hza : f.isZero a = false) (hzb : f.isZero b = true)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false) :
    FAddV4.select f a b rm finite = FAddV4.copyOperand f a := by
  unfold FAddV4.select
  simp [han, hbn, hai, hbi, hza, hzb]

theorem signField_eq_ofBool (f : Format) (x : BitVec f.width) :
    BitVec.ofBool ((f.signField x).getLsbD 0) = f.signField x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  simp [BitVec.getLsbD_ofBool]

theorem signField_toNat_eq_if (f : Format) (x : BitVec f.width) :
    (f.signField x).toNat = if (f.signField x).getLsbD 0 then 1 else 0 := by
  rw [← signField_eq_ofBool f x]
  cases h : (f.signField x).getLsbD 0 <;> simp [BitVec.toNat_ofBool, h]

theorem toModel_toNatBits_eq (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (x : BitVec f.width) :
    (toModel f hf x).toNatBits = x.toNat := by
  unfold toModel
  have hexp : (f.expField x).toNat < 2 ^ (toFloatFormat f hf).expWidth := by
    simpa [toFloatFormat, FloatFormat.ieee] using expField_toNat_lt f x
  have hman : (f.manField x).toNat < 2 ^ (toFloatFormat f hf).fracWidth := by
    simpa [toFloatFormat, FloatFormat.ieee] using manField_toNat_lt f x
  rw [FloatLib.Floats.Formats.BinaryInterchange.KernelPath.toNatBits_ofFields
    (toFloatFormat f hf) ((f.signField x).getLsbD 0) (f.expField x).toNat
    (f.manField x).toNat hexp hman]
  rw [signPos_toFloatFormat, fracWidth_toFloatFormat]
  have hx : x.toNat = (f.pack (f.signField x) (f.expField x) (f.manField x)).toNat := by
    rw [pack_fields_eq_self f hpad x]
  rw [hx, pack_toNat_pad0 f hpad, signField_toNat_eq_if f x]
  split_ifs <;> simp <;> ring

theorem toDyadic?_of_isZero (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isZero x = true) :
    Model.toDyadic? (toModel f hf x) =
      some { negative := (f.signField x).getLsbD 0, significand := 0, exponent := 0 } := by
  have hzM : Model.isZero (toModel f hf x) = true := by
    rw [isZero_toModel]
    exact h
  have hd := Model.toDyadic?_eq_zero_of_isZero_eq_true (toModel f hf x) hzM
  simpa [signBit_toModel] using hd

theorem exists_toDyadic?_of_isFiniteNonzeroB (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (h : f.isFiniteNonzeroB x = true) :
    ∃ d, Model.toDyadic? (toModel f hf x) = some d := by
  have hnan : Model.isNaN (toModel f hf x) = false := by
    rw [isNaN_toModel]
    exact isFiniteNonzeroB_not_nan f x h
  have hinf : Model.isInfinite (toModel f hf x) = false := by
    rw [isInfinite_toModel]
    exact isFiniteNonzeroB_not_inf f x h
  have hfin : Model.isFinite (toModel f hf x) = true :=
    Model.isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false _ hnan hinf
  exact Model.exists_toDyadic?_of_isFinite hfin

theorem toDyadic?_significand_ne_zero_of_not_isZero (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (d : FloatLib.Numerics.Dyadic)
    (hd : Model.toDyadic? (toModel f hf x) = some d)
    (hz : f.isZero x = false) : d.significand ≠ 0 := by
  intro hzero
  have hzM := Model.isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero hd hzero
  have hzf := isZero_toModel f hf x
  rw [hzf] at hzM
  simp [hz] at hzM

theorem modelAdd_both_zero_toNat_spec (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hza : f.isZero a = true) (hzb : f.isZero b = true) :
    (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)).toNatBits =
      (FAddV5.specResult f a b rm).toNat := by
  let d1 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField a).getLsbD 0, significand := 0, exponent := 0 }
  let d2 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField b).getLsbD 0, significand := 0, exponent := 0 }
  have hd1 : Model.toDyadic? (toModel f hf a) = some d1 := by
    simpa [d1] using toDyadic?_of_isZero f hf a hza
  have hd2 : Model.toDyadic? (toModel f hf b) = some d2 := by
    simpa [d2] using toDyadic?_of_isZero f hf b hzb
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    (toIEEEMode rm) (toModel f hf a) (toModel f hf b) d1 d2 hd1 hd2
  rw [hadd]
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
  have hzero : (Model.addDyadic d1 d2).significand = 0 := by
    dsimp [d1, d2, Model.addDyadic]
    rw [FloatLib.Numerics.Dyadic.add_of_significands_eq_zero d1 d2 (by simp [d1]) (by simp [d2])]
  have hzeroBool : ((Model.addDyadic d1 d2).significand == 0) = true := by
    simp [hzero]
  rw [hzeroBool]
  simp only [if_true]
  unfold Model.zeroForExactSum
  rw [modelZero_toNat f hf ((toIEEEMode rm).zeroSumSign d1.negative d2.negative)]
  unfold FAddV5.specResult FAddV4.spec
  rw [FAddV4.select_both_zero f a b rm (FAddV4.finiteSpec f a b rm) hza hzb
    (isNaN_eq_false_of_isZero f hf a hza) (isNaN_eq_false_of_isZero f hf b hzb)
    (isInf_eq_false_of_isZero f hf a hza) (isInf_eq_false_of_isZero f hf b hzb)]
  rw [FAddV4.zero_toNat_pad0 f hpad]
  rw [bothZeroSign_eq_zeroSumSign rm ((f.signField a).getLsbD 0) ((f.signField b).getLsbD 0)]

theorem modelAdd_one_zero_left_toNat_spec (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hza : f.isZero a = true) (hb : f.isFiniteNonzeroB b = true) :
    (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)).toNatBits =
      (FAddV5.specResult f a b rm).toNat := by
  let d1 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField a).getLsbD 0, significand := 0, exponent := 0 }
  have hd1 : Model.toDyadic? (toModel f hf a) = some d1 := by
    simpa [d1] using toDyadic?_of_isZero f hf a hza
  obtain ⟨d2, hd2⟩ := exists_toDyadic?_of_isFiniteNonzeroB f hf b hb
  have hbzero : f.isZero b = false := isFiniteNonzeroB_not_zero f b hb
  have hd2sig : d2.significand ≠ 0 :=
    toDyadic?_significand_ne_zero_of_not_isZero f hf b d2 hd2 hbzero
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    (toIEEEMode rm) (toModel f hf a) (toModel f hf b) d1 d2 hd1 hd2
  rw [hadd]
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
  have hsum : Model.addDyadic d1 d2 = d2 := by
    dsimp [d1, Model.addDyadic]
    exact FloatLib.Numerics.Dyadic.add_eq_right_of_significand_eq_zero _ _ (by simp [d1]) hd2sig
  have hsumSig : (Model.addDyadic d1 d2).significand ≠ 0 := by
    rw [hsum]
    exact hd2sig
  have hzeroBool : ((Model.addDyadic d1 d2).significand == 0) = false := by
    simp [hsumSig]
  rw [hzeroBool]
  simp only [Bool.false_eq_true, if_false]
  rw [hsum]
  rw [Model.Internal.Directed.roundDyadic_toDyadic? (isIEEE_toFloatFormat f hf) (toIEEEMode rm) hd2]
  rw [toModel_toNatBits_eq f hf hpad b]
  unfold FAddV5.specResult FAddV4.spec
  rw [FAddV4.select_one_zero_left f a b rm (FAddV4.finiteSpec f a b rm) hza hbzero
    (isNaN_eq_false_of_isZero f hf a hza) (isFiniteNonzeroB_not_nan f b hb)
    (isInf_eq_false_of_isZero f hf a hza) (isFiniteNonzeroB_not_inf f b hb)]
  rw [FAddV4.copyOperand_eq_self f hpad b]

theorem modelAdd_one_zero_right_toNat_spec (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (ha : f.isFiniteNonzeroB a = true) (hzb : f.isZero b = true) :
    (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)).toNatBits =
      (FAddV5.specResult f a b rm).toNat := by
  obtain ⟨d1, hd1⟩ := exists_toDyadic?_of_isFiniteNonzeroB f hf a ha
  let d2 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField b).getLsbD 0, significand := 0, exponent := 0 }
  have hd2 : Model.toDyadic? (toModel f hf b) = some d2 := by
    simpa [d2] using toDyadic?_of_isZero f hf b hzb
  have hazero : f.isZero a = false := isFiniteNonzeroB_not_zero f a ha
  have hd1sig : d1.significand ≠ 0 :=
    toDyadic?_significand_ne_zero_of_not_isZero f hf a d1 hd1 hazero
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    (toIEEEMode rm) (toModel f hf a) (toModel f hf b) d1 d2 hd1 hd2
  rw [hadd]
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
  have hsum : Model.addDyadic d1 d2 = d1 := by
    dsimp [d2, Model.addDyadic]
    exact FloatLib.Numerics.Dyadic.add_eq_left_of_significand_eq_zero _ _ (by simp [d2]) hd1sig
  have hsumSig : (Model.addDyadic d1 d2).significand ≠ 0 := by
    rw [hsum]
    exact hd1sig
  have hzeroBool : ((Model.addDyadic d1 d2).significand == 0) = false := by
    simp [hsumSig]
  rw [hzeroBool]
  simp only [Bool.false_eq_true, if_false]
  rw [hsum]
  rw [Model.Internal.Directed.roundDyadic_toDyadic? (isIEEE_toFloatFormat f hf) (toIEEEMode rm) hd1]
  rw [toModel_toNatBits_eq f hf hpad a]
  unfold FAddV5.specResult FAddV4.spec
  rw [FAddV4.select_one_zero_right f a b rm (FAddV4.finiteSpec f a b rm) hazero hzb
    (isFiniteNonzeroB_not_nan f a ha) (isNaN_eq_false_of_isZero f hf b hzb)
    (isFiniteNonzeroB_not_inf f a ha) (isInf_eq_false_of_isZero f hf b hzb)]
  rw [FAddV4.copyOperand_eq_self f hpad a]

theorem expField_pack (f : Format) (hpad : f.pad = 0)
    (s : BitVec 1) (e : BitVec f.eBits) (m : BitVec f.mBits)
    (he : e.toNat < 2 ^ f.eBits) (hm : m.toNat < 2 ^ f.mBits) :
    (f.expField (f.pack s e m)).toNat = e.toNat := by
  rw [expField_toNat_eq f hpad, pack_toNat_pad0 f hpad, Nat.shiftRight_eq_div_pow]
  have h1 : s.toNat * 2 ^ (f.eBits + f.mBits) =
      (s.toNat * 2 ^ f.eBits) * 2 ^ f.mBits := by
    rw [Nat.pow_add]
    ring
  have h2 : (s.toNat * 2 ^ f.eBits) * 2 ^ f.mBits + e.toNat * 2 ^ f.mBits + m.toNat =
      m.toNat + (s.toNat * 2 ^ f.eBits + e.toNat) * 2 ^ f.mBits := by ring
  rw [h1, h2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  rw [Nat.div_eq_of_lt hm]
  simp

theorem manField_pack (f : Format) (hpad : f.pad = 0)
    (s : BitVec 1) (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hm : m.toNat < 2 ^ f.mBits) :
    (f.manField (f.pack s e m)).toNat = m.toNat := by
  rw [manField_toNat_eq_mod f hpad, pack_toNat_pad0 f hpad]
  have h1 : s.toNat * 2 ^ (f.eBits + f.mBits) =
      (s.toNat * 2 ^ f.eBits) * 2 ^ f.mBits := by
    rw [Nat.pow_add]
    ring
  have h2 : (s.toNat * 2 ^ f.eBits) * 2 ^ f.mBits + e.toNat * 2 ^ f.mBits + m.toNat =
      m.toNat + (s.toNat * 2 ^ f.eBits + e.toNat) * 2 ^ f.mBits := by ring
  rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

theorem FAddV4.qNaN_isNaN (f : Format) (hf : f.Valid) (hpad : f.pad = 0) :
    f.isNaN (FAddV4.qNaN f) = true := by
  have he : (BitVec.ofNat f.eBits (2 ^ f.eBits - 1)).toNat = 2 ^ f.eBits - 1 := by
    rw [BitVec.toNat_ofNat]
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    rw [Nat.mod_eq_of_lt (by omega)]
  have he_lt : 2 ^ f.eBits - 1 < 2 ^ f.eBits := by
    have hpos := Nat.two_pow_pos f.eBits
    omega
  have hm : (BitVec.ofNat f.mBits (2 ^ (f.mBits - 1))).toNat = 2 ^ (f.mBits - 1) := by
    rw [BitVec.toNat_ofNat]
    have hmpos : 1 ≤ f.mBits := hf.2
    have hlt : f.mBits - 1 < f.mBits := by omega
    have hpow : 2 ^ (f.mBits - 1) < 2 ^ f.mBits :=
      Nat.pow_lt_pow_right (by decide) hlt
    rw [Nat.mod_eq_of_lt hpow]
  have hm_lt : 2 ^ (f.mBits - 1) < 2 ^ f.mBits := by
    have hmpos : 1 ≤ f.mBits := hf.2
    have hlt : f.mBits - 1 < f.mBits := by omega
    exact Nat.pow_lt_pow_right (by decide) hlt
  have hexp := expField_pack f hpad (BitVec.ofBool false)
    (BitVec.ofNat f.eBits (2 ^ f.eBits - 1)) (BitVec.ofNat f.mBits (2 ^ (f.mBits - 1)))
    (by rw [he]; exact he_lt) (by rw [hm]; exact hm_lt)
  have hman := manField_pack f hpad (BitVec.ofBool false)
    (BitVec.ofNat f.eBits (2 ^ f.eBits - 1)) (BitVec.ofNat f.mBits (2 ^ (f.mBits - 1)))
    (by rw [hm]; exact hm_lt)
  unfold FAddV4.qNaN
  unfold Format.isNaN
  rw [hexp, hman]
  simp [he, hm, Nat.two_pow_pos]

theorem eq_inf_of_isInf (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (x : BitVec f.width) (h : f.isInf x = true) :
    x = FAddV4.inf f ((f.signField x).getLsbD 0) := by
  have h' := h
  unfold Format.isInf at h'
  simp [Bool.and_eq_true] at h'
  have hexp : (f.expField x).toNat = 2 ^ f.eBits - 1 := h'.1
  have hman : (f.manField x).toNat = 0 := h'.2
  have heq_exp : f.expField x = BitVec.ofNat f.eBits (2 ^ f.eBits - 1) := by
    apply BitVec.toNat_inj.mp
    rw [hexp, BitVec.toNat_ofNat]
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    rw [Nat.mod_eq_of_lt (by omega)]
  have heq_man : f.manField x = BitVec.ofNat f.mBits 0 := by
    apply BitVec.toNat_inj.mp
    rw [hman, BitVec.toNat_ofNat]
    simp
  conv_lhs => rw [← pack_fields_eq_self f hpad x]
  rw [heq_exp, heq_man]
  unfold FAddV4.inf
  conv_lhs => rw [← signField_eq_ofBool f x]

theorem invalidResult_isNaN (f : Format) (hf : f.Valid) :
    Model.isNaN (Model.invalidResult (toFloatFormat f hf)) = true := by
  have hencoding : (toFloatFormat f hf).encoding = .ieee := encoding_toFloatFormat f hf
  simp [Model.invalidResult, hencoding, Model.isNaN_canonicalNaN hencoding]

theorem FAddV4.select_nan (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode) (finite : BitVec f.width)
    (h : (f.isNaN a || f.isNaN b) = true) :
    FAddV4.select f a b rm finite = FAddV4.qNaN f := by
  unfold FAddV4.select
  simp [h]

theorem FAddV4.select_both_inf_same (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode) (finite : BitVec f.width)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = true) (hbi : f.isInf b = true)
    (hs : (f.signField a).getLsbD 0 = (f.signField b).getLsbD 0) :
    FAddV4.select f a b rm finite = FAddV4.inf f ((f.signField a).getLsbD 0) := by
  have hs' : (f.signField a)[0] = (f.signField b)[0] := by
    simpa [BitVec.getLsbD_eq_getElem (i := 0) (x := f.signField a) (by omega),
      BitVec.getLsbD_eq_getElem (i := 0) (x := f.signField b) (by omega)] using hs
  unfold FAddV4.select
  simp [han, hbn, hai, hbi, hs']

theorem FAddV4.select_both_inf_opposite (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode) (finite : BitVec f.width)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = true) (hbi : f.isInf b = true)
    (hs : (f.signField a).getLsbD 0 ≠ (f.signField b).getLsbD 0) :
    FAddV4.select f a b rm finite = FAddV4.qNaN f := by
  have hs' : (f.signField a)[0] ≠ (f.signField b)[0] := by
    simpa [BitVec.getLsbD_eq_getElem (i := 0) (x := f.signField a) (by omega),
      BitVec.getLsbD_eq_getElem (i := 0) (x := f.signField b) (by omega)] using hs
  unfold FAddV4.select
  simp [han, hbn, hai, hbi, hs']

theorem FAddV4.select_one_inf_left (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode) (finite : BitVec f.width)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = true) (hbi : f.isInf b = false) :
    FAddV4.select f a b rm finite = FAddV4.inf f ((f.signField a).getLsbD 0) := by
  unfold FAddV4.select
  simp [han, hbn, hai, hbi]

theorem FAddV4.select_one_inf_right (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode) (finite : BitVec f.width)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = true) :
    FAddV4.select f a b rm finite = FAddV4.inf f ((f.signField b).getLsbD 0) := by
  unfold FAddV4.select
  simp [han, hbn, hai, hbi]

theorem Model.isFinite_eq_false_of_isInfinite_of_isIEEE (fmt : FloatFormat)
    (hfmt : fmt.isIEEE = true) {x : Model fmt} (h : Model.isInfinite x = true) :
    Model.isFinite x = false := by
  have hencoding : fmt.encoding = .ieee := ((FloatFormat.isIEEE_eq_true_iff fmt).mp hfmt).1
  unfold Model.isFinite Model.isInfinite at *
  simp [hencoding, Model.IEEE.isFinite, Model.IEEE.isInfinite, Bool.and_eq_true,
    beq_iff_eq] at h ⊢
  exact h.1

theorem Model.Spec.add_of_inf_same {fmt : FloatFormat} (x y : Model fmt)
    (hxN : Model.isNaN x = false) (hyN : Model.isNaN y = false)
    (hxI : Model.isInfinite x = true) (hyI : Model.isInfinite y = true)
    (hs : Model.signBit x = Model.signBit y) :
    Model.Spec.add x y = x := by
  have hchoose : Model.chooseNaN2 x y = none :=
    (Model.chooseNaN2_eq_none_iff x y).2 ⟨hxN, hyN⟩
  unfold Model.Spec.add
  rw [Model.toDyadic?_eq_none_of_isInfinite_eq_true hxI,
    Model.toDyadic?_eq_none_of_isInfinite_eq_true hyI]
  simp [hchoose, hxI, hyI, hs]

theorem Model.Spec.add_of_inf_opposite {fmt : FloatFormat} (x y : Model fmt)
    (hxN : Model.isNaN x = false) (hyN : Model.isNaN y = false)
    (hxI : Model.isInfinite x = true) (hyI : Model.isInfinite y = true)
    (hs : Model.signBit x ≠ Model.signBit y) :
    Model.Spec.add x y = Model.invalidResult fmt := by
  have hchoose : Model.chooseNaN2 x y = none :=
    (Model.chooseNaN2_eq_none_iff x y).2 ⟨hxN, hyN⟩
  unfold Model.Spec.add
  rw [Model.toDyadic?_eq_none_of_isInfinite_eq_true hxI,
    Model.toDyadic?_eq_none_of_isInfinite_eq_true hyI]
  simp [hchoose, hxI, hyI, hs]

theorem Model.Spec.add_of_inf_left {fmt : FloatFormat} (x y : Model fmt)
    (hxN : Model.isNaN x = false) (hyN : Model.isNaN y = false)
    (hxI : Model.isInfinite x = true) (hyI : Model.isInfinite y = false) :
    Model.Spec.add x y = x := by
  have hchoose : Model.chooseNaN2 x y = none :=
    (Model.chooseNaN2_eq_none_iff x y).2 ⟨hxN, hyN⟩
  unfold Model.Spec.add
  rw [Model.toDyadic?_eq_none_of_isInfinite_eq_true hxI]
  simp [hchoose, hxI, hyI]

theorem Model.Spec.add_of_inf_right {fmt : FloatFormat} (x y : Model fmt)
    (hxN : Model.isNaN x = false) (hyN : Model.isNaN y = false)
    (hxI : Model.isInfinite x = false) (hyI : Model.isInfinite y = true) :
    Model.Spec.add x y = y := by
  have hchoose : Model.chooseNaN2 x y = none :=
    (Model.chooseNaN2_eq_none_iff x y).2 ⟨hxN, hyN⟩
  unfold Model.Spec.add
  rw [Model.toDyadic?_eq_none_of_isInfinite_eq_true hyI]
  simp [hchoose, hxI, hyI]

theorem isNaN_eq_of_toNat_eq (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (x : BitVec f.width) (m : Model (toFloatFormat f hf))
    (h : x.toNat = m.toNatBits) :
    f.isNaN x = Model.isNaN m := by
  have hx : (toModel f hf x).toNatBits = m.toNatBits := by
    rw [toModel_toNatBits_eq f hf hpad x, h]
  have hm : toModel f hf x = m := Model.toNatBits_injective hx
  rw [← isNaN_toModel f hf x, hm]

theorem resultAgrees_nan (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (h : f.isNaN a = true ∨ f.isNaN b = true) :
    resultAgrees f (toFloatFormat f hf) (FAddV5.specResult f a b rm)
      (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)) := by
  have hbool : (f.isNaN a || f.isNaN b) = true := by
    cases h with
    | inl h => simp [h]
    | inr h => simp [h]
  have hq : f.isNaN (FAddV5.specResult f a b rm) = true := by
    unfold FAddV5.specResult FAddV4.spec
    rw [FAddV4.select_nan f a b rm (FAddV4.finiteSpec f a b rm) hbool]
    exact FAddV4.qNaN_isNaN f hf hpad
  have hM : Model.isNaN (Model.add (toModel f hf a) (toModel f hf b)
      (mode := toIEEEMode rm)) = true := by
    apply Model.isNaN_add_of_isNaN
    cases h with
    | inl h => left; rw [isNaN_toModel]; exact h
    | inr h => right; rw [isNaN_toModel]; exact h
  exact Or.inl ⟨hq, hM⟩

theorem resultAgrees_inf_same (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = true) (hbi : f.isInf b = true)
    (hs : (f.signField a).getLsbD 0 = (f.signField b).getLsbD 0) :
    resultAgrees f (toFloatFormat f hf) (FAddV5.specResult f a b rm)
      (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)) := by
  let x := toModel f hf a
  let y := toModel f hf b
  have hxN : Model.isNaN x = false := by
    dsimp [x]
    rw [isNaN_toModel]
    exact han
  have hyN : Model.isNaN y = false := by
    dsimp [y]
    rw [isNaN_toModel]
    exact hbn
  have hxI : Model.isInfinite x = true := by
    dsimp [x]
    rw [isInfinite_toModel]
    exact hai
  have hyI : Model.isInfinite y = true := by
    dsimp [y]
    rw [isInfinite_toModel]
    exact hbi
  have hxS : Model.signBit x = (f.signField a).getLsbD 0 := by
    dsimp [x]
    exact signBit_toModel f hf a
  have hyS : Model.signBit y = (f.signField b).getLsbD 0 := by
    dsimp [y]
    exact signBit_toModel f hf b
  have hsM : Model.signBit x = Model.signBit y := by rw [hxS, hyS, hs]
  have hnonfin : Model.isFinite x = false ∨ Model.isFinite y = false := by
    left
    exact Model.isFinite_eq_false_of_isInfinite_of_isIEEE (toFloatFormat f hf)
      (isIEEE_toFloatFormat f hf) hxI
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_nonFinite
    (toIEEEMode rm) x y hnonfin
  have hspec := Model.Spec.add_of_inf_same x y hxN hyN hxI hyI hsM
  have hMword : (Model.add x y (mode := toIEEEMode rm)).toNatBits = x.toNatBits := by
    rw [hadd, hspec]
  have hMnan : Model.isNaN (Model.add x y (mode := toIEEEMode rm)) = false := by
    rw [hadd, hspec]
    exact hxN
  have hq : FAddV5.specResult f a b rm = FAddV4.inf f ((f.signField a).getLsbD 0) := by
    unfold FAddV5.specResult FAddV4.spec
    rw [FAddV4.select_both_inf_same f a b rm (FAddV4.finiteSpec f a b rm) han hbn hai hbi hs]
  have hinf_eq : a = FAddV4.inf f ((f.signField a).getLsbD 0) :=
    eq_inf_of_isInf f hf hpad a hai
  have hqnan : f.isNaN (FAddV5.specResult f a b rm) = false := by
    rw [hq, ← hinf_eq]
    exact han
  have hword : (FAddV5.specResult f a b rm).toNat =
      (Model.add x y (mode := toIEEEMode rm)).toNatBits := by
    rw [hq, hMword]
    have hxword : x.toNatBits = a.toNat := by
      dsimp [x]
      exact toModel_toNatBits_eq f hf hpad a
    rw [hxword]
    conv_rhs => rw [hinf_eq]
  exact Or.inr ⟨hqnan, hMnan, hword⟩

theorem resultAgrees_inf_opposite (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = true) (hbi : f.isInf b = true)
    (hs : (f.signField a).getLsbD 0 ≠ (f.signField b).getLsbD 0) :
    resultAgrees f (toFloatFormat f hf) (FAddV5.specResult f a b rm)
      (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)) := by
  let x := toModel f hf a
  let y := toModel f hf b
  have hxN : Model.isNaN x = false := by
    dsimp [x]; rw [isNaN_toModel]; exact han
  have hyN : Model.isNaN y = false := by
    dsimp [y]; rw [isNaN_toModel]; exact hbn
  have hxI : Model.isInfinite x = true := by
    dsimp [x]; rw [isInfinite_toModel]; exact hai
  have hyI : Model.isInfinite y = true := by
    dsimp [y]; rw [isInfinite_toModel]; exact hbi
  have hxS : Model.signBit x = (f.signField a).getLsbD 0 := by
    dsimp [x]; exact signBit_toModel f hf a
  have hyS : Model.signBit y = (f.signField b).getLsbD 0 := by
    dsimp [y]; exact signBit_toModel f hf b
  have hsM : Model.signBit x ≠ Model.signBit y := by rw [hxS, hyS]; exact hs
  have hnonfin : Model.isFinite x = false ∨ Model.isFinite y = false := by
    left
    exact Model.isFinite_eq_false_of_isInfinite_of_isIEEE (toFloatFormat f hf)
      (isIEEE_toFloatFormat f hf) hxI
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_nonFinite
    (toIEEEMode rm) x y hnonfin
  have hspec := Model.Spec.add_of_inf_opposite x y hxN hyN hxI hyI hsM
  have hMnan : Model.isNaN (Model.add x y (mode := toIEEEMode rm)) = true := by
    rw [hadd, hspec]
    exact invalidResult_isNaN f hf
  have hq : f.isNaN (FAddV5.specResult f a b rm) = true := by
    unfold FAddV5.specResult FAddV4.spec
    rw [FAddV4.select_both_inf_opposite f a b rm (FAddV4.finiteSpec f a b rm) han hbn hai hbi hs]
    exact FAddV4.qNaN_isNaN f hf hpad
  exact Or.inl ⟨hq, hMnan⟩

theorem resultAgrees_inf_left (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = true) (hbi : f.isInf b = false) :
    resultAgrees f (toFloatFormat f hf) (FAddV5.specResult f a b rm)
      (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)) := by
  let x := toModel f hf a
  let y := toModel f hf b
  have hxN : Model.isNaN x = false := by
    dsimp [x]; rw [isNaN_toModel]; exact han
  have hyN : Model.isNaN y = false := by
    dsimp [y]; rw [isNaN_toModel]; exact hbn
  have hxI : Model.isInfinite x = true := by
    dsimp [x]; rw [isInfinite_toModel]; exact hai
  have hyI : Model.isInfinite y = false := by
    dsimp [y]; rw [isInfinite_toModel]; exact hbi
  have hnonfin : Model.isFinite x = false ∨ Model.isFinite y = false := by
    left
    exact Model.isFinite_eq_false_of_isInfinite_of_isIEEE (toFloatFormat f hf)
      (isIEEE_toFloatFormat f hf) hxI
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_nonFinite
    (toIEEEMode rm) x y hnonfin
  have hspec := Model.Spec.add_of_inf_left x y hxN hyN hxI hyI
  have hMword : (Model.add x y (mode := toIEEEMode rm)).toNatBits = x.toNatBits := by
    rw [hadd, hspec]
  have hMnan : Model.isNaN (Model.add x y (mode := toIEEEMode rm)) = false := by
    rw [hadd, hspec]
    exact hxN
  have hq : FAddV5.specResult f a b rm = FAddV4.inf f ((f.signField a).getLsbD 0) := by
    unfold FAddV5.specResult FAddV4.spec
    rw [FAddV4.select_one_inf_left f a b rm (FAddV4.finiteSpec f a b rm) han hbn hai hbi]
  have hinf_eq : a = FAddV4.inf f ((f.signField a).getLsbD 0) :=
    eq_inf_of_isInf f hf hpad a hai
  have hqnan : f.isNaN (FAddV5.specResult f a b rm) = false := by
    rw [hq, ← hinf_eq]
    exact han
  have hword : (FAddV5.specResult f a b rm).toNat =
      (Model.add x y (mode := toIEEEMode rm)).toNatBits := by
    rw [hq, hMword]
    have hxword : x.toNatBits = a.toNat := by
      dsimp [x]
      exact toModel_toNatBits_eq f hf hpad a
    rw [hxword]
    conv_rhs => rw [hinf_eq]
  exact Or.inr ⟨hqnan, hMnan, hword⟩

theorem resultAgrees_inf_right (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = true) :
    resultAgrees f (toFloatFormat f hf) (FAddV5.specResult f a b rm)
      (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)) := by
  let x := toModel f hf a
  let y := toModel f hf b
  have hxN : Model.isNaN x = false := by
    dsimp [x]; rw [isNaN_toModel]; exact han
  have hyN : Model.isNaN y = false := by
    dsimp [y]; rw [isNaN_toModel]; exact hbn
  have hxI : Model.isInfinite x = false := by
    dsimp [x]; rw [isInfinite_toModel]; exact hai
  have hyI : Model.isInfinite y = true := by
    dsimp [y]; rw [isInfinite_toModel]; exact hbi
  have hnonfin : Model.isFinite x = false ∨ Model.isFinite y = false := by
    right
    exact Model.isFinite_eq_false_of_isInfinite_of_isIEEE (toFloatFormat f hf)
      (isIEEE_toFloatFormat f hf) hyI
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_nonFinite
    (toIEEEMode rm) x y hnonfin
  have hspec := Model.Spec.add_of_inf_right x y hxN hyN hxI hyI
  have hMword : (Model.add x y (mode := toIEEEMode rm)).toNatBits = y.toNatBits := by
    rw [hadd, hspec]
  have hMnan : Model.isNaN (Model.add x y (mode := toIEEEMode rm)) = false := by
    rw [hadd, hspec]
    exact hyN
  have hq : FAddV5.specResult f a b rm = FAddV4.inf f ((f.signField b).getLsbD 0) := by
    unfold FAddV5.specResult FAddV4.spec
    rw [FAddV4.select_one_inf_right f a b rm (FAddV4.finiteSpec f a b rm) han hbn hai hbi]
  have hinf_eq : b = FAddV4.inf f ((f.signField b).getLsbD 0) :=
    eq_inf_of_isInf f hf hpad b hbi
  have hqnan : f.isNaN (FAddV5.specResult f a b rm) = false := by
    rw [hq, ← hinf_eq]
    exact hbn
  have hword : (FAddV5.specResult f a b rm).toNat =
      (Model.add x y (mode := toIEEEMode rm)).toNatBits := by
    rw [hq, hMword]
    have hyword : y.toNatBits = b.toNat := by
      dsimp [y]
      exact toModel_toNatBits_eq f hf hpad b
    rw [hyword]
    conv_rhs => rw [hinf_eq]
  exact Or.inr ⟨hqnan, hMnan, hword⟩

theorem Model.isFinite_toModel_of_finite (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hn : f.isNaN x = false) (hi : f.isInf x = false) :
    Model.isFinite (toModel f hf x) = true := by
  have hnan : Model.isNaN (toModel f hf x) = false := by
    rw [isNaN_toModel]
    exact hn
  have hinf : Model.isInfinite (toModel f hf x) = false := by
    rw [isInfinite_toModel]
    exact hi
  exact Model.isFinite_eq_true_of_isNaN_eq_false_of_isInfinite_eq_false _ hnan hinf

theorem resultAgrees_finite (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false) :
    resultAgrees f (toFloatFormat f hf) (FAddV5.specResult f a b rm)
      (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)) := by
  have hword : (FAddV5.specResult f a b rm).toNat =
      (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)).toNatBits := by
    by_cases hza : f.isZero a = true
    · by_cases hzb : f.isZero b = true
      · exact (modelAdd_both_zero_toNat_spec f hf hpad a b rm hza hzb).symm
      · have hb : f.isFiniteNonzeroB b = true := by
          unfold Format.isFiniteNonzeroB
          simp [hbn, hbi, hzb]
        exact (modelAdd_one_zero_left_toNat_spec f hf hpad a b rm hza hb).symm
    · by_cases hzb : f.isZero b = true
      · have ha : f.isFiniteNonzeroB a = true := by
          unfold Format.isFiniteNonzeroB
          simp [han, hai, hza]
        exact (modelAdd_one_zero_right_toNat_spec f hf hpad a b rm ha hzb).symm
      · have ha : f.isFiniteNonzeroB a = true := by
          unfold Format.isFiniteNonzeroB
          simp [han, hai, hza]
        have hb : f.isFiniteNonzeroB b = true := by
          unfold Format.isFiniteNonzeroB
          simp [hbn, hbi, hzb]
        obtain ⟨d1, hd1⟩ := exists_toDyadic?_of_isFiniteNonzeroB f hf a ha
        obtain ⟨d2, hd2⟩ := exists_toDyadic?_of_isFiniteNonzeroB f hf b hb
        exact (modelAdd_finite_toNat_spec f hf hpad a b d1 d2 hd1 hd2 rm ha hb).symm
  have hxfin : Model.isFinite (toModel f hf a) = true :=
    Model.isFinite_toModel_of_finite f hf a han hai
  have hyfin : Model.isFinite (toModel f hf b) = true :=
    Model.isFinite_toModel_of_finite f hf b hbn hbi
  have hMnan : Model.isNaN (Model.add (toModel f hf a) (toModel f hf b)
      (mode := toIEEEMode rm)) = false :=
    Model.isNaN_add_eq_false_of_isFinite (toModel f hf a) (toModel f hf b)
      (toIEEEMode rm) (isIEEE_toFloatFormat f hf) hxfin hyfin
  have hqnan : f.isNaN (FAddV5.specResult f a b rm) = false := by
    rw [isNaN_eq_of_toNat_eq f hf hpad (FAddV5.specResult f a b rm)
      (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)) hword]
    exact hMnan
  exact Or.inr ⟨hqnan, hMnan, hword⟩

theorem resultAgrees_all (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    resultAgrees f (toFloatFormat f hf) (FAddV5.specResult f a b rm)
      (Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm)) := by
  by_cases han : f.isNaN a = true
  · exact resultAgrees_nan f hf hpad a b rm (Or.inl han)
  · have hanf : f.isNaN a = false := by
      cases h : f.isNaN a <;> simp_all
    by_cases hbn : f.isNaN b = true
    · exact resultAgrees_nan f hf hpad a b rm (Or.inr hbn)
    · have hbnf : f.isNaN b = false := by
        cases h : f.isNaN b <;> simp_all
      by_cases hai : f.isInf a = true
      · by_cases hbi : f.isInf b = true
        · by_cases hs : (f.signField a).getLsbD 0 = (f.signField b).getLsbD 0
          · exact resultAgrees_inf_same f hf hpad a b rm hanf hbnf hai hbi hs
          · exact resultAgrees_inf_opposite f hf hpad a b rm hanf hbnf hai hbi hs
        · have hbif : f.isInf b = false := by
            cases h : f.isInf b <;> simp_all
          exact resultAgrees_inf_left f hf hpad a b rm hanf hbnf hai hbif
      · have haif : f.isInf a = false := by
          cases h : f.isInf a <;> simp_all
        by_cases hbi : f.isInf b = true
        · exact resultAgrees_inf_right f hf hpad a b rm hanf hbnf haif hbi
        · have hbif : f.isInf b = false := by
            cases h : f.isInf b <;> simp_all
          exact resultAgrees_finite f hf hpad a b rm hanf hbnf haif hbif

theorem resultAgrees_all_status (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    resultAgrees f (toFloatFormat f hf) (FAddV5.specResult f a b rm)
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).value := by
  rw [Model.value_add]
  exact resultAgrees_all f hf hpad a b rm

theorem resultAgrees_impl (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) (tm : TininessMode) :
    resultAgrees f (toFloatFormat f hf) (FAddV5 f a b rm tm).1
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).value := by
  rw [FAddV5_correct f hf a b rm tm]
  exact resultAgrees_all_status f hf hpad a b rm

theorem isInf_eq_false_of_isNaN (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isNaN x = true) : f.isInf x = false := by
  unfold Format.isNaN at h
  simp [Bool.and_eq_true] at h
  have he : (f.expField x).toNat = 2 ^ f.eBits - 1 := h.1
  have hm : (f.manField x).toNat ≠ 0 := by simpa using h.2
  unfold Format.isInf
  simp [he, hm]

theorem isNaN_eq_false_of_isInf (f : Format) (hf : f.Valid) (x : BitVec f.width)
    (h : f.isInf x = true) : f.isNaN x = false := by
  unfold Format.isInf at h
  simp [Bool.and_eq_true] at h
  have he : (f.expField x).toNat = 2 ^ f.eBits - 1 := h.1
  have hm : (f.manField x).toNat = 0 := h.2
  unfold Format.isNaN
  simp [he, hm]

theorem isFiniteNonzeroB_eq_false_of_isNaN (f : Format) (x : BitVec f.width)
    (h : f.isNaN x = true) : f.isFiniteNonzeroB x = false := by
  unfold Format.isFiniteNonzeroB
  simp [h]

theorem isFiniteNonzeroB_eq_false_of_isInf (f : Format) (x : BitVec f.width)
    (h : f.isInf x = true) : f.isFiniteNonzeroB x = false := by
  unfold Format.isFiniteNonzeroB
  simp [h]

theorem generatedInvalid_eq (f : Format) (hf : f.Valid) (a b : BitVec f.width) :
    (f.isInf a && f.isInf b &&
        ((f.signField a).getLsbD 0 != (f.signField b).getLsbD 0)) =
      (!f.isNaN a && !f.isNaN b &&
        (f.isInf a && f.isInf b &&
          ((f.signField a).getLsbD 0 != (f.signField b).getLsbD 0))) := by
  by_cases hia : f.isInf a = true
  · by_cases hib : f.isInf b = true
    · have hna := isNaN_eq_false_of_isInf f hf a hia
      have hnb := isNaN_eq_false_of_isInf f hf b hib
      simp [hia, hib, hna, hnb]
    · simp [hia, hib]
  · simp [hia]

theorem flags_nonfinite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (h : f.isNaN a = true ∨ f.isInf a = true ∨ f.isNaN b = true ∨ f.isInf b = true) :
    toIEEEStatus (FAddV5.specFlags f a b rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
  have hnone : Model.toDyadic? (toModel f hf a) = none ∨
      Model.toDyadic? (toModel f hf b) = none := by
    rcases h with haN | haI | hbN | hbI
    · left
      apply Model.toDyadic?_eq_none_of_isNaN
      rw [isNaN_toModel]
      exact haN
    · left
      apply Model.toDyadic?_eq_none_of_isInfinite_eq_true
      rw [isInfinite_toModel]
      exact haI
    · right
      apply Model.toDyadic?_eq_none_of_isNaN
      rw [isNaN_toModel]
      exact hbN
    · right
      apply Model.toDyadic?_eq_none_of_isInfinite_eq_true
      rw [isInfinite_toModel]
      exact hbI
  have hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false := by
    rcases h with haN | haI | hbN | hbI
    · have ha := isFiniteNonzeroB_eq_false_of_isNaN f a haN
      rw [ha]
      rfl
    · have ha := isFiniteNonzeroB_eq_false_of_isInf f a haI
      rw [ha]
      rfl
    · have hb := isFiniteNonzeroB_eq_false_of_isNaN f b hbN
      rw [hb]
      cases f.isFiniteNonzeroB a <;> rfl
    · have hb := isFiniteNonzeroB_eq_false_of_isInf f b hbI
      rw [hb]
      cases f.isFiniteNonzeroB a <;> rfl
  have hinv :
      (f.isSNaN a || f.isSNaN b ||
          (f.isInf a && f.isInf b &&
            ((f.signField a).getLsbD 0 != (f.signField b).getLsbD 0))) =
        (Model.isSignaling (toModel f hf a) || Model.isSignaling (toModel f hf b) ||
          (!Model.isNaN (toModel f hf a) && !Model.isNaN (toModel f hf b) &&
            (Model.isInfinite (toModel f hf a) && Model.isInfinite (toModel f hf b) &&
              (Model.signBit (toModel f hf a) != Model.signBit (toModel f hf b))))) := by
    rw [isSignaling_toModel, isSignaling_toModel, isNaN_toModel, isNaN_toModel,
      isInfinite_toModel, isInfinite_toModel, signBit_toModel, signBit_toModel]
    conv_lhs => rw [generatedInvalid_eq f hf a b]
  have hinv' :
      (f.isSNaN a || f.isSNaN b ||
          (f.isInf a && f.isInf b &&
            ((f.signField a)[0] != (f.signField b)[0]))) =
        (Model.isSignaling (toModel f hf a) || Model.isSignaling (toModel f hf b) ||
          (!Model.isNaN (toModel f hf a) && !Model.isNaN (toModel f hf b) &&
            (Model.isInfinite (toModel f hf a) && Model.isInfinite (toModel f hf b) &&
              (Model.signBit (toModel f hf a) != Model.signBit (toModel f hf b))))) := by
    simpa [BitVec.getLsbD_eq_getElem (i := 0) (x := f.signField a) (by omega),
      BitVec.getLsbD_eq_getElem (i := 0) (x := f.signField b) (by omega)] using hinv
  unfold FAddV5.specFlags toIEEEStatus
  unfold Model.add
  rcases hnone with hxa | hyb
  · simp only [Model.Internal.Status.add, hxa]
    unfold Model.outcomeWithInvalid
    rw [hinv]
    simp only [hfin]
    cases hI : (Model.isSignaling (toModel f hf a) || Model.isSignaling (toModel f hf b) ||
        (!Model.isNaN (toModel f hf a) && !Model.isNaN (toModel f hf b) &&
          (Model.isInfinite (toModel f hf a) && Model.isInfinite (toModel f hf b) &&
            (Model.signBit (toModel f hf a) != Model.signBit (toModel f hf b))))) <;>
      simp [hI, FloatLib.Numerics.IEEEStatus.clear]
  · simp only [Model.Internal.Status.add, hyb]
    unfold Model.outcomeWithInvalid
    rw [hinv]
    simp only [hfin]
    cases hI : (Model.isSignaling (toModel f hf a) || Model.isSignaling (toModel f hf b) ||
        (!Model.isNaN (toModel f hf a) && !Model.isNaN (toModel f hf b) &&
          (Model.isInfinite (toModel f hf a) && Model.isInfinite (toModel f hf b) &&
            (Model.signBit (toModel f hf a) != Model.signBit (toModel f hf b))))) <;>
      simp [hI, FloatLib.Numerics.IEEEStatus.clear]

theorem isSNaN_eq_false_of_isNaN (f : Format) (x : BitVec f.width)
    (h : f.isNaN x = false) : f.isSNaN x = false := by
  unfold Format.isSNaN
  simp [h]

theorem dyadicRoundingStatus_eq_clear (fmt : FloatFormat) (mode : Model.IEEERoundingMode)
    (exact : FloatLib.Numerics.Dyadic) (rounded : Model fmt)
    (hfinite : Model.isFinite rounded = true)
    (hover : Model.dyadicRoundingOverflows fmt mode exact = false)
    (hcmp : Model.cmpDyadic exact (Model.finiteDyadic rounded hfinite) = .eq) :
    Model.dyadicRoundingStatus fmt mode exact rounded = FloatLib.Numerics.IEEEStatus.clear := by
  unfold Model.dyadicRoundingStatus
  simp only [hover, Bool.false_eq_true, if_false]
  rw [dif_pos hfinite]
  have hinexact : (Model.cmpDyadic exact (Model.finiteDyadic rounded hfinite) != .eq) = false := by
    simp [hcmp]
  simp [hinexact, FloatLib.Numerics.IEEEStatus.clear]

theorem modelAdd_both_zero_eq_zero (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hza : f.isZero a = true) (hzb : f.isZero b = true) :
    Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm) =
      Model.zero (toFloatFormat f hf)
        ((toIEEEMode rm).zeroSumSign ((f.signField a).getLsbD 0) ((f.signField b).getLsbD 0)) := by
  let d1 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField a).getLsbD 0, significand := 0, exponent := 0 }
  let d2 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField b).getLsbD 0, significand := 0, exponent := 0 }
  have hd1 : Model.toDyadic? (toModel f hf a) = some d1 := by
    simpa [d1] using toDyadic?_of_isZero f hf a hza
  have hd2 : Model.toDyadic? (toModel f hf b) = some d2 := by
    simpa [d2] using toDyadic?_of_isZero f hf b hzb
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    (toIEEEMode rm) (toModel f hf a) (toModel f hf b) d1 d2 hd1 hd2
  rw [hadd]
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
  have hzero : (Model.addDyadic d1 d2).significand = 0 := by
    dsimp [d1, d2, Model.addDyadic]
    rw [FloatLib.Numerics.Dyadic.add_of_significands_eq_zero d1 d2 (by simp [d1]) (by simp [d2])]
  have hzeroBool : ((Model.addDyadic d1 d2).significand == 0) = true := by
    simp [hzero]
  rw [hzeroBool]
  simp only [if_true]
  unfold Model.zeroForExactSum
  rfl

theorem modelAdd_one_zero_left_eq_operand (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hza : f.isZero a = true) (hb : f.isFiniteNonzeroB b = true) :
    Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm) =
      toModel f hf b := by
  let d1 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField a).getLsbD 0, significand := 0, exponent := 0 }
  have hd1 : Model.toDyadic? (toModel f hf a) = some d1 := by
    simpa [d1] using toDyadic?_of_isZero f hf a hza
  obtain ⟨d2, hd2⟩ := exists_toDyadic?_of_isFiniteNonzeroB f hf b hb
  have hbzero : f.isZero b = false := isFiniteNonzeroB_not_zero f b hb
  have hd2sig : d2.significand ≠ 0 :=
    toDyadic?_significand_ne_zero_of_not_isZero f hf b d2 hd2 hbzero
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    (toIEEEMode rm) (toModel f hf a) (toModel f hf b) d1 d2 hd1 hd2
  rw [hadd]
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
  have hsum : Model.addDyadic d1 d2 = d2 := by
    dsimp [d1, Model.addDyadic]
    exact FloatLib.Numerics.Dyadic.add_eq_right_of_significand_eq_zero _ _ (by simp [d1]) hd2sig
  have hsumSig : (Model.addDyadic d1 d2).significand ≠ 0 := by
    rw [hsum]
    exact hd2sig
  have hzeroBool : ((Model.addDyadic d1 d2).significand == 0) = false := by
    simp [hsumSig]
  rw [hzeroBool]
  simp only [Bool.false_eq_true, if_false]
  rw [hsum]
  rw [Model.Internal.Directed.roundDyadic_toDyadic? (isIEEE_toFloatFormat f hf) (toIEEEMode rm) hd2]

theorem modelAdd_one_zero_right_eq_operand (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (ha : f.isFiniteNonzeroB a = true) (hzb : f.isZero b = true) :
    Model.add (toModel f hf a) (toModel f hf b) (mode := toIEEEMode rm) =
      toModel f hf a := by
  obtain ⟨d1, hd1⟩ := exists_toDyadic?_of_isFiniteNonzeroB f hf a ha
  let d2 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField b).getLsbD 0, significand := 0, exponent := 0 }
  have hd2 : Model.toDyadic? (toModel f hf b) = some d2 := by
    simpa [d2] using toDyadic?_of_isZero f hf b hzb
  have hazero : f.isZero a = false := isFiniteNonzeroB_not_zero f a ha
  have hd1sig : d1.significand ≠ 0 :=
    toDyadic?_significand_ne_zero_of_not_isZero f hf a d1 hd1 hazero
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    (toIEEEMode rm) (toModel f hf a) (toModel f hf b) d1 d2 hd1 hd2
  rw [hadd]
  unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
  have hsum : Model.addDyadic d1 d2 = d1 := by
    dsimp [d2, Model.addDyadic]
    exact FloatLib.Numerics.Dyadic.add_eq_left_of_significand_eq_zero _ _ (by simp [d2]) hd1sig
  have hsumSig : (Model.addDyadic d1 d2).significand ≠ 0 := by
    rw [hsum]
    exact hd1sig
  have hzeroBool : ((Model.addDyadic d1 d2).significand == 0) = false := by
    simp [hsumSig]
  rw [hzeroBool]
  simp only [Bool.false_eq_true, if_false]
  rw [hsum]
  rw [Model.Internal.Directed.roundDyadic_toDyadic? (isIEEE_toFloatFormat f hf) (toIEEEMode rm) hd1]

theorem isFiniteNonzeroB_eq_false_of_isZero (f : Format) (x : BitVec f.width)
    (h : f.isZero x = true) : f.isFiniteNonzeroB x = false := by
  unfold Format.isFiniteNonzeroB
  simp [h]

theorem flags_one_zero_left_clear (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hza : f.isZero a = true) (hb : f.isFiniteNonzeroB b = true)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false) :
    toIEEEStatus (FAddV5.specFlags f a b rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
  have hza_fin : f.isFiniteNonzeroB a = false := isFiniteNonzeroB_eq_false_of_isZero f a hza
  have hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false := by
    rw [hza_fin]
    rfl
  have hsna : f.isSNaN a = false := isSNaN_eq_false_of_isNaN f a han
  have hsnb : f.isSNaN b = false := isSNaN_eq_false_of_isNaN f b hbn
  have hclear : toIEEEStatus (FAddV5.specFlags f a b rm) = FloatLib.Numerics.IEEEStatus.clear := by
    unfold FAddV5.specFlags toIEEEStatus
    simp [hfin, hsna, hsnb, hai, hbi, FloatLib.Numerics.IEEEStatus.clear]
  rw [hclear]
  let d1 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField a).getLsbD 0, significand := 0, exponent := 0 }
  have hd1 : Model.toDyadic? (toModel f hf a) = some d1 := by
    simpa [d1] using toDyadic?_of_isZero f hf a hza
  obtain ⟨d2, hd2⟩ := exists_toDyadic?_of_isFiniteNonzeroB f hf b hb
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    (toIEEEMode rm) (toModel f hf a) (toModel f hf b) d1 d2 hd1 hd2
  have hstatus : (Model.add (toModel f hf a) (toModel f hf b)
      (mode := toIEEEMode rm) (status := true)).status =
      Model.dyadicRoundingStatus (toFloatFormat f hf) (toIEEEMode rm)
        (Model.addDyadic d1 d2) (Model.Internal.Directed.add (toIEEEMode rm)
          (toModel f hf a) (toModel f hf b)) := by
    unfold Model.add
    simp [Model.Internal.Status.add, hd1, hd2, Model.dyadicRoundingOutcome_status]
  rw [hstatus]
  have hbzero : f.isZero b = false := isFiniteNonzeroB_not_zero f b hb
  have hd2sig : d2.significand ≠ 0 :=
    toDyadic?_significand_ne_zero_of_not_isZero f hf b d2 hd2 hbzero
  have hsum : Model.addDyadic d1 d2 = d2 := by
    dsimp [d1, Model.addDyadic]
    exact FloatLib.Numerics.Dyadic.add_eq_right_of_significand_eq_zero _ _ (by simp [d1]) hd2sig
  have hdir : Model.Internal.Directed.add (toIEEEMode rm)
      (toModel f hf a) (toModel f hf b) = toModel f hf b := by
    have hv := Model.value_add (toModel f hf a) (toModel f hf b) (toIEEEMode rm)
    rw [modelAdd_one_zero_left_eq_operand f hf hpad a b rm hza hb] at hv
    have hval : (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).value =
        Model.Internal.Directed.add (toIEEEMode rm) (toModel f hf a) (toModel f hf b) := by
      unfold Model.add
      simp [Model.Internal.Status.add, hd1, hd2]
    rw [← hval]
    exact hv
  have hfb : Model.isFinite (toModel f hf b) = true :=
    Model.isFinite_toModel_of_finite f hf b hbn hbi
  have hfinite : Model.isFinite (Model.Internal.Directed.add (toIEEEMode rm)
      (toModel f hf a) (toModel f hf b)) = true := by
    rw [hdir]
    exact hfb
  have hover : Model.dyadicRoundingOverflows (toFloatFormat f hf) (toIEEEMode rm)
      (Model.addDyadic d1 d2) = false := by
    rw [hsum]
    exact Model.dyadicRoundingOverflows_eq_false_of_abs_toReal_le_posMaxFinite
      (toFloatFormat f hf) (toIEEEMode rm) d2
      (Model.abs_toReal_le_posMaxFinite_of_toDyadic?_some _ hd2)
  have hcmp : Model.cmpDyadic (Model.addDyadic d1 d2)
      (Model.finiteDyadic (Model.Internal.Directed.add (toIEEEMode rm)
        (toModel f hf a) (toModel f hf b)) hfinite) = .eq := by
    rw [hsum]
    have hdec : Model.toDyadic? (Model.Internal.Directed.add (toIEEEMode rm)
        (toModel f hf a) (toModel f hf b)) = some d2 := by
      rw [hdir]
      exact hd2
    have hfd : Model.finiteDyadic (Model.Internal.Directed.add (toIEEEMode rm)
        (toModel f hf a) (toModel f hf b)) hfinite = d2 :=
      Model.finiteDyadic_eq_of_toDyadic hfinite hdec
    rw [hfd]
    exact (Model.cmpDyadic_eq_iff d2 d2).mpr rfl
  exact (dyadicRoundingStatus_eq_clear (toFloatFormat f hf) (toIEEEMode rm)
    (Model.addDyadic d1 d2)
    (Model.Internal.Directed.add (toIEEEMode rm) (toModel f hf a) (toModel f hf b))
    hfinite hover hcmp).symm

theorem flags_both_zero_clear (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hza : f.isZero a = true) (hzb : f.isZero b = true)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false) :
    toIEEEStatus (FAddV5.specFlags f a b rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
  have hza_fin : f.isFiniteNonzeroB a = false := isFiniteNonzeroB_eq_false_of_isZero f a hza
  have hzb_fin : f.isFiniteNonzeroB b = false := isFiniteNonzeroB_eq_false_of_isZero f b hzb
  have hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false := by
    rw [hza_fin]
    rfl
  have hsna : f.isSNaN a = false := isSNaN_eq_false_of_isNaN f a han
  have hsnb : f.isSNaN b = false := isSNaN_eq_false_of_isNaN f b hbn
  have hclear : toIEEEStatus (FAddV5.specFlags f a b rm) = FloatLib.Numerics.IEEEStatus.clear := by
    unfold FAddV5.specFlags toIEEEStatus
    simp [hfin, hsna, hsnb, hai, hbi, FloatLib.Numerics.IEEEStatus.clear]
  rw [hclear]
  let d1 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField a).getLsbD 0, significand := 0, exponent := 0 }
  let d2 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField b).getLsbD 0, significand := 0, exponent := 0 }
  have hd1 : Model.toDyadic? (toModel f hf a) = some d1 := by
    simpa [d1] using toDyadic?_of_isZero f hf a hza
  have hd2 : Model.toDyadic? (toModel f hf b) = some d2 := by
    simpa [d2] using toDyadic?_of_isZero f hf b hzb
  have hstatus : (Model.add (toModel f hf a) (toModel f hf b)
      (mode := toIEEEMode rm) (status := true)).status =
      Model.dyadicRoundingStatus (toFloatFormat f hf) (toIEEEMode rm)
        (Model.addDyadic d1 d2) (Model.Internal.Directed.add (toIEEEMode rm)
          (toModel f hf a) (toModel f hf b)) := by
    unfold Model.add
    simp [Model.Internal.Status.add, hd1, hd2, Model.dyadicRoundingOutcome_status]
  rw [hstatus]
  have hsumzero : (Model.addDyadic d1 d2).significand = 0 := by
    dsimp [d1, d2, Model.addDyadic]
    rw [FloatLib.Numerics.Dyadic.add_of_significands_eq_zero d1 d2 (by simp [d1]) (by simp [d2])]
  have hdir : Model.Internal.Directed.add (toIEEEMode rm)
      (toModel f hf a) (toModel f hf b) =
      Model.zero (toFloatFormat f hf)
        ((toIEEEMode rm).zeroSumSign ((f.signField a).getLsbD 0) ((f.signField b).getLsbD 0)) := by
    have hv := Model.value_add (toModel f hf a) (toModel f hf b) (toIEEEMode rm)
    rw [modelAdd_both_zero_eq_zero f hf hpad a b rm hza hzb] at hv
    have hval : (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).value =
        Model.Internal.Directed.add (toIEEEMode rm) (toModel f hf a) (toModel f hf b) := by
      unfold Model.add
      simp [Model.Internal.Status.add, hd1, hd2]
    rw [← hval]
    exact hv
  have hfinite : Model.isFinite (Model.Internal.Directed.add (toIEEEMode rm)
      (toModel f hf a) (toModel f hf b)) = true := by
    rw [hdir]
    exact Model.isFinite_eq_true_of_isZero_eq_true _ (Model.isZero_zero _ _)
  have hzeroReal : (Model.addDyadic d1 d2).toReal = 0 :=
    (Model.Dyadic.toReal_eq_zero_iff _).mpr hsumzero
  have hover : Model.dyadicRoundingOverflows (toFloatFormat f hf) (toIEEEMode rm)
      (Model.addDyadic d1 d2) = false := by
    apply Model.dyadicRoundingOverflows_eq_false_of_abs_toReal_le_posMaxFinite
    rw [hzeroReal]
    simp only [abs_zero]
    exact Model.toReal_posMaxFinite_nonneg (toFloatFormat f hf)
  have hcmp : Model.cmpDyadic (Model.addDyadic d1 d2)
      (Model.finiteDyadic (Model.Internal.Directed.add (toIEEEMode rm)
        (toModel f hf a) (toModel f hf b)) hfinite) = .eq := by
    apply Model.cmpDyadic_eq_eq_of_significand_eq_zero
    · exact hsumzero
    · let z := Model.zero (toFloatFormat f hf)
        ((toIEEEMode rm).zeroSumSign ((f.signField a).getLsbD 0) ((f.signField b).getLsbD 0))
      have hdec : Model.toDyadic? (Model.Internal.Directed.add (toIEEEMode rm)
          (toModel f hf a) (toModel f hf b)) =
          some { negative := z.signBit, significand := 0, exponent := 0 } := by
        rw [hdir]
        simpa [z] using Model.toDyadic?_zero (toFloatFormat f hf)
          ((toIEEEMode rm).zeroSumSign ((f.signField a).getLsbD 0) ((f.signField b).getLsbD 0))
      have hfd := Model.finiteDyadic_eq_of_toDyadic hfinite hdec
      rw [hfd]
  exact (dyadicRoundingStatus_eq_clear (toFloatFormat f hf) (toIEEEMode rm)
    (Model.addDyadic d1 d2)
    (Model.Internal.Directed.add (toIEEEMode rm) (toModel f hf a) (toModel f hf b))
    hfinite hover hcmp).symm

theorem flags_one_zero_right_clear (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (ha : f.isFiniteNonzeroB a = true) (hzb : f.isZero b = true)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false) :
    toIEEEStatus (FAddV5.specFlags f a b rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
  have hzb_fin : f.isFiniteNonzeroB b = false := isFiniteNonzeroB_eq_false_of_isZero f b hzb
  have hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false := by
    rw [hzb_fin]
    cases f.isFiniteNonzeroB a <;> rfl
  have hsna : f.isSNaN a = false := isSNaN_eq_false_of_isNaN f a han
  have hsnb : f.isSNaN b = false := isSNaN_eq_false_of_isNaN f b hbn
  have hclear : toIEEEStatus (FAddV5.specFlags f a b rm) = FloatLib.Numerics.IEEEStatus.clear := by
    unfold FAddV5.specFlags toIEEEStatus
    simp [hfin, hsna, hsnb, hai, hbi, FloatLib.Numerics.IEEEStatus.clear]
  rw [hclear]
  obtain ⟨d1, hd1⟩ := exists_toDyadic?_of_isFiniteNonzeroB f hf a ha
  let d2 : FloatLib.Numerics.Dyadic :=
    { negative := (f.signField b).getLsbD 0, significand := 0, exponent := 0 }
  have hd2 : Model.toDyadic? (toModel f hf b) = some d2 := by
    simpa [d2] using toDyadic?_of_isZero f hf b hzb
  have hstatus : (Model.add (toModel f hf a) (toModel f hf b)
      (mode := toIEEEMode rm) (status := true)).status =
      Model.dyadicRoundingStatus (toFloatFormat f hf) (toIEEEMode rm)
        (Model.addDyadic d1 d2) (Model.Internal.Directed.add (toIEEEMode rm)
          (toModel f hf a) (toModel f hf b)) := by
    unfold Model.add
    simp [Model.Internal.Status.add, hd1, hd2, Model.dyadicRoundingOutcome_status]
  rw [hstatus]
  have hazero : f.isZero a = false := isFiniteNonzeroB_not_zero f a ha
  have hd1sig : d1.significand ≠ 0 :=
    toDyadic?_significand_ne_zero_of_not_isZero f hf a d1 hd1 hazero
  have hsum : Model.addDyadic d1 d2 = d1 := by
    dsimp [d2, Model.addDyadic]
    exact FloatLib.Numerics.Dyadic.add_eq_left_of_significand_eq_zero _ _ (by simp [d2]) hd1sig
  have hdir : Model.Internal.Directed.add (toIEEEMode rm)
      (toModel f hf a) (toModel f hf b) = toModel f hf a := by
    have hv := Model.value_add (toModel f hf a) (toModel f hf b) (toIEEEMode rm)
    rw [modelAdd_one_zero_right_eq_operand f hf hpad a b rm ha hzb] at hv
    have hval : (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).value =
        Model.Internal.Directed.add (toIEEEMode rm) (toModel f hf a) (toModel f hf b) := by
      unfold Model.add
      simp [Model.Internal.Status.add, hd1, hd2]
    rw [← hval]
    exact hv
  have hfa : Model.isFinite (toModel f hf a) = true :=
    Model.isFinite_toModel_of_finite f hf a han hai
  have hfinite : Model.isFinite (Model.Internal.Directed.add (toIEEEMode rm)
      (toModel f hf a) (toModel f hf b)) = true := by
    rw [hdir]
    exact hfa
  have hover : Model.dyadicRoundingOverflows (toFloatFormat f hf) (toIEEEMode rm)
      (Model.addDyadic d1 d2) = false := by
    rw [hsum]
    exact Model.dyadicRoundingOverflows_eq_false_of_abs_toReal_le_posMaxFinite
      (toFloatFormat f hf) (toIEEEMode rm) d1
      (Model.abs_toReal_le_posMaxFinite_of_toDyadic?_some _ hd1)
  have hcmp : Model.cmpDyadic (Model.addDyadic d1 d2)
      (Model.finiteDyadic (Model.Internal.Directed.add (toIEEEMode rm)
        (toModel f hf a) (toModel f hf b)) hfinite) = .eq := by
    rw [hsum]
    have hdec : Model.toDyadic? (Model.Internal.Directed.add (toIEEEMode rm)
        (toModel f hf a) (toModel f hf b)) = some d1 := by
      rw [hdir]
      exact hd1
    have hfd : Model.finiteDyadic (Model.Internal.Directed.add (toIEEEMode rm)
        (toModel f hf a) (toModel f hf b)) hfinite = d1 :=
      Model.finiteDyadic_eq_of_toDyadic hfinite hdec
    rw [hfd]
    exact (Model.cmpDyadic_eq_iff d1 d1).mpr rfl
  exact (dyadicRoundingStatus_eq_clear (toFloatFormat f hf) (toIEEEMode rm)
    (Model.addDyadic d1 d2)
    (Model.Internal.Directed.add (toIEEEMode rm) (toModel f hf a) (toModel f hf b))
    hfinite hover hcmp).symm

theorem flags_finite_zero (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false)
    (h : f.isZero a = true ∨ f.isZero b = true) :
    toIEEEStatus (FAddV5.specFlags f a b rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
  rcases h with hza | hzb
  · by_cases hzb : f.isZero b = true
    · exact flags_both_zero_clear f hf hpad a b rm hza hzb han hbn hai hbi
    · have hzb' : f.isZero b = false := by
        cases hb : f.isZero b <;> simp_all
      have hb : f.isFiniteNonzeroB b = true := by
        unfold Format.isFiniteNonzeroB
        simp [hbn, hbi, hzb']
      exact flags_one_zero_left_clear f hf hpad a b rm hza hb han hbn hai hbi
  · by_cases hza : f.isZero a = true
    · exact flags_both_zero_clear f hf hpad a b rm hza hzb han hbn hai hbi
    · have hza' : f.isZero a = false := by
        cases ha : f.isZero a <;> simp_all
      have ha : f.isFiniteNonzeroB a = true := by
        unfold Format.isFiniteNonzeroB
        simp [han, hai, hza']
      exact flags_one_zero_right_clear f hf hpad a b rm ha hzb han hbn hai hbi

theorem pow_two_sub_one_mod_two (n : Nat) (h : 1 ≤ n) : (2 ^ n - 1) % 2 = 1 := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Nat.pow_succ']
  have hk : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have hrewrite : 2 * 2 ^ (n - 1) - 1 = 1 + 2 * (2 ^ (n - 1) - 1) := by omega
  rw [hpow, hrewrite, Nat.add_mul_mod_self_left]

theorem maxFiniteMantissaOdd_toFloatFormat (f : Format) (hf : f.Valid) :
    Model.maxFiniteMantissaOdd (toFloatFormat f hf) = true := by
  unfold Model.maxFiniteMantissaOdd Model.maxFiniteDyadic
  rw [fracWidth_toFloatFormat, maxFiniteFracField_toFloatFormat, Model.pow2_eq_two_pow]
  have hm : 1 ≤ f.mBits := hf.2
  have hsig : 2 ^ f.mBits + (2 ^ f.mBits - 1) = 2 ^ (f.mBits + 1) - 1 := by
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ f.mBits := Nat.one_le_two_pow
    omega
  rw [hsig]
  have hodd := pow_two_sub_one_mod_two (f.mBits + 1) (by omega)
  simp [hodd]

theorem dyadicNearestEvenOverflows_iff (f : Format) (hf : f.Valid)
    (d : FloatLib.Numerics.Dyadic) :
    Model.dyadicNearestEvenOverflows (toFloatFormat f hf) d = true ↔
      (Model.overflowMidpoint (toFloatFormat f hf)).toReal < |d.toReal| ∨
        (|d.toReal| = (Model.overflowMidpoint (toFloatFormat f hf)).toReal ∧
          (Model.maxFiniteDyadic (toFloatFormat f hf)).significand % 2 = 1) := by
  have hodd := maxFiniteMantissaOdd_toFloatFormat f hf
  have hpar : (Model.maxFiniteDyadic (toFloatFormat f hf)).significand % 2 = 1 := by
    simpa [Model.maxFiniteMantissaOdd] using hodd
  unfold Model.dyadicNearestEvenOverflows
  let a : FloatLib.Numerics.Dyadic :=
    { negative := false, significand := d.significand, exponent := d.exponent }
  let m := Model.overflowMidpoint (toFloatFormat f hf)
  have ha : a.toReal = |d.toReal| := Model.Dyadic.toReal_magnitude d
  change (match Model.cmpDyadic a m with
    | .gt => true
    | .eq => Model.maxFiniteMantissaOdd (toFloatFormat f hf)
    | .lt => false) = true ↔
    m.toReal < |d.toReal| ∨
      (|d.toReal| = m.toReal ∧
        (Model.maxFiniteDyadic (toFloatFormat f hf)).significand % 2 = 1)
  cases h : Model.cmpDyadic a m with
  | gt =>
      have hgt : m.toReal < a.toReal := (Model.cmpDyadic_gt_iff a m).mp h
      rw [ha] at hgt
      simp [hgt]
  | eq =>
      have heq : a.toReal = m.toReal := (Model.cmpDyadic_eq_iff a m).mp h
      rw [ha] at heq
      simp [hodd, heq, hpar]
  | lt =>
      have hlt : a.toReal < m.toReal := (Model.cmpDyadic_lt_iff a m).mp h
      rw [ha] at hlt
      have hnot : ¬ (m.toReal < |d.toReal|) := not_lt.mpr hlt.le
      have hne : |d.toReal| ≠ m.toReal := ne_of_lt hlt
      simp [hnot, hne]

theorem dyadicNearestAwayOverflows_iff (f : Format) (hf : f.Valid)
    (d : FloatLib.Numerics.Dyadic) :
    Model.dyadicNearestAwayOverflows (toFloatFormat f hf) d = true ↔
      (Model.overflowMidpoint (toFloatFormat f hf)).toReal ≤ |d.toReal| := by
  unfold Model.dyadicNearestAwayOverflows
  let a : FloatLib.Numerics.Dyadic :=
    { negative := false, significand := d.significand, exponent := d.exponent }
  let m := Model.overflowMidpoint (toFloatFormat f hf)
  have ha : a.toReal = |d.toReal| := Model.Dyadic.toReal_magnitude d
  change (Model.cmpDyadic a m != Ordering.lt) = true ↔ m.toReal ≤ |d.toReal|
  cases h : Model.cmpDyadic a m with
  | gt =>
      have hgt : m.toReal < a.toReal := (Model.cmpDyadic_gt_iff a m).mp h
      rw [ha] at hgt
      simp [hgt.le]
  | eq =>
      have heq : a.toReal = m.toReal := (Model.cmpDyadic_eq_iff a m).mp h
      rw [ha] at heq
      simp [heq]
  | lt =>
      have hlt : a.toReal < m.toReal := (Model.cmpDyadic_lt_iff a m).mp h
      rw [ha] at hlt
      have hnot : ¬ (m.toReal ≤ |d.toReal|) := not_le.mpr hlt
      simp [hnot]

theorem dyadicTruncationOverflows_iff (f : Format) (hf : f.Valid)
    (d : FloatLib.Numerics.Dyadic) :
    Model.dyadicTruncationOverflows (toFloatFormat f hf) d = true ↔
      (Model.overflowLimit (toFloatFormat f hf)).toReal ≤ |d.toReal| := by
  unfold Model.dyadicTruncationOverflows
  let a : FloatLib.Numerics.Dyadic :=
    { negative := false, significand := d.significand, exponent := d.exponent }
  let l := Model.overflowLimit (toFloatFormat f hf)
  have ha : a.toReal = |d.toReal| := Model.Dyadic.toReal_magnitude d
  change (Model.cmpDyadic a l != Ordering.lt) = true ↔ l.toReal ≤ |d.toReal|
  cases h : Model.cmpDyadic a l with
  | gt =>
      have hgt : l.toReal < a.toReal := (Model.cmpDyadic_gt_iff a l).mp h
      rw [ha] at hgt
      simp [hgt.le]
  | eq =>
      have heq : a.toReal = l.toReal := (Model.cmpDyadic_eq_iff a l).mp h
      rw [ha] at heq
      simp [heq]
  | lt =>
      have hlt : a.toReal < l.toReal := (Model.cmpDyadic_lt_iff a l).mp h
      rw [ha] at hlt
      have hnot : ¬ (l.toReal ≤ |d.toReal|) := not_le.mpr hlt
      simp [hnot]

theorem dyadicMagnitudeOverflows_iff (f : Format) (hf : f.Valid)
    (d : FloatLib.Numerics.Dyadic) :
    Model.dyadicMagnitudeOverflows (toFloatFormat f hf) d = true ↔
      (Model.maxFiniteDyadic (toFloatFormat f hf)).toReal < |d.toReal| := by
  unfold Model.dyadicMagnitudeOverflows
  let a : FloatLib.Numerics.Dyadic :=
    { negative := false, significand := d.significand, exponent := d.exponent }
  let M := Model.maxFiniteDyadic (toFloatFormat f hf)
  have ha : a.toReal = |d.toReal| := Model.Dyadic.toReal_magnitude d
  change (Model.cmpDyadic a M == Ordering.gt) = true ↔ M.toReal < |d.toReal|
  have h := (Model.cmpDyadic_gt_iff a M)
  constructor
  · intro hb
    have hc : Model.cmpDyadic a M = Ordering.gt := by
      simpa using hb
    have hgt : M.toReal < a.toReal := h.mp hc
    rw [ha] at hgt
    exact hgt
  · intro hgt
    have hc : Model.cmpDyadic a M = Ordering.gt := h.mpr (by rw [ha]; exact hgt)
    simp [hc]

theorem dyadicRoundingOverflows_iff_overflows (f : Format) (hf : f.Valid)
    (d : FloatLib.Numerics.Dyadic) (mode : Model.IEEERoundingMode) :
    Model.dyadicRoundingOverflows (toFloatFormat f hf) mode d = true ↔
      Model.AlgebraicRounding.Overflows (toFloatFormat f hf)
        (mode.magnitudeRounding d.negative) |d.toReal| := by
  cases mode <;> cases hd : d.negative <;>
    simp [hd, Model.dyadicRoundingOverflows, Model.AlgebraicRounding.Overflows,
      Model.IEEERoundingMode.magnitudeRounding,
      Model.Dyadic.toReal_maxFiniteDyadic (toFloatFormat f hf),
      dyadicNearestEvenOverflows_iff, dyadicNearestAwayOverflows_iff,
      dyadicTruncationOverflows_iff, dyadicMagnitudeOverflows_iff]

theorem maxNormalExponent_sub_fracWidth_toFloatFormat (f : Format) (hf : f.Valid) :
    (toFloatFormat f hf).maxNormalExponent - Int.ofNat (toFloatFormat f hf).fracWidth =
      (toFloatFormat f hf).minSubnormalExponent + Int.ofNat (2 ^ f.eBits - 3) := by
  rw [minSubnormalExponent_toFloatFormat, fracWidth_toFloatFormat]
  unfold FloatFormat.maxNormalExponent
  rw [maxFiniteExpField_toFloatFormat, exponentBias_toFloatFormat]
  unfold Format.eMin
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  have hsub : (2 ^ f.eBits - 3 : ℕ) = (2 ^ f.eBits - 2) - 1 := by omega
  have hsub' : Int.ofNat (2 ^ f.eBits - 3) = Int.ofNat (2 ^ f.eBits - 2) - 1 := by
    rw [hsub]
    exact Int.ofNat_sub (by omega : 1 ≤ 2 ^ f.eBits - 2)
  push_cast
  simp only [Int.ofNat_eq_natCast]
  omega

theorem maxFiniteDyadic_toReal_minSub (f : Format) (hf : f.Valid) :
    (Model.maxFiniteDyadic (toFloatFormat f hf)).toReal =
      (((2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) : ℕ) : ℝ) *
        (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
  unfold Model.maxFiniteDyadic
  rw [fracWidth_toFloatFormat, maxFiniteFracField_toFloatFormat, Model.pow2_eq_two_pow]
  rw [FloatLib.Numerics.Dyadic.toReal_mk_false]
  have hsig : 2 ^ f.mBits + (2 ^ f.mBits - 1) = 2 ^ (f.mBits + 1) - 1 := by
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ f.mBits := Nat.one_le_two_pow
    omega
  rw [hsig]
  have hexp : (toFloatFormat f hf).maxNormalExponent -
      Int.ofNat (toFloatFormat f hf).fracWidth =
      (toFloatFormat f hf).minSubnormalExponent + Int.ofNat (2 ^ f.eBits - 3) :=
    maxNormalExponent_sub_fracWidth_toFloatFormat f hf
  have hexp' : (toFloatFormat f hf).maxNormalExponent - Int.ofNat f.mBits =
      (toFloatFormat f hf).minSubnormalExponent + Int.ofNat (2 ^ f.eBits - 3) := by
    simpa [fracWidth_toFloatFormat] using hexp
  rw [hexp', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hcast : ((2 ^ (f.mBits + 1) - 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (Int.ofNat (2 ^ f.eBits - 3)) =
      (((2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) : ℕ) : ℝ) := by
    push_cast
    simp only [Int.ofNat_eq_natCast]
    rw [zpow_natCast]
  rw [← hcast]
  ring

theorem overflowLimit_toReal_minSub (f : Format) (hf : f.Valid) :
    (Model.overflowLimit (toFloatFormat f hf)).toReal =
      ((2 ^ (f.mBits + 2 ^ f.eBits - 2) : ℕ) : ℝ) *
        (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
  unfold Model.overflowLimit Model.maxFiniteDyadic
  rw [fracWidth_toFloatFormat, maxFiniteFracField_toFloatFormat, Model.pow2_eq_two_pow]
  rw [FloatLib.Numerics.Dyadic.toReal_mk_false]
  have hsig : 2 ^ f.mBits + (2 ^ f.mBits - 1) + 1 = 2 ^ (f.mBits + 1) := by
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ f.mBits := Nat.one_le_two_pow
    omega
  rw [hsig]
  have hexp : (toFloatFormat f hf).maxNormalExponent - Int.ofNat f.mBits =
      (toFloatFormat f hf).minSubnormalExponent + Int.ofNat (2 ^ f.eBits - 3) := by
    simpa [fracWidth_toFloatFormat] using maxNormalExponent_sub_fracWidth_toFloatFormat f hf
  rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hcast : ((2 ^ (f.mBits + 1) : ℕ) : ℝ) *
      (2 : ℝ) ^ (Int.ofNat (2 ^ f.eBits - 3)) =
      ((2 ^ (f.mBits + 2 ^ f.eBits - 2) : ℕ) : ℝ) := by
    push_cast
    simp only [Int.ofNat_eq_natCast]
    rw [zpow_natCast, ← pow_add]
    congr 1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have hbits : 2 ≤ f.eBits := hf.1
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    omega
  rw [← hcast]
  ring

theorem overflowMidpoint_toReal_minSub (f : Format) (hf : f.Valid) :
    (Model.overflowMidpoint (toFloatFormat f hf)).toReal =
      (((2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) : ℕ) : ℝ) *
        (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
  unfold Model.overflowMidpoint Model.maxFiniteDyadic
  rw [fracWidth_toFloatFormat, maxFiniteFracField_toFloatFormat, Model.pow2_eq_two_pow]
  rw [FloatLib.Numerics.Dyadic.toReal_mk_false]
  have hsig : 2 * (2 ^ f.mBits + (2 ^ f.mBits - 1)) + 1 = 2 ^ (f.mBits + 2) - 1 := by
    rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ f.mBits := Nat.one_le_two_pow
    omega
  rw [hsig]
  have hbase : (toFloatFormat f hf).maxNormalExponent - Int.ofNat f.mBits =
      (toFloatFormat f hf).minSubnormalExponent + Int.ofNat (2 ^ f.eBits - 3) := by
    simpa [fracWidth_toFloatFormat] using maxNormalExponent_sub_fracWidth_toFloatFormat f hf
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have hbits : 2 ≤ f.eBits := hf.1
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  have h4 : (2 ^ f.eBits - 4 : ℕ) = (2 ^ f.eBits - 3) - 1 := by omega
  have h4' : Int.ofNat (2 ^ f.eBits - 4) = Int.ofNat (2 ^ f.eBits - 3) - 1 := by
    rw [h4]
    exact Int.ofNat_sub (by omega : 1 ≤ 2 ^ f.eBits - 3)
  have hexp : (toFloatFormat f hf).maxNormalExponent - Int.ofNat f.mBits - 1 =
      (toFloatFormat f hf).minSubnormalExponent + Int.ofNat (2 ^ f.eBits - 4) := by
    rw [h4']
    omega
  rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hcast : ((2 ^ (f.mBits + 2) - 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (Int.ofNat (2 ^ f.eBits - 4)) =
      (((2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) : ℕ) : ℝ) := by
    push_cast
    simp only [Int.ofNat_eq_natCast]
    rw [zpow_natCast]
  rw [← hcast]
  ring

theorem roundExp_RTZ_gt_iff (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    FAddV3.roundExp f V sign .RTZ > 2 ^ f.eBits - 2 ↔
      (2 ^ (f.mBits + 2 ^ f.eBits - 2) : Nat) ≤ V := by
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  have hmaxge : 2 ^ f.eBits - 2 ≤ 2 ^ f.eBits := by omega
  by_cases hV0 : V = 0
  · subst V
    simp [FAddV3.roundExp]
  by_cases hVlt : V < 2 ^ f.mBits
  · have hround : FAddV3.roundExp f V sign .RTZ = 0 := by
      simp [FAddV3.roundExp, hV0, hVlt]
    rw [hround]
    have hlim : 2 ^ (f.mBits + 2 ^ f.eBits - 2) > V := by
      have hpowm : 2 ^ f.mBits ≤ 2 ^ (f.mBits + 2 ^ f.eBits - 2) := by
        apply Nat.pow_le_pow_right (by decide)
        omega
      omega
    constructor
    · intro h; omega
    · intro h; omega
  · have hVge : 2 ^ f.mBits ≤ V := by omega
    have hround : FAddV3.roundExp f V sign .RTZ = Nat.log2 V - f.mBits + 1 := by
      dsimp [FAddV3.roundExp]
      rw [if_neg hV0, if_neg (not_lt.mpr hVge)]
      let u := Nat.log2 V - f.mBits
      let q := V / 2 ^ u
      let r := V % 2 ^ u
      have hq : q < 2 ^ (f.mBits + 1) := by
        dsimp [q, u]
        exact (log2_sub_div_bounds V f.mBits hVge).2
      have hinc : FAddV3.roundIncrement .RTZ sign q r u = 0 := by
        simp [FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      have hq' : q + FAddV3.roundIncrement .RTZ sign q r u ≠ 2 ^ (f.mBits + 1) := by
        rw [hinc]
        simp
        omega
      change u + 1 + (if q + FAddV3.roundIncrement .RTZ sign q r u = 2 ^ (f.mBits + 1) then 1 else 0) =
        u + 1
      rw [if_neg hq']
    rw [hround]
    have hlog : Nat.log2 V - f.mBits + 1 > 2 ^ f.eBits - 2 ↔
        f.mBits + (2 ^ f.eBits - 2) ≤ Nat.log2 V := by
      have hlogm : f.mBits ≤ Nat.log2 V := (Nat.le_log2 (by omega)).mpr hVge
      omega
    rw [hlog]
    constructor
    · intro h
      have hpowle : 2 ^ (f.mBits + (2 ^ f.eBits - 2)) ≤ V :=
        (Nat.le_log2 (by omega)).mp h
      simpa [Nat.add_sub_assoc (by omega : 2 ≤ 2 ^ f.eBits)] using hpowle
    · intro h
      have hlogh : f.mBits + (2 ^ f.eBits - 2) ≤ Nat.log2 V := by
        apply (Nat.le_log2 (by omega)).mpr
        simpa [Nat.add_sub_assoc (by omega : 2 ≤ 2 ^ f.eBits)] using h
      exact hlogh

theorem midUnits_eq (f : Format) (hf : f.Valid) :
    (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) =
      (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) + 2 ^ (2 ^ f.eBits - 4) := by
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  have hA : 2 ^ (f.mBits + 2) - 1 = 2 * (2 ^ (f.mBits + 1) - 1) + 1 := by
    rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
    omega
  have hB : 2 ^ (2 ^ f.eBits - 3) = 2 * 2 ^ (2 ^ f.eBits - 4) := by
    rw [show 2 ^ f.eBits - 3 = (2 ^ f.eBits - 4) + 1 by omega, Nat.pow_succ]
    ring
  rw [hA, hB]
  ring

theorem midUnits_bounds (f : Format) (hf : f.Valid) :
    2 ^ (f.mBits + (2 ^ f.eBits - 3)) <
        (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) ∧
      (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) <
        2 ^ (f.mBits + (2 ^ f.eBits - 3) + 1) := by
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  let t := 2 ^ f.eBits - 3
  let H := 2 ^ (t - 1)
  have ht : t = (t - 1) + 1 := by omega
  have hP : 2 ^ t = 2 * H := by
    dsimp [H]
    conv_lhs => rw [ht]
    rw [Nat.pow_succ]
    ring
  have hmid : (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) =
      (2 ^ (f.mBits + 2) - 1) * H := by
    congr 1
  have hlow : 2 ^ (f.mBits + t) = 2 ^ (f.mBits + 1) * H := by
    dsimp [t]
    rw [Nat.pow_add, hP]
    ring
  have hhigh : 2 ^ (f.mBits + t + 1) = 2 ^ (f.mBits + 2) * H := by
    dsimp [t]
    rw [show f.mBits + (2 ^ f.eBits - 3) + 1 =
      (f.mBits + 1) + (2 ^ f.eBits - 3) by omega, Nat.pow_add, hP]
    ring
  have hHpos : 0 < H := Nat.two_pow_pos _
  rw [hmid, hlow, hhigh]
  constructor
  · have hlt : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 2) - 1 := by
      rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
      omega
    exact Nat.mul_lt_mul_of_pos_right hlt hHpos
  · have hlt : 2 ^ (f.mBits + 2) - 1 < 2 ^ (f.mBits + 2) := by
      have hpos : 1 ≤ 2 ^ (f.mBits + 2) := Nat.one_le_two_pow
      omega
    exact Nat.mul_lt_mul_of_pos_right hlt hHpos

theorem midUnits_le_iff (f : Format) (hf : f.Valid) (V q r t : Nat)
    (ht : t = 2 ^ f.eBits - 3)
    (hV : V = q * 2 ^ t + r) (hr : r < 2 ^ t) (hq : q < 2 ^ (f.mBits + 1)) :
    (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) ≤ V ↔
      q = 2 ^ (f.mBits + 1) - 1 ∧ 2 ^ (t - 1) ≤ r := by
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  have htpos : 1 ≤ t := by omega
  set P := 2 ^ t
  set H := 2 ^ (t - 1)
  set allones := 2 ^ (f.mBits + 1) - 1
  have hP : P = 2 * H := by
    dsimp [P, H]
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [Nat.pow_succ]
    ring
  have hmid : (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) = allones * P + H := by
    subst t
    dsimp [allones, P, H]
    rw [midUnits_eq f hf]
    congr 1
  have hHpos : 0 < H := Nat.two_pow_pos _
  by_cases hqeq : q = allones
  · subst q
    rw [hmid, hV]
    constructor
    · intro h
      have hle : H ≤ r := Nat.add_le_add_iff_left.mp h
      exact ⟨rfl, hle⟩
    · intro h
      have hle : H ≤ r := h.2
      exact Nat.add_le_add_iff_left.mpr hle
  · have hqlt : q < allones := by
      dsimp [allones] at hqeq ⊢
      omega
    have hVlt : V < allones * P := by
      have hq1 : q + 1 ≤ allones := by omega
      have hqP : q * P + P = (q + 1) * P := by ring
      have hstep : q * P + P ≤ allones * P := by
        rw [hqP]
        exact Nat.mul_le_mul_right P hq1
      have hlt : q * P + r < q * P + P := by omega
      rw [hV]
      exact lt_of_lt_of_le hlt hstep
    have hmidgt : allones * P < allones * P + H := Nat.lt_add_of_pos_right hHpos
    have hnot : ¬ (allones * P + H ≤ V) := by omega
    rw [hmid]
    constructor
    · intro h; exact absurd h hnot
    · intro h; exact absurd h.1 hqeq

theorem roundIncrement_le_one (rm : RoundingMode) (sign : Bool) (q r u : Nat) :
    FAddV3.roundIncrement rm sign q r u ≤ 1 := by
  unfold FAddV3.roundIncrement
  split <;> omega

theorem RNE_carry_iff (f : Format) (sign : Bool) (q r u : Nat)
    (hq : q < 2 ^ (f.mBits + 1)) (hu : 1 ≤ u) :
    q + FAddV3.roundIncrement .RNE sign q r u = 2 ^ (f.mBits + 1) ↔
      q = 2 ^ (f.mBits + 1) - 1 ∧ 2 ^ (u - 1) ≤ r := by
  have hodd : (2 ^ (f.mBits + 1) - 1) % 2 = 1 :=
    pow_two_sub_one_mod_two (f.mBits + 1) (by omega)
  by_cases hqeq : q = 2 ^ (f.mBits + 1) - 1
  · subst q
    have hbool : FAddV3.roundIncrementBool .RNE sign (2 ^ (f.mBits + 1) - 1) r u =
        decide (2 ^ (u - 1) ≤ r) := by
      unfold FAddV3.roundIncrementBool
      simp [hodd, Nat.le_iff_lt_or_eq, eq_comm]
    have hinc : FAddV3.roundIncrement .RNE sign (2 ^ (f.mBits + 1) - 1) r u =
        if 2 ^ (u - 1) ≤ r then 1 else 0 := by
      unfold FAddV3.roundIncrement
      rw [hbool]
      by_cases hr : 2 ^ (u - 1) ≤ r <;> simp [hr]
    rw [hinc]
    have hall : 2 ^ (f.mBits + 1) - 1 + 1 = 2 ^ (f.mBits + 1) := by
      have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
      omega
    by_cases hr : 2 ^ (u - 1) ≤ r
    · simp [hr, hall]
    · have hne : 2 ^ (f.mBits + 1) - 1 ≠ 2 ^ (f.mBits + 1) := by
        have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
        omega
      simp [hr, hne]
  · have hqlt : q < 2 ^ (f.mBits + 1) - 1 := by omega
    have hinc := roundIncrement_le_one .RNE sign q r u
    constructor
    · intro h
      have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
      omega
    · intro h; exact absurd h.1 hqeq

theorem RNA_carry_iff (f : Format) (sign : Bool) (q r u : Nat)
    (hq : q < 2 ^ (f.mBits + 1)) (hu : 1 ≤ u) :
    q + FAddV3.roundIncrement .RNA sign q r u = 2 ^ (f.mBits + 1) ↔
      q = 2 ^ (f.mBits + 1) - 1 ∧ 2 ^ (u - 1) ≤ r := by
  by_cases hqeq : q = 2 ^ (f.mBits + 1) - 1
  · subst q
    have hinc : FAddV3.roundIncrement .RNA sign (2 ^ (f.mBits + 1) - 1) r u =
        if 2 ^ (u - 1) ≤ r then 1 else 0 := by
      unfold FAddV3.roundIncrement FAddV3.roundIncrementBool
      by_cases hr : 2 ^ (u - 1) ≤ r <;> simp [hr]
    rw [hinc]
    have hall : 2 ^ (f.mBits + 1) - 1 + 1 = 2 ^ (f.mBits + 1) := by
      have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
      omega
    by_cases hr : 2 ^ (u - 1) ≤ r
    · simp [hr, hall]
    · have hne : 2 ^ (f.mBits + 1) - 1 ≠ 2 ^ (f.mBits + 1) := by
        have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
        omega
      simp [hr, hne]
  · have hqlt : q < 2 ^ (f.mBits + 1) - 1 := by omega
    have hinc := roundIncrement_le_one .RNA sign q r u
    constructor
    · intro h
      have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
      omega
    · intro h; exact absurd h.1 hqeq

theorem roundExp_eq_of_ge' (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool)
    (rm : RoundingMode) (u q r : Nat)
    (hu : u = Nat.log2 V - f.mBits)
    (hq : q = V / 2 ^ u) (hr : r = V % 2 ^ u)
    (hVge : 2 ^ f.mBits ≤ V) :
    FAddV3.roundExp f V sign rm =
      u + 1 + (if q + FAddV3.roundIncrement rm sign q r u = 2 ^ (f.mBits + 1)
        then 1 else 0) := by
  have hV0 : V ≠ 0 := by
    have hpos := Nat.two_pow_pos f.mBits
    omega
  subst u
  subst q
  subst r
  simp [FAddV3.roundExp, hV0, not_lt.mpr hVge]

theorem roundExp_RNE_gt_iff (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    FAddV3.roundExp f V sign .RNE > 2 ^ f.eBits - 2 ↔
      (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) ≤ V := by
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  set t : Nat := 2 ^ f.eBits - 3
  have ht_eq : t = 2 ^ f.eBits - 3 := rfl
  have ht1 : 1 ≤ t := by omega
  have hmax : 2 ^ f.eBits - 2 = t + 1 := by omega
  set mid : Nat := (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4)
  have hbounds : 2 ^ (f.mBits + t) < mid ∧ mid < 2 ^ (f.mBits + t + 1) := by
    have h := midUnits_bounds f hf
    simpa [mid, t] using h
  by_cases hVlt : V < 2 ^ f.mBits
  · have hround : FAddV3.roundExp f V sign .RNE = 0 := by
      by_cases hV0 : V = 0 <;> simp [FAddV3.roundExp, hVlt, hV0]
    have hVltMid : V < mid := by
      have hle : 2 ^ f.mBits ≤ 2 ^ (f.mBits + t) := by
        apply Nat.pow_le_pow_right (by decide)
        omega
      exact lt_of_lt_of_le hVlt (le_trans hle hbounds.1.le)
    rw [hround, hmax, ← hmax]
    constructor
    · intro h; omega
    · intro h; omega
  · have hVge : 2 ^ f.mBits ≤ V := by omega
    set u := Nat.log2 V - f.mBits
    set q := V / 2 ^ u
    set r := V % 2 ^ u
    have hu_eq : u = Nat.log2 V - f.mBits := rfl
    have hq_eq : q = V / 2 ^ u := rfl
    have hr_eq : r = V % 2 ^ u := rfl
    have hformula := roundExp_eq_of_ge' f hf V sign .RNE u q r hu_eq hq_eq hr_eq hVge
    have hqge : 2 ^ f.mBits ≤ q := by
      dsimp [q, u]
      exact (log2_sub_div_bounds V f.mBits hVge).1
    have hq : q < 2 ^ (f.mBits + 1) := by
      dsimp [q, u]
      exact (log2_sub_div_bounds V f.mBits hVge).2
    have hr : r < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hV : V = q * 2 ^ u + r := by
      rw [hq_eq, hr_eq]
      exact (Nat.div_add_mod' V (2 ^ u)).symm
    have hVlow : 2 ^ (f.mBits + u) ≤ V := by
      rw [Nat.pow_add]
      have h1 : 2 ^ f.mBits * 2 ^ u ≤ q * 2 ^ u := Nat.mul_le_mul_right (2 ^ u) hqge
      rw [hV]
      exact le_trans h1 (Nat.le_add_right _ _)
    have hVhigh : V < 2 ^ (f.mBits + u + 1) := by
      rw [show f.mBits + u + 1 = (f.mBits + 1) + u by omega, Nat.pow_add]
      have h1 : q * 2 ^ u + r < (q + 1) * 2 ^ u := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left hr (q * 2 ^ u)
      have h2 : (q + 1) * 2 ^ u ≤ 2 ^ (f.mBits + 1) * 2 ^ u :=
        Nat.mul_le_mul_right (2 ^ u) (by omega)
      rw [hV]
      exact lt_of_lt_of_le h1 h2
    rcases lt_trichotomy u t with hult | hueq | htu
    · have hVltLow : V < 2 ^ (f.mBits + t) := by
        have hle : f.mBits + u + 1 ≤ f.mBits + t := by omega
        exact lt_of_lt_of_le hVhigh (Nat.pow_le_pow_right (by decide) hle)
      have hVltMid : V < mid := lt_of_lt_of_le hVltLow hbounds.1.le
      have hround_le : FAddV3.roundExp f V sign .RNE ≤ 2 ^ f.eBits - 2 := by
        rw [hformula, hmax]
        by_cases hc : q + FAddV3.roundIncrement .RNE sign q r u = 2 ^ (f.mBits + 1)
        · simp [hc]; omega
        · simp [hc]; omega
      constructor
      · intro h; omega
      · intro h; omega
    · have hVt : V = q * 2 ^ t + r := by simpa [hueq] using hV
      have hrt : r < 2 ^ t := by simpa [hueq] using hr
      have hmidiff := midUnits_le_iff f hf V q r t ht_eq hVt hrt hq
      have hcarry := RNE_carry_iff f sign q r t hq ht1
      have hformula' := hformula
      rw [hueq] at hformula'
      have hmidiff' : mid ≤ V ↔ q = 2 ^ (f.mBits + 1) - 1 ∧ 2 ^ (t - 1) ≤ r := by
        simpa [mid] using hmidiff
      rw [hformula', hmax]
      constructor
      · intro h
        have hI : q + FAddV3.roundIncrement .RNE sign q r t = 2 ^ (f.mBits + 1) := by
          by_contra hc
          simp [hc] at h
        have hcond := hcarry.mp hI
        exact hmidiff'.mpr hcond
      · intro h
        have hcond := hmidiff'.mp h
        have hI := hcarry.mpr hcond
        simp [hI]
    · have hVgeHigh : 2 ^ (f.mBits + t + 1) ≤ V := by
        have hle : f.mBits + t + 1 ≤ f.mBits + u := by omega
        exact le_trans (Nat.pow_le_pow_right (by decide) hle) hVlow
      have hVgtMid : mid < V := lt_of_lt_of_le hbounds.2 hVgeHigh
      have hround_gt : FAddV3.roundExp f V sign .RNE > 2 ^ f.eBits - 2 := by
        rw [hformula, hmax]
        have hcarry : 0 ≤ (if q + FAddV3.roundIncrement .RNE sign q r u = 2 ^ (f.mBits + 1)
            then 1 else 0) := by split <;> omega
        omega
      constructor
      · intro h; exact hVgtMid.le
      · intro h; exact hround_gt

theorem roundExp_RNA_gt_iff (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    FAddV3.roundExp f V sign .RNA > 2 ^ f.eBits - 2 ↔
      (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) ≤ V := by
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  set t : Nat := 2 ^ f.eBits - 3
  have ht_eq : t = 2 ^ f.eBits - 3 := rfl
  have ht1 : 1 ≤ t := by omega
  have hmax : 2 ^ f.eBits - 2 = t + 1 := by omega
  set mid : Nat := (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4)
  have hbounds : 2 ^ (f.mBits + t) < mid ∧ mid < 2 ^ (f.mBits + t + 1) := by
    have h := midUnits_bounds f hf
    simpa [mid, t] using h
  by_cases hVlt : V < 2 ^ f.mBits
  · have hround : FAddV3.roundExp f V sign .RNA = 0 := by
      by_cases hV0 : V = 0 <;> simp [FAddV3.roundExp, hVlt, hV0]
    have hVltMid : V < mid := by
      have hle : 2 ^ f.mBits ≤ 2 ^ (f.mBits + t) := by
        apply Nat.pow_le_pow_right (by decide)
        omega
      exact lt_of_lt_of_le hVlt (le_trans hle hbounds.1.le)
    rw [hround, hmax, ← hmax]
    constructor
    · intro h; omega
    · intro h; omega
  · have hVge : 2 ^ f.mBits ≤ V := by omega
    set u := Nat.log2 V - f.mBits
    set q := V / 2 ^ u
    set r := V % 2 ^ u
    have hu_eq : u = Nat.log2 V - f.mBits := rfl
    have hq_eq : q = V / 2 ^ u := rfl
    have hr_eq : r = V % 2 ^ u := rfl
    have hformula := roundExp_eq_of_ge' f hf V sign .RNA u q r hu_eq hq_eq hr_eq hVge
    have hqge : 2 ^ f.mBits ≤ q := by
      dsimp [q, u]
      exact (log2_sub_div_bounds V f.mBits hVge).1
    have hq : q < 2 ^ (f.mBits + 1) := by
      dsimp [q, u]
      exact (log2_sub_div_bounds V f.mBits hVge).2
    have hr : r < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hV : V = q * 2 ^ u + r := by
      rw [hq_eq, hr_eq]
      exact (Nat.div_add_mod' V (2 ^ u)).symm
    have hVlow : 2 ^ (f.mBits + u) ≤ V := by
      rw [Nat.pow_add]
      have h1 : 2 ^ f.mBits * 2 ^ u ≤ q * 2 ^ u := Nat.mul_le_mul_right (2 ^ u) hqge
      rw [hV]
      exact le_trans h1 (Nat.le_add_right _ _)
    have hVhigh : V < 2 ^ (f.mBits + u + 1) := by
      rw [show f.mBits + u + 1 = (f.mBits + 1) + u by omega, Nat.pow_add]
      have h1 : q * 2 ^ u + r < (q + 1) * 2 ^ u := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left hr (q * 2 ^ u)
      have h2 : (q + 1) * 2 ^ u ≤ 2 ^ (f.mBits + 1) * 2 ^ u :=
        Nat.mul_le_mul_right (2 ^ u) (by omega)
      rw [hV]
      exact lt_of_lt_of_le h1 h2
    rcases lt_trichotomy u t with hult | hueq | htu
    · have hVltLow : V < 2 ^ (f.mBits + t) := by
        have hle : f.mBits + u + 1 ≤ f.mBits + t := by omega
        exact lt_of_lt_of_le hVhigh (Nat.pow_le_pow_right (by decide) hle)
      have hVltMid : V < mid := lt_of_lt_of_le hVltLow hbounds.1.le
      have hround_le : FAddV3.roundExp f V sign .RNA ≤ 2 ^ f.eBits - 2 := by
        rw [hformula, hmax]
        by_cases hc : q + FAddV3.roundIncrement .RNA sign q r u = 2 ^ (f.mBits + 1)
        · simp [hc]; omega
        · simp [hc]; omega
      constructor
      · intro h; omega
      · intro h; omega
    · have hVt : V = q * 2 ^ t + r := by simpa [hueq] using hV
      have hrt : r < 2 ^ t := by simpa [hueq] using hr
      have hmidiff := midUnits_le_iff f hf V q r t ht_eq hVt hrt hq
      have hcarry := RNA_carry_iff f sign q r t hq ht1
      have hformula' := hformula
      rw [hueq] at hformula'
      have hmidiff' : mid ≤ V ↔ q = 2 ^ (f.mBits + 1) - 1 ∧ 2 ^ (t - 1) ≤ r := by
        simpa [mid] using hmidiff
      rw [hformula', hmax]
      constructor
      · intro h
        have hI : q + FAddV3.roundIncrement .RNA sign q r t = 2 ^ (f.mBits + 1) := by
          by_contra hc
          simp [hc] at h
        have hcond := hcarry.mp hI
        exact hmidiff'.mpr hcond
      · intro h
        have hcond := hmidiff'.mp h
        have hI := hcarry.mpr hcond
        simp [hI]
    · have hVgeHigh : 2 ^ (f.mBits + t + 1) ≤ V := by
        have hle : f.mBits + t + 1 ≤ f.mBits + u := by omega
        exact le_trans (Nat.pow_le_pow_right (by decide) hle) hVlow
      have hVgtMid : mid < V := lt_of_lt_of_le hbounds.2 hVgeHigh
      have hround_gt : FAddV3.roundExp f V sign .RNA > 2 ^ f.eBits - 2 := by
        rw [hformula, hmax]
        have hcarry : 0 ≤ (if q + FAddV3.roundIncrement .RNA sign q r u = 2 ^ (f.mBits + 1)
            then 1 else 0) := by split <;> omega
        omega
      constructor
      · intro h; exact hVgtMid.le
      · intro h; exact hround_gt

theorem maxFiniteUnits_bounds (f : Format) (hf : f.Valid) :
    2 ^ (f.mBits + (2 ^ f.eBits - 3)) <
        (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) ∧
      (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) <
        2 ^ (f.mBits + (2 ^ f.eBits - 3) + 1) := by
  have hmpos : 1 ≤ f.mBits := hf.2
  let t := 2 ^ f.eBits - 3
  let P := 2 ^ t
  have hlow : 2 ^ (f.mBits + t) = 2 ^ f.mBits * P := by
    dsimp [P]
    rw [Nat.pow_add]
  have hhigh : 2 ^ (f.mBits + t + 1) = 2 ^ (f.mBits + 1) * P := by
    dsimp [P]
    rw [show f.mBits + t + 1 = (f.mBits + 1) + t by omega, Nat.pow_add]
  have htwo : 2 ≤ 2 ^ f.mBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide : 1 ≤ 2) hmpos
    simpa using h
  have hlt1 : 2 ^ f.mBits < 2 ^ (f.mBits + 1) - 1 := by
    rw [Nat.pow_succ]
    omega
  have hlt2 : 2 ^ (f.mBits + 1) - 1 < 2 ^ (f.mBits + 1) := by
    have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
    omega
  have hPpos : 0 < P := Nat.two_pow_pos t
  have h1 : 2 ^ f.mBits * P < (2 ^ (f.mBits + 1) - 1) * P :=
    Nat.mul_lt_mul_of_pos_right hlt1 hPpos
  have h2 : (2 ^ (f.mBits + 1) - 1) * P < 2 ^ (f.mBits + 1) * P :=
    Nat.mul_lt_mul_of_pos_right hlt2 hPpos
  constructor
  · rw [hlow]
    exact h1
  · rw [hhigh]
    exact h2

theorem maxFiniteUnits_lt_iff (f : Format) (hf : f.Valid) (V q r t : Nat)
    (ht : t = 2 ^ f.eBits - 3)
    (hV : V = q * 2 ^ t + r) (hr : r < 2 ^ t) (hq : q < 2 ^ (f.mBits + 1)) :
    (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) < V ↔
      q = 2 ^ (f.mBits + 1) - 1 ∧ 0 < r := by
  set P := 2 ^ t
  set allones := 2 ^ (f.mBits + 1) - 1
  have hM : (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) = allones * P := by
    rw [show 2 ^ f.eBits - 3 = t from ht.symm]
  by_cases hqeq : q = allones
  · subst q
    rw [hM, hV]
    constructor
    · intro h
      have hrpos : 0 < r := by
        by_contra hzero
        have hr0 : r = 0 := by omega
        rw [hr0] at h
        omega
      exact ⟨rfl, hrpos⟩
    · intro h
      have hle : allones * P < allones * P + r := by omega
      exact hle
  · have hqlt : q < allones := by omega
    have hVlt : V < allones * P := by
      have hq1 : q + 1 ≤ allones := by omega
      have hqP : q * P + P = (q + 1) * P := by ring
      have hstep : q * P + P ≤ allones * P := by
        rw [hqP]
        exact Nat.mul_le_mul_right P hq1
      have hlt : q * P + r < q * P + P := by omega
      rw [hV]
      exact lt_of_lt_of_le hlt hstep
    have hnot : ¬ (allones * P < V) := by omega
    rw [hM]
    constructor
    · intro h; exact absurd h hnot
    · intro h; exact absurd h.1 hqeq

theorem directed_carry_iff (f : Format) (rm : RoundingMode) (sign : Bool)
    (q r u : Nat) (hq : q < 2 ^ (f.mBits + 1))
    (hbool : FAddV3.roundIncrementBool rm sign q r u = decide (0 < r)) :
    q + FAddV3.roundIncrement rm sign q r u = 2 ^ (f.mBits + 1) ↔
      q = 2 ^ (f.mBits + 1) - 1 ∧ 0 < r := by
  by_cases hqeq : q = 2 ^ (f.mBits + 1) - 1
  · subst q
    have hinc : FAddV3.roundIncrement rm sign (2 ^ (f.mBits + 1) - 1) r u =
        if 0 < r then 1 else 0 := by
      unfold FAddV3.roundIncrement
      rw [hbool]
      by_cases hr : 0 < r <;> simp [hr]
    rw [hinc]
    have hall : 2 ^ (f.mBits + 1) - 1 + 1 = 2 ^ (f.mBits + 1) := by
      have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
      omega
    by_cases hr : 0 < r
    · simp [hr, hall]
    · have hne : 2 ^ (f.mBits + 1) - 1 ≠ 2 ^ (f.mBits + 1) := by
        have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
        omega
      simp [hr, hne]
  · have hqlt : q < 2 ^ (f.mBits + 1) - 1 := by omega
    have hinc := roundIncrement_le_one rm sign q r u
    constructor
    · intro h
      have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
      omega
    · intro h; exact absurd h.1 hqeq

theorem RUP_false_carry_iff (f : Format) (q r u : Nat)
    (hq : q < 2 ^ (f.mBits + 1)) :
    q + FAddV3.roundIncrement .RUP false q r u = 2 ^ (f.mBits + 1) ↔
      q = 2 ^ (f.mBits + 1) - 1 ∧ 0 < r := by
  apply directed_carry_iff f .RUP false q r u hq
  simp [FAddV3.roundIncrementBool]

theorem RDN_true_carry_iff (f : Format) (q r u : Nat)
    (hq : q < 2 ^ (f.mBits + 1)) :
    q + FAddV3.roundIncrement .RDN true q r u = 2 ^ (f.mBits + 1) ↔
      q = 2 ^ (f.mBits + 1) - 1 ∧ 0 < r := by
  apply directed_carry_iff f .RDN true q r u hq
  simp [FAddV3.roundIncrementBool]

theorem roundExp_RUP_false_gt_iff (f : Format) (hf : f.Valid) (V : Nat) :
    FAddV3.roundExp f V false .RUP > 2 ^ f.eBits - 2 ↔
      (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) < V := by
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  set t : Nat := 2 ^ f.eBits - 3
  have ht_eq : t = 2 ^ f.eBits - 3 := rfl
  have ht1 : 1 ≤ t := by omega
  have hmax : 2 ^ f.eBits - 2 = t + 1 := by omega
  set M : Nat := (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3)
  have hbounds : 2 ^ (f.mBits + t) < M ∧ M < 2 ^ (f.mBits + t + 1) := by
    have h := maxFiniteUnits_bounds f hf
    simpa [M, t] using h
  by_cases hVlt : V < 2 ^ f.mBits
  · have hround : FAddV3.roundExp f V false .RUP = 0 := by
      by_cases hV0 : V = 0 <;> simp [FAddV3.roundExp, hVlt, hV0]
    have hVltMid : V < M := by
      have hle : 2 ^ f.mBits ≤ 2 ^ (f.mBits + t) := by
        apply Nat.pow_le_pow_right (by decide)
        omega
      exact lt_of_lt_of_le hVlt (le_trans hle hbounds.1.le)
    rw [hround, hmax, ← hmax]
    constructor
    · intro h; omega
    · intro h; omega
  · have hVge : 2 ^ f.mBits ≤ V := by omega
    set u := Nat.log2 V - f.mBits
    set q := V / 2 ^ u
    set r := V % 2 ^ u
    have hu_eq : u = Nat.log2 V - f.mBits := rfl
    have hq_eq : q = V / 2 ^ u := rfl
    have hr_eq : r = V % 2 ^ u := rfl
    have hformula := roundExp_eq_of_ge' f hf V false .RUP u q r hu_eq hq_eq hr_eq hVge
    have hqge : 2 ^ f.mBits ≤ q := by
      dsimp [q, u]
      exact (log2_sub_div_bounds V f.mBits hVge).1
    have hq : q < 2 ^ (f.mBits + 1) := by
      dsimp [q, u]
      exact (log2_sub_div_bounds V f.mBits hVge).2
    have hr : r < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hV : V = q * 2 ^ u + r := by
      rw [hq_eq, hr_eq]
      exact (Nat.div_add_mod' V (2 ^ u)).symm
    have hVlow : 2 ^ (f.mBits + u) ≤ V := by
      rw [Nat.pow_add]
      have h1 : 2 ^ f.mBits * 2 ^ u ≤ q * 2 ^ u := Nat.mul_le_mul_right (2 ^ u) hqge
      rw [hV]
      exact le_trans h1 (Nat.le_add_right _ _)
    have hVhigh : V < 2 ^ (f.mBits + u + 1) := by
      rw [show f.mBits + u + 1 = (f.mBits + 1) + u by omega, Nat.pow_add]
      have h1 : q * 2 ^ u + r < (q + 1) * 2 ^ u := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left hr (q * 2 ^ u)
      have h2 : (q + 1) * 2 ^ u ≤ 2 ^ (f.mBits + 1) * 2 ^ u :=
        Nat.mul_le_mul_right (2 ^ u) (by omega)
      rw [hV]
      exact lt_of_lt_of_le h1 h2
    rcases lt_trichotomy u t with hult | hueq | htu
    · have hVltLow : V < 2 ^ (f.mBits + t) := by
        have hle : f.mBits + u + 1 ≤ f.mBits + t := by omega
        exact lt_of_lt_of_le hVhigh (Nat.pow_le_pow_right (by decide) hle)
      have hVltMid : V < M := lt_of_lt_of_le hVltLow hbounds.1.le
      have hround_le : FAddV3.roundExp f V false .RUP ≤ 2 ^ f.eBits - 2 := by
        rw [hformula, hmax]
        by_cases hc : q + FAddV3.roundIncrement .RUP false q r u = 2 ^ (f.mBits + 1)
        · simp [hc]; omega
        · simp [hc]; omega
      constructor
      · intro h; omega
      · intro h; omega
    · have hVt : V = q * 2 ^ t + r := by simpa [hueq] using hV
      have hrt : r < 2 ^ t := by simpa [hueq] using hr
      have hMiff := maxFiniteUnits_lt_iff f hf V q r t ht_eq hVt hrt hq
      have hcarry := RUP_false_carry_iff f q r t hq
      have hformula' := hformula
      rw [hueq] at hformula'
      have hMiff' : M < V ↔ q = 2 ^ (f.mBits + 1) - 1 ∧ 0 < r := by
        simpa [M] using hMiff
      rw [hformula', hmax]
      constructor
      · intro h
        have hI : q + FAddV3.roundIncrement .RUP false q r t = 2 ^ (f.mBits + 1) := by
          by_contra hc
          simp [hc] at h
        have hcond := hcarry.mp hI
        exact hMiff'.mpr hcond
      · intro h
        have hcond := hMiff'.mp h
        have hI := hcarry.mpr hcond
        simp [hI]
    · have hVgeHigh : 2 ^ (f.mBits + t + 1) ≤ V := by
        have hle : f.mBits + t + 1 ≤ f.mBits + u := by omega
        exact le_trans (Nat.pow_le_pow_right (by decide) hle) hVlow
      have hVgtMid : M < V := lt_of_lt_of_le hbounds.2 hVgeHigh
      have hround_gt : FAddV3.roundExp f V false .RUP > 2 ^ f.eBits - 2 := by
        rw [hformula, hmax]
        have hcarry : 0 ≤ (if q + FAddV3.roundIncrement .RUP false q r u = 2 ^ (f.mBits + 1)
            then 1 else 0) := by split <;> omega
        omega
      constructor
      · intro h; exact hVgtMid
      · intro h; exact hround_gt



theorem roundExp_RDN_true_gt_iff (f : Format) (hf : f.Valid) (V : Nat) :
    FAddV3.roundExp f V true .RDN > 2 ^ f.eBits - 2 ↔
      (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) < V := by
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  set t : Nat := 2 ^ f.eBits - 3
  have ht_eq : t = 2 ^ f.eBits - 3 := rfl
  have ht1 : 1 ≤ t := by omega
  have hmax : 2 ^ f.eBits - 2 = t + 1 := by omega
  set M : Nat := (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3)
  have hbounds : 2 ^ (f.mBits + t) < M ∧ M < 2 ^ (f.mBits + t + 1) := by
    have h := maxFiniteUnits_bounds f hf
    simpa [M, t] using h
  by_cases hVlt : V < 2 ^ f.mBits
  · have hround : FAddV3.roundExp f V true .RDN = 0 := by
      by_cases hV0 : V = 0 <;> simp [FAddV3.roundExp, hVlt, hV0]
    have hVltMid : V < M := by
      have hle : 2 ^ f.mBits ≤ 2 ^ (f.mBits + t) := by
        apply Nat.pow_le_pow_right (by decide)
        omega
      exact lt_of_lt_of_le hVlt (le_trans hle hbounds.1.le)
    rw [hround, hmax, ← hmax]
    constructor
    · intro h; omega
    · intro h; omega
  · have hVge : 2 ^ f.mBits ≤ V := by omega
    set u := Nat.log2 V - f.mBits
    set q := V / 2 ^ u
    set r := V % 2 ^ u
    have hu_eq : u = Nat.log2 V - f.mBits := rfl
    have hq_eq : q = V / 2 ^ u := rfl
    have hr_eq : r = V % 2 ^ u := rfl
    have hformula := roundExp_eq_of_ge' f hf V true .RDN u q r hu_eq hq_eq hr_eq hVge
    have hqge : 2 ^ f.mBits ≤ q := by
      dsimp [q, u]
      exact (log2_sub_div_bounds V f.mBits hVge).1
    have hq : q < 2 ^ (f.mBits + 1) := by
      dsimp [q, u]
      exact (log2_sub_div_bounds V f.mBits hVge).2
    have hr : r < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hV : V = q * 2 ^ u + r := by
      rw [hq_eq, hr_eq]
      exact (Nat.div_add_mod' V (2 ^ u)).symm
    have hVlow : 2 ^ (f.mBits + u) ≤ V := by
      rw [Nat.pow_add]
      have h1 : 2 ^ f.mBits * 2 ^ u ≤ q * 2 ^ u := Nat.mul_le_mul_right (2 ^ u) hqge
      rw [hV]
      exact le_trans h1 (Nat.le_add_right _ _)
    have hVhigh : V < 2 ^ (f.mBits + u + 1) := by
      rw [show f.mBits + u + 1 = (f.mBits + 1) + u by omega, Nat.pow_add]
      have h1 : q * 2 ^ u + r < (q + 1) * 2 ^ u := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left hr (q * 2 ^ u)
      have h2 : (q + 1) * 2 ^ u ≤ 2 ^ (f.mBits + 1) * 2 ^ u :=
        Nat.mul_le_mul_right (2 ^ u) (by omega)
      rw [hV]
      exact lt_of_lt_of_le h1 h2
    rcases lt_trichotomy u t with hult | hueq | htu
    · have hVltLow : V < 2 ^ (f.mBits + t) := by
        have hle : f.mBits + u + 1 ≤ f.mBits + t := by omega
        exact lt_of_lt_of_le hVhigh (Nat.pow_le_pow_right (by decide) hle)
      have hVltMid : V < M := lt_of_lt_of_le hVltLow hbounds.1.le
      have hround_le : FAddV3.roundExp f V true .RDN ≤ 2 ^ f.eBits - 2 := by
        rw [hformula, hmax]
        by_cases hc : q + FAddV3.roundIncrement .RDN true q r u = 2 ^ (f.mBits + 1)
        · simp [hc]; omega
        · simp [hc]; omega
      constructor
      · intro h; omega
      · intro h; omega
    · have hVt : V = q * 2 ^ t + r := by simpa [hueq] using hV
      have hrt : r < 2 ^ t := by simpa [hueq] using hr
      have hMiff := maxFiniteUnits_lt_iff f hf V q r t ht_eq hVt hrt hq
      have hcarry := RDN_true_carry_iff f q r t hq
      have hformula' := hformula
      rw [hueq] at hformula'
      have hMiff' : M < V ↔ q = 2 ^ (f.mBits + 1) - 1 ∧ 0 < r := by
        simpa [M] using hMiff
      rw [hformula', hmax]
      constructor
      · intro h
        have hI : q + FAddV3.roundIncrement .RDN true q r t = 2 ^ (f.mBits + 1) := by
          by_contra hc
          simp [hc] at h
        have hcond := hcarry.mp hI
        exact hMiff'.mpr hcond
      · intro h
        have hcond := hMiff'.mp h
        have hI := hcarry.mpr hcond
        simp [hI]
    · have hVgeHigh : 2 ^ (f.mBits + t + 1) ≤ V := by
        have hle : f.mBits + t + 1 ≤ f.mBits + u := by omega
        exact le_trans (Nat.pow_le_pow_right (by decide) hle) hVlow
      have hVgtMid : M < V := lt_of_lt_of_le hbounds.2 hVgeHigh
      have hround_gt : FAddV3.roundExp f V true .RDN > 2 ^ f.eBits - 2 := by
        rw [hformula, hmax]
        have hcarry : 0 ≤ (if q + FAddV3.roundIncrement .RDN true q r u = 2 ^ (f.mBits + 1)
            then 1 else 0) := by split <;> omega
        omega
      constructor
      · intro h; exact hVgtMid
      · intro h; exact hround_gt



theorem roundIncrement_RUP_true_eq_RTZ (q r u : Nat) :
    FAddV3.roundIncrement .RUP true q r u = FAddV3.roundIncrement .RTZ true q r u := by
  simp [FAddV3.roundIncrement, FAddV3.roundIncrementBool]

theorem roundIncrement_RDN_false_eq_RTZ (q r u : Nat) :
    FAddV3.roundIncrement .RDN false q r u = FAddV3.roundIncrement .RTZ false q r u := by
  simp [FAddV3.roundIncrement, FAddV3.roundIncrementBool]

theorem roundExp_RUP_true_eq_RTZ (f : Format) (V : Nat) :
    FAddV3.roundExp f V true .RUP = FAddV3.roundExp f V true .RTZ := by
  simp [FAddV3.roundExp, roundIncrement_RUP_true_eq_RTZ]

theorem roundExp_RDN_false_eq_RTZ (f : Format) (V : Nat) :
    FAddV3.roundExp f V false .RDN = FAddV3.roundExp f V false .RTZ := by
  simp [FAddV3.roundExp, roundIncrement_RDN_false_eq_RTZ]

theorem roundExp_RUP_gt_iff (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    FAddV3.roundExp f V sign .RUP > 2 ^ f.eBits - 2 ↔
      if sign then 2 ^ (f.mBits + 2 ^ f.eBits - 2) ≤ V
      else (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) < V := by
  cases sign
  · simp [roundExp_RUP_false_gt_iff f hf V]
  · rw [roundExp_RUP_true_eq_RTZ]
    simp [roundExp_RTZ_gt_iff f hf V true]

theorem roundExp_RDN_gt_iff (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    FAddV3.roundExp f V sign .RDN > 2 ^ f.eBits - 2 ↔
      if sign then (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) < V
      else 2 ^ (f.mBits + 2 ^ f.eBits - 2) ≤ V := by
  cases sign
  · rw [roundExp_RDN_false_eq_RTZ]
    simp [roundExp_RTZ_gt_iff f hf V false]
  · simp [roundExp_RDN_true_gt_iff f hf V]

theorem abs_toReal_canonical (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    |(canonicalDyadic f hf V sign).toReal|
      = (V : ℝ) * (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
  rw [← Model.Dyadic.toReal_magnitude (canonicalDyadic f hf V sign)]
  exact FloatLib.Numerics.Dyadic.toReal_mk_false V _

theorem maxFiniteDyadic_significand_mod_two (f : Format) (hf : f.Valid) :
    (Model.maxFiniteDyadic (toFloatFormat f hf)).significand % 2 = 1 := by
  have h := maxFiniteMantissaOdd_toFloatFormat f hf
  simpa [Model.maxFiniteMantissaOdd] using h

theorem overflowMidpoint_le_canonical (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    (Model.overflowMidpoint (toFloatFormat f hf)).toReal ≤
        |(canonicalDyadic f hf V sign).toReal| ↔
      (2 ^ (f.mBits + 2) - 1) * 2 ^ (2 ^ f.eBits - 4) ≤ V := by
  rw [abs_toReal_canonical f hf V sign, overflowMidpoint_toReal_minSub f hf]
  have hpos : 0 < (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent :=
    zpow_pos (by norm_num) _
  rw [mul_le_mul_iff_of_pos_right hpos]
  exact Nat.cast_le

theorem overflowLimit_le_canonical (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    (Model.overflowLimit (toFloatFormat f hf)).toReal ≤
        |(canonicalDyadic f hf V sign).toReal| ↔
      2 ^ (f.mBits + 2 ^ f.eBits - 2) ≤ V := by
  rw [abs_toReal_canonical f hf V sign, overflowLimit_toReal_minSub f hf]
  have hpos : 0 < (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent :=
    zpow_pos (by norm_num) _
  rw [mul_le_mul_iff_of_pos_right hpos]
  exact Nat.cast_le

theorem maxFinite_lt_canonical (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    (Model.maxFiniteDyadic (toFloatFormat f hf)).toReal <
        |(canonicalDyadic f hf V sign).toReal| ↔
      (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3) < V := by
  rw [abs_toReal_canonical f hf V sign, maxFiniteDyadic_toReal_minSub f hf]
  have hpos : 0 < (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent :=
    zpow_pos (by norm_num) _
  rw [mul_lt_mul_iff_of_pos_right hpos]
  exact Nat.cast_lt

theorem canonical_overflows_RNE (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    Model.dyadicNearestEvenOverflows (toFloatFormat f hf) (canonicalDyadic f hf V sign) = true ↔
      FAddV3.roundExp f V sign .RNE > 2 ^ f.eBits - 2 := by
  rw [dyadicNearestEvenOverflows_iff f hf]
  have hpar := maxFiniteDyadic_significand_mod_two f hf
  rw [hpar]
  rw [roundExp_RNE_gt_iff f hf V sign]
  have hle := overflowMidpoint_le_canonical f hf V sign
  rw [← hle]
  rw [le_iff_lt_or_eq]
  constructor
  · intro h
    rcases h with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h.symm
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, rfl⟩

theorem canonical_overflows_RNA (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    Model.dyadicNearestAwayOverflows (toFloatFormat f hf) (canonicalDyadic f hf V sign) = true ↔
      FAddV3.roundExp f V sign .RNA > 2 ^ f.eBits - 2 := by
  rw [dyadicNearestAwayOverflows_iff f hf, roundExp_RNA_gt_iff f hf V sign]
  exact overflowMidpoint_le_canonical f hf V sign

theorem canonical_overflows_RTZ (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    Model.dyadicTruncationOverflows (toFloatFormat f hf) (canonicalDyadic f hf V sign) = true ↔
      FAddV3.roundExp f V sign .RTZ > 2 ^ f.eBits - 2 := by
  rw [dyadicTruncationOverflows_iff f hf, roundExp_RTZ_gt_iff f hf V sign]
  exact overflowLimit_le_canonical f hf V sign

theorem canonical_overflows_RUP (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    Model.dyadicRoundingOverflows (toFloatFormat f hf) .up (canonicalDyadic f hf V sign) = true ↔
      FAddV3.roundExp f V sign .RUP > 2 ^ f.eBits - 2 := by
  rw [roundExp_RUP_gt_iff f hf V sign]
  unfold Model.dyadicRoundingOverflows
  dsimp only
  cases sign
  · rw [show (canonicalDyadic f hf V false).negative = false from rfl]
    simp only [Bool.false_eq_true, if_false]
    rw [dyadicMagnitudeOverflows_iff f hf, maxFinite_lt_canonical f hf V false]
  · rw [show (canonicalDyadic f hf V true).negative = true from rfl]
    simp only [if_true]
    rw [dyadicTruncationOverflows_iff f hf, overflowLimit_le_canonical f hf V true]

theorem canonical_overflows_RDN (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    Model.dyadicRoundingOverflows (toFloatFormat f hf) .down (canonicalDyadic f hf V sign) = true ↔
      FAddV3.roundExp f V sign .RDN > 2 ^ f.eBits - 2 := by
  rw [roundExp_RDN_gt_iff f hf V sign]
  unfold Model.dyadicRoundingOverflows
  dsimp only
  cases sign
  · rw [show (canonicalDyadic f hf V false).negative = false from rfl]
    simp only [Bool.false_eq_true, if_false]
    rw [dyadicTruncationOverflows_iff f hf, overflowLimit_le_canonical f hf V false]
  · rw [show (canonicalDyadic f hf V true).negative = true from rfl]
    simp only [if_true]
    rw [dyadicMagnitudeOverflows_iff f hf, maxFinite_lt_canonical f hf V true]

theorem canonical_overflows_all (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool)
    (rm : RoundingMode) :
    Model.dyadicRoundingOverflows (toFloatFormat f hf) (toIEEEMode rm)
        (canonicalDyadic f hf V sign) = true ↔
      FAddV3.roundExp f V sign rm > 2 ^ f.eBits - 2 := by
  cases rm with
  | RNE => exact canonical_overflows_RNE f hf V sign
  | RTZ => exact canonical_overflows_RTZ f hf V sign
  | RUP => exact canonical_overflows_RUP f hf V sign
  | RDN => exact canonical_overflows_RDN f hf V sign
  | RNA => exact canonical_overflows_RNA f hf V sign

theorem dyadicRoundingOverflows_congr (f : Format) (hf : f.Valid)
    (d1 d2 : FloatLib.Numerics.Dyadic) (mode : Model.IEEERoundingMode)
    (hreal : d1.toReal = d2.toReal) (hneg : d1.negative = d2.negative) :
    Model.dyadicRoundingOverflows (toFloatFormat f hf) mode d1 =
      Model.dyadicRoundingOverflows (toFloatFormat f hf) mode d2 := by
  apply Bool.eq_iff_iff.mpr
  rw [dyadicRoundingOverflows_iff_overflows f hf d1 mode,
    dyadicRoundingOverflows_iff_overflows f hf d2 mode]
  rw [hneg, hreal]

theorem canonicalDyadic_toReal (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    (canonicalDyadic f hf V sign).toReal =
      (if sign then -(V : ℝ) else (V : ℝ)) *
        (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
  unfold canonicalDyadic
  cases sign <;>
    simp [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.signedSignificand]

theorem exactSum_eq_signed_magnitude (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (hneq : FAddV3.exactSum f a b ≠ 0) :
    FAddV3.exactSum f a b =
      if FAddV3.resultSign f a b rm
      then -((FAddV3.resultMagnitude f a b : ℤ))
      else (FAddV3.resultMagnitude f a b : ℤ) := by
  set S := FAddV3.exactSum f a b
  set V := FAddV3.resultMagnitude f a b
  have hV : V = S.natAbs := rfl
  have hsign : FAddV3.resultSign f a b rm = decide (S < 0) := by
    unfold FAddV3.resultSign
    simp [S, hneq]
  by_cases hneg : S < 0
  · have hs : FAddV3.resultSign f a b rm = true := by
      rw [hsign]
      simp [hneg]
    rw [hs]
    simp
    have h := Int.natAbs_eq S
    rcases h with h | h
    · have hVnonneg : (0 : ℤ) ≤ (V : ℤ) := by exact_mod_cast Nat.zero_le V
      have : (V : ℤ) = (V : ℤ) := rfl
      omega
    · exact h
  · have hnonneg : 0 ≤ S := by omega
    have hs : FAddV3.resultSign f a b rm = false := by
      rw [hsign]
      simp [hneg]
    rw [hs]
    simp
    have h := Int.natAbs_of_nonneg hnonneg
    rw [hV]
    exact h.symm

theorem dyadicRoundingOverflows_exact_iff (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode) (hsum : (Model.addDyadic d1 d2).significand ≠ 0) :
    Model.dyadicRoundingOverflows (toFloatFormat f hf) (toIEEEMode rm)
        (Model.addDyadic d1 d2) = true ↔
      FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
        (FAddV3.resultSign f a b rm) rm > 2 ^ f.eBits - 2 := by
  let c := (toFloatFormat f hf).minSubnormalExponent
  let exact := Model.addDyadic d1 d2
  let V := FAddV3.resultMagnitude f a b
  let sign := FAddV3.resultSign f a b rm
  have h1exp : c ≤ d1.exponent :=
    (Model.toDyadic?_significand_lt_and_minSubnormalExponent_le (toModel f hf a) hd1).2
  have h2exp : c ≤ d2.exponent :=
    (Model.toDyadic?_significand_lt_and_minSubnormalExponent_le (toModel f hf b) hd2).2
  have hc0 : c ≤ 0 := minSubnormalExponent_toFloatFormat_le_zero f hf
  have hsexp : c ≤ exact.exponent := by
    dsimp [exact]
    exact addDyadic_exponent_ge d1 d2 c h1exp h2exp hc0
  have hdu : dyadicUnits exact c = FAddV3.exactSum f a b := by
    dsimp [exact]
    exact (exactSum_eq_dyadicSum f hf a b d1 d2 hd1 hd2).symm
  have hreal_exact : exact.toReal = (FAddV3.exactSum f a b : ℝ) * (2 : ℝ) ^ c := by
    have h := dyadicUnits_toReal exact c hsexp
    rw [hdu] at h
    exact h
  have hdu_ne : dyadicUnits exact c ≠ 0 := by
    intro h
    exact hsum ((dyadicUnits_eq_zero_iff exact c).mp h)
  have hneq : FAddV3.exactSum f a b ≠ 0 := by
    rw [← hdu]
    exact hdu_ne
  have hsum_int := exactSum_eq_signed_magnitude f a b rm hneq
  have hreal_sum : (FAddV3.exactSum f a b : ℝ) = if sign then -(V : ℝ) else (V : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hsum_int
    simpa [sign, V] using this
  have hneg : exact.negative = sign := by
    dsimp [exact, sign]
    exact (resultSign_eq_dyadicSign f hf a b d1 d2 hd1 hd2 rm hsum).symm
  have hreal : exact.toReal = (canonicalDyadic f hf V sign).toReal := by
    rw [hreal_exact, canonicalDyadic_toReal f hf V sign, hreal_sum]
  have hcongr := dyadicRoundingOverflows_congr f hf exact
    (canonicalDyadic f hf V sign) (toIEEEMode rm) hreal hneg
  rw [hcongr]
  exact canonical_overflows_all f hf V sign rm

theorem model_ofFields_toReal_normal (f : Format) (hf : f.Valid) (sign : Bool)
    (E M : Nat) (hEpos : E ≠ 0) (hE : E < 2 ^ f.eBits - 1) (hM : M < 2 ^ f.mBits) :
    (Model.ofFields (toFloatFormat f hf) sign E M).toReal =
      (if sign then -1 else 1) * ((2 ^ f.mBits + M : ℕ) : ℝ) *
        (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent + Int.ofNat E - 1) := by
  let fl := toFloatFormat f hf
  have hexpall : fl.expAllOnesNat = 2 ^ f.eBits - 1 := expAllOnesNat_toFloatFormat f hf
  have hfracw : fl.fracWidth = f.mBits := fracWidth_toFloatFormat f hf
  have hdecode := Model.toDyadic?_ofFields_normal fl sign E M hEpos (by rw [hexpall]; exact hE)
    (by rw [hfracw]; exact hM)
  rw [Model.toReal_eq, hdecode]
  have hmin : fl.minSubnormalExponent = (f.eMin : ℤ) - f.mBits :=
    minSubnormalExponent_toFloatFormat f hf
  have hbias : fl.exponentBias = f.bias := exponentBias_toFloatFormat f hf
  have hexp : Int.ofNat E - Int.ofNat fl.exponentBias - Int.ofNat fl.fracWidth =
      fl.minSubnormalExponent + Int.ofNat E - 1 := by
    dsimp [fl]
    rw [exponentBias_toFloatFormat, fracWidth_toFloatFormat, minSubnormalExponent_toFloatFormat]
    unfold Format.eMin
    omega
  rw [hexp]
  dsimp [fl]
  have hfracw' : (toFloatFormat f hf).fracWidth = f.mBits := hfracw
  have hpow_ne : (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent + (E : ℤ) - 1) ≠ 0 :=
    zpow_ne_zero _ (by norm_num)
  cases sign <;>
    simp [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.signedSignificand,
      Model.pow2_eq_two_pow, hfracw', hpow_ne]

theorem model_ofFields_toReal_subnormal (f : Format) (hf : f.Valid) (sign : Bool)
    (M : Nat) (hMpos : M ≠ 0) (hM : M < 2 ^ f.mBits) :
    (Model.ofFields (toFloatFormat f hf) sign 0 M).toReal =
      (if sign then -(M : ℝ) else (M : ℝ)) *
        (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
  let fl := toFloatFormat f hf
  have hfracw : fl.fracWidth = f.mBits := fracWidth_toFloatFormat f hf
  have hdecode := Model.toDyadic?_ofFields_subnormal fl sign M hMpos (by rw [hfracw]; exact hM)
  rw [Model.toReal_eq, hdecode]
  dsimp [fl]
  cases sign <;>
    simp [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.signedSignificand]

theorem model_ofFields_toNatBits (f : Format) (hf : f.Valid) (sign : Bool)
    (E M : Nat) (hE : E < 2 ^ f.eBits) (hM : M < 2 ^ f.mBits) :
    (Model.ofFields (toFloatFormat f hf) sign E M).toNatBits =
      (if sign then 2 ^ (f.eBits + f.mBits) else 0) + (E * 2 ^ f.mBits + M) := by
  rw [FloatLib.Floats.Formats.BinaryInterchange.KernelPath.toNatBits_ofFields
    (toFloatFormat f hf) sign E M
    (by change E < 2 ^ f.eBits; exact hE)
    (by rw [fracWidth_toFloatFormat f hf]; exact hM)]
  rw [signPos_toFloatFormat, fracWidth_toFloatFormat]

theorem roundDyadic_eq_ofFields_of_no_overflow (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode) (hsum : (Model.addDyadic d1 d2).significand ≠ 0)
    (hno : ¬ FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
      (FAddV3.resultSign f a b rm) rm > 2 ^ f.eBits - 2) :
    Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        (Model.addDyadic d1 d2) =
      Model.ofFields (toFloatFormat f hf) (FAddV3.resultSign f a b rm)
        (FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
          (FAddV3.resultSign f a b rm) rm)
        (FAddV3.roundMant f (FAddV3.resultMagnitude f a b)
          (FAddV3.resultSign f a b rm) rm) := by
  let fl := toFloatFormat f hf
  let V := FAddV3.resultMagnitude f a b
  let sign := FAddV3.resultSign f a b rm
  let E := FAddV3.roundExp f V sign rm
  let M := FAddV3.roundMant f V sign rm
  let exact := Model.addDyadic d1 d2
  have hbits := roundDyadic_addDyadic_bits f hf a b d1 d2 hd1 hd2 rm hsum
  have hE_le : E ≤ 2 ^ f.eBits - 2 := by
    dsimp [E, V, sign]
    omega
  have hbits' : (Model.Internal.Directed.roundDyadic fl (toIEEEMode rm) exact).toNatBits =
      (if sign then 2 ^ (f.eBits + f.mBits) else 0) + (E * 2 ^ f.mBits + M) := by
    simpa [fl, V, sign, E, M, exact, hE_le] using hbits
  have hElt : E < 2 ^ f.eBits := by
    have hbits2 : 2 ≤ f.eBits := hf.1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits2
      simpa using h
    omega
  have hMlt : M < 2 ^ f.mBits := roundMant_lt f V sign rm
  have hbitsOf := model_ofFields_toNatBits f hf sign E M hElt hMlt
  apply Model.toNatBits_injective
  rw [hbits', hbitsOf]

theorem roundDyadic_canonical_eq_ofFields_of_no_overflow (f : Format) (hf : f.Valid)
    (V : Nat) (hV : V ≠ 0) (sign : Bool) (rm : RoundingMode)
    (hno : ¬ FAddV3.roundExp f V sign rm > 2 ^ f.eBits - 2) :
    Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        (canonicalDyadic f hf V sign) =
      Model.ofFields (toFloatFormat f hf) sign
        (FAddV3.roundExp f V sign rm) (FAddV3.roundMant f V sign rm) := by
  let fl := toFloatFormat f hf
  let E := FAddV3.roundExp f V sign rm
  let M := FAddV3.roundMant f V sign rm
  have hbits := roundDyadic_scaled_bits f hf V hV sign rm
  have hE_le : E ≤ 2 ^ f.eBits - 2 := by
    dsimp [E]
    omega
  have hbits' : (Model.Internal.Directed.roundDyadic fl (toIEEEMode rm)
      (canonicalDyadic f hf V sign)).toNatBits =
      (if sign then 2 ^ (f.eBits + f.mBits) else 0) + (E * 2 ^ f.mBits + M) := by
    simpa [fl, E, M, hE_le, canonicalDyadic] using hbits
  have hElt : E < 2 ^ f.eBits := by
    have hbits2 : 2 ≤ f.eBits := hf.1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits2
      simpa using h
    omega
  have hMlt : M < 2 ^ f.mBits := roundMant_lt f V sign rm
  have hbitsOf := model_ofFields_toNatBits f hf sign E M hElt hMlt
  apply Model.toNatBits_injective
  rw [hbits', hbitsOf]

theorem roundFields_value_units_nat (f : Format) (hf : f.Valid) (V : Nat)
    (sign : Bool) (rm : RoundingMode) (hVge : 2 ^ f.mBits ≤ V) :
    (2 ^ f.mBits + FAddV3.roundMant f V sign rm) *
        2 ^ (FAddV3.roundExp f V sign rm - 1) =
      (V / 2 ^ (Nat.log2 V - f.mBits) +
          FAddV3.roundIncrement rm sign
            (V / 2 ^ (Nat.log2 V - f.mBits))
            (V % 2 ^ (Nat.log2 V - f.mBits)) (Nat.log2 V - f.mBits)) *
        2 ^ (Nat.log2 V - f.mBits) := by
  let u := Nat.log2 V - f.mBits
  let q := V / 2 ^ u
  let r := V % 2 ^ u
  let inc := FAddV3.roundIncrement rm sign q r u
  let E := FAddV3.roundExp f V sign rm
  let M := FAddV3.roundMant f V sign rm
  change (2 ^ f.mBits + M) * 2 ^ (E - 1) = (q + inc) * 2 ^ u
  have hu_eq : u = Nat.log2 V - f.mBits := rfl
  have hq_eq : q = V / 2 ^ u := rfl
  have hr_eq : r = V % 2 ^ u := rfl
  have hE : E = u + 1 + (if q + inc = 2 ^ (f.mBits + 1) then 1 else 0) :=
    roundExp_eq_of_ge' f hf V sign rm u q r hu_eq hq_eq hr_eq hVge
  have hraw : E * 2 ^ f.mBits + M = u * 2 ^ f.mBits + (q + inc) := by
    have h := packedMagnitude_eq_roundQuot f V sign rm
    simpa [E, M, u, q, r, inc] using h
  have hqge : 2 ^ f.mBits ≤ q := by
    dsimp [q, u]
    exact (log2_sub_div_bounds V f.mBits hVge).1
  have hq : q < 2 ^ (f.mBits + 1) := by
    dsimp [q, u]
    exact (log2_sub_div_bounds V f.mBits hVge).2
  have hq'ge : 2 ^ f.mBits ≤ q + inc := by
    have hinc : 0 ≤ inc := Nat.zero_le _
    omega
  by_cases hq' : q + inc = 2 ^ (f.mBits + 1)
  · have hE' : E = u + 2 := by
      rw [hE]
      simp [hq']
    have hM0 : M = 0 := by
      have h := hraw
      rw [hE', hq'] at h
      have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
        rw [Nat.pow_succ]
        ring
      have hu2 : (u + 2) * 2 ^ f.mBits = u * 2 ^ f.mBits + 2 * 2 ^ f.mBits := by ring
      rw [hu2, hpow] at h
      omega
    have hsub : u + 2 - 1 = u + 1 := by omega
    rw [hE', hM0, hq', hsub]
    rw [show u + 1 = u.succ by omega, show f.mBits + 1 = f.mBits.succ by omega]
    rw [Nat.pow_succ (2) u, Nat.pow_succ (2) f.mBits]
    ring
  · have hE' : E = u + 1 := by
      rw [hE]
      simp [hq']
    have hraw' : 2 ^ f.mBits + M = q + inc := by
      have h := hraw
      rw [hE'] at h
      have hu1 : (u + 1) * 2 ^ f.mBits = u * 2 ^ f.mBits + 2 ^ f.mBits := by ring
      rw [hu1] at h
      omega
    have hM : M = q + inc - 2 ^ f.mBits := by omega
    have hsub : u + 1 - 1 = u := by omega
    have hsum : 2 ^ f.mBits + (q + inc - 2 ^ f.mBits) = q + inc := by omega
    rw [hE', hM, hsub, hsum]

theorem canonical_roundDyadic_toReal (f : Format) (hf : f.Valid) (V : Nat)
    (hV : V ≠ 0) (sign : Bool) (rm : RoundingMode)
    (hno : ¬ FAddV3.roundExp f V sign rm > 2 ^ f.eBits - 2) :
    let u := Nat.log2 V - f.mBits
    let q := V / 2 ^ u
    let r := V % 2 ^ u
    let inc := FAddV3.roundIncrement rm sign q r u
    (Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        (canonicalDyadic f hf V sign)).toReal =
      (if sign then -1 else 1) * (((q + inc) * 2 ^ u : ℕ) : ℝ) *
        (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
  by_cases hVlt : V < 2 ^ f.mBits
  · have hE0 : FAddV3.roundExp f V sign rm = 0 := by
      simp [FAddV3.roundExp, hV, hVlt]
    have hM0 : FAddV3.roundMant f V sign rm = V := by
      simp [FAddV3.roundMant, hV, hVlt]
    have hu : Nat.log2 V - f.mBits = 0 := log2_sub_eq_zero_of_lt V f.mBits hVlt
    have hq : V / 2 ^ (Nat.log2 V - f.mBits) = V := by rw [hu]; simp
    have hr : V % 2 ^ (Nat.log2 V - f.mBits) = 0 := by
      rw [hu]
      exact Nat.mod_one V
    have hinc : FAddV3.roundIncrement rm sign V 0 0 = 0 :=
      roundIncrement_zero_rem rm sign V
    rw [roundDyadic_canonical_eq_ofFields_of_no_overflow f hf V hV sign rm hno,
      hE0, hM0, model_ofFields_toReal_subnormal f hf sign V hV hVlt]
    dsimp only
    simp [hu, Nat.mod_one, hinc]
  · have hVge : 2 ^ f.mBits ≤ V := by omega
    let u := Nat.log2 V - f.mBits
    let q := V / 2 ^ u
    let r := V % 2 ^ u
    let inc := FAddV3.roundIncrement rm sign q r u
    let E := FAddV3.roundExp f V sign rm
    let M := FAddV3.roundMant f V sign rm
    have hVlt' : ¬ V < 2 ^ f.mBits := by omega
    have hEpos : E ≠ 0 := by
      dsimp [E]
      have hEformula := roundExp_eq_of_ge' f hf V sign rm u q r rfl rfl rfl hVge
      rw [hEformula]
      have hif : 0 ≤ (if q + inc = 2 ^ (f.mBits + 1) then 1 else 0) := by
        split <;> omega
      omega
    have hE_le : E ≤ 2 ^ f.eBits - 2 := by
      dsimp [E]
      omega
    have hElt : E < 2 ^ f.eBits - 1 := by
      have hbits : 2 ≤ f.eBits := hf.1
      have hpow : 4 ≤ 2 ^ f.eBits := by
        have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
        simpa using h
      omega
    have hMlt : M < 2 ^ f.mBits := roundMant_lt f V sign rm
    rw [roundDyadic_canonical_eq_ofFields_of_no_overflow f hf V hV sign rm hno,
      model_ofFields_toReal_normal f hf sign E M hEpos hElt hMlt]
    dsimp only
    have hE1 : Int.ofNat E - 1 = ((E - 1 : ℕ) : ℤ) := by
      have h1 : 1 ≤ E := by omega
      exact (Int.ofNat_sub h1).symm
    have hexp : (toFloatFormat f hf).minSubnormalExponent + Int.ofNat E - 1 =
        (toFloatFormat f hf).minSubnormalExponent + ((E - 1 : ℕ) : ℤ) := by
      rw [show (toFloatFormat f hf).minSubnormalExponent + Int.ofNat E - 1 =
        (toFloatFormat f hf).minSubnormalExponent + (Int.ofNat E - 1) by ring, hE1]
    rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    have hval := roundFields_value_units_nat f hf V sign rm hVge
    have hcast : (((2 ^ f.mBits + M : ℕ) : ℝ) *
        (2 : ℝ) ^ (E - 1)) =
        (((2 ^ f.mBits + M) * 2 ^ (E - 1) : ℕ) : ℝ) := by
      push_cast
      ring
    have hreassoc : (if sign then -1 else 1) * ((2 ^ f.mBits + M : ℕ) : ℝ) *
        ((2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent * (2 : ℝ) ^ (E - 1)) =
        (if sign then -1 else 1) *
          (((2 ^ f.mBits + M : ℕ) : ℝ) * (2 : ℝ) ^ (E - 1)) *
          (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by ring
    rw [hreassoc, hcast]
    have hval' : (2 ^ f.mBits + M) * 2 ^ (E - 1) =
        (V / 2 ^ (Nat.log2 V - f.mBits) +
          FAddV3.roundIncrement rm sign
            (V / 2 ^ (Nat.log2 V - f.mBits))
            (V % 2 ^ (Nat.log2 V - f.mBits)) (Nat.log2 V - f.mBits)) *
        2 ^ (Nat.log2 V - f.mBits) := by
      simpa [E, M, u, q, r, inc] using hval
    rw [hval']

theorem roundIncrement_zero_rem_general (rm : RoundingMode) (sign : Bool) (q u : Nat) :
    FAddV3.roundIncrement rm sign q 0 u = 0 := by
  cases rm
  · simp [FAddV3.roundIncrement, FAddV3.roundIncrementBool]
    intro h
    exact absurd h.symm (Nat.two_pow_pos (u - 1)).ne'
  · simp [FAddV3.roundIncrement, FAddV3.roundIncrementBool]
  · simp [FAddV3.roundIncrement, FAddV3.roundIncrementBool]
  · simp [FAddV3.roundIncrement, FAddV3.roundIncrementBool]
  · simp [FAddV3.roundIncrement, FAddV3.roundIncrementBool]

theorem resultMagnitude_ne_zero_of_significand_ne_zero (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (hsum : (Model.addDyadic d1 d2).significand ≠ 0) :
    FAddV3.resultMagnitude f a b ≠ 0 := by
  intro hV0
  have hsum0 : FAddV3.exactSum f a b = 0 := by
    unfold FAddV3.resultMagnitude at hV0
    exact Int.natAbs_eq_zero.mp hV0
  let c := (toFloatFormat f hf).minSubnormalExponent
  have hdu : dyadicUnits (Model.addDyadic d1 d2) c = FAddV3.exactSum f a b := by
    exact (exactSum_eq_dyadicSum f hf a b d1 d2 hd1 hd2).symm
  have hdu0 : dyadicUnits (Model.addDyadic d1 d2) c = 0 := by
    rw [hdu, hsum0]
  exact hsum ((dyadicUnits_eq_zero_iff _ c).mp hdu0)

theorem exactSum_toReal_eq (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode) (hsum : (Model.addDyadic d1 d2).significand ≠ 0) :
    (Model.addDyadic d1 d2).toReal =
      (if FAddV3.resultSign f a b rm then -1 else 1) *
        (FAddV3.resultMagnitude f a b : ℝ) *
        (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
  let c := (toFloatFormat f hf).minSubnormalExponent
  let exact := Model.addDyadic d1 d2
  let V := FAddV3.resultMagnitude f a b
  let sign := FAddV3.resultSign f a b rm
  have h1exp : c ≤ d1.exponent :=
    (Model.toDyadic?_significand_lt_and_minSubnormalExponent_le (toModel f hf a) hd1).2
  have h2exp : c ≤ d2.exponent :=
    (Model.toDyadic?_significand_lt_and_minSubnormalExponent_le (toModel f hf b) hd2).2
  have hc0 : c ≤ 0 := minSubnormalExponent_toFloatFormat_le_zero f hf
  have hsexp : c ≤ exact.exponent := by
    dsimp [exact]
    exact addDyadic_exponent_ge d1 d2 c h1exp h2exp hc0
  have hdu : dyadicUnits exact c = FAddV3.exactSum f a b := by
    dsimp [exact]
    exact (exactSum_eq_dyadicSum f hf a b d1 d2 hd1 hd2).symm
  have hreal_exact : exact.toReal = (FAddV3.exactSum f a b : ℝ) * (2 : ℝ) ^ c := by
    have h := dyadicUnits_toReal exact c hsexp
    rw [hdu] at h
    exact h
  have hdu_ne : dyadicUnits exact c ≠ 0 := by
    intro h
    exact hsum ((dyadicUnits_eq_zero_iff exact c).mp h)
  have hneq : FAddV3.exactSum f a b ≠ 0 := by
    rw [← hdu]
    exact hdu_ne
  have hsum_int := exactSum_eq_signed_magnitude f a b rm hneq
  have hreal_sum : (FAddV3.exactSum f a b : ℝ) = if sign then -(V : ℝ) else (V : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hsum_int
    simpa [sign, V] using this
  rw [hreal_exact, hreal_sum]
  dsimp [c, V, sign]
  by_cases h : FAddV3.resultSign f a b rm = true <;> simp [h]

theorem roundDyadic_exact_eq_canonical (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode) (hsum : (Model.addDyadic d1 d2).significand ≠ 0)
    (hno : ¬ FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
      (FAddV3.resultSign f a b rm) rm > 2 ^ f.eBits - 2) :
    Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        (Model.addDyadic d1 d2) =
      Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        (canonicalDyadic f hf (FAddV3.resultMagnitude f a b)
          (FAddV3.resultSign f a b rm)) := by
  have hV := resultMagnitude_ne_zero_of_significand_ne_zero f hf a b d1 d2 hd1 hd2 hsum
  rw [roundDyadic_eq_ofFields_of_no_overflow f hf a b d1 d2 hd1 hd2 rm hsum hno,
    roundDyadic_canonical_eq_ofFields_of_no_overflow f hf
      (FAddV3.resultMagnitude f a b) hV (FAddV3.resultSign f a b rm) rm hno]

theorem roundDyadic_exact_isFinite_of_no_overflow (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode) (hsum : (Model.addDyadic d1 d2).significand ≠ 0)
    (hno : ¬ FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
      (FAddV3.resultSign f a b rm) rm > 2 ^ f.eBits - 2) :
    Model.isFinite (Model.Internal.Directed.roundDyadic (toFloatFormat f hf)
      (toIEEEMode rm) (Model.addDyadic d1 d2)) = true := by
  let fl := toFloatFormat f hf
  let E := FAddV3.roundExp f (FAddV3.resultMagnitude f a b) (FAddV3.resultSign f a b rm) rm
  let M := FAddV3.roundMant f (FAddV3.resultMagnitude f a b) (FAddV3.resultSign f a b rm) rm
  have hE_le : E ≤ 2 ^ f.eBits - 2 := by
    dsimp [E]
    omega
  have hElt : E < fl.expAllOnesNat := by
    dsimp [fl]
    rw [expAllOnesNat_toFloatFormat]
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    omega
  rw [roundDyadic_eq_ofFields_of_no_overflow f hf a b d1 d2 hd1 hd2 rm hsum hno]
  exact Model.isFinite_ofFields_ieee fl (isIEEE_toFloatFormat f hf)
    (FAddV3.resultSign f a b rm) E M hElt

theorem roundDyadic_exact_toReal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode) (hsum : (Model.addDyadic d1 d2).significand ≠ 0)
    (hno : ¬ FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
      (FAddV3.resultSign f a b rm) rm > 2 ^ f.eBits - 2) :
    let u := Nat.log2 (FAddV3.resultMagnitude f a b) - f.mBits
    let q := FAddV3.resultMagnitude f a b / 2 ^ u
    let r := FAddV3.resultMagnitude f a b % 2 ^ u
    let inc := FAddV3.roundIncrement rm (FAddV3.resultSign f a b rm) q r u
    (Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        (Model.addDyadic d1 d2)).toReal =
      (if FAddV3.resultSign f a b rm then -1 else 1) *
        (((q + inc) * 2 ^ u : ℕ) : ℝ) *
        (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
  have hV := resultMagnitude_ne_zero_of_significand_ne_zero f hf a b d1 d2 hd1 hd2 hsum
  rw [roundDyadic_exact_eq_canonical f hf a b d1 d2 hd1 hd2 rm hsum hno]
  exact canonical_roundDyadic_toReal f hf (FAddV3.resultMagnitude f a b) hV
    (FAddV3.resultSign f a b rm) rm hno

theorem sign_mul_pow_eq_iff (sign : Bool) (V Q : Nat) (c : ℤ) :
    (if sign then (-1 : ℝ) else 1) * (V : ℝ) * (2 : ℝ) ^ c =
      (if sign then (-1 : ℝ) else 1) * (Q : ℝ) * (2 : ℝ) ^ c ↔ V = Q := by
  have hA : (if sign then (-1 : ℝ) else 1) ≠ 0 := by
    split <;> norm_num
  have hP : (2 : ℝ) ^ c ≠ 0 := zpow_ne_zero _ (by norm_num)
  constructor
  · intro h
    have h1 : (if sign then (-1 : ℝ) else 1) * (V : ℝ) =
        (if sign then (-1 : ℝ) else 1) * (Q : ℝ) := by
      apply mul_right_cancel₀ hP
      exact h
    have h2 : (V : ℝ) = (Q : ℝ) := by
      apply mul_left_cancel₀ hA
      exact h1
    exact_mod_cast h2
  · intro h
    rw [h]

theorem div_add_mod_rounded_eq_iff (V q r u inc : Nat)
    (hV : V = q * 2 ^ u + r) (hr : r < 2 ^ u) (hinc : inc ≤ 1)
    (hinc0 : r = 0 → inc = 0) :
    V = (q + inc) * 2 ^ u ↔ r = 0 := by
  subst hV
  constructor
  · intro h
    have h' : q * 2 ^ u + r = q * 2 ^ u + inc * 2 ^ u := by
      simpa [Nat.add_mul] using h
    have hr' : r = inc * 2 ^ u := by omega
    by_cases hi : inc = 0
    · simpa [hi] using hr'
    · have hi1 : inc = 1 := by omega
      rw [hi1] at hr'
      omega
  · intro hr0
    have hi0 := hinc0 hr0
    rw [hr0, hi0]
    simp

theorem cmpDyadic_exact_rounded_eq_iff_specR (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode) (hsum : (Model.addDyadic d1 d2).significand ≠ 0)
    (hno : ¬ FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
      (FAddV3.resultSign f a b rm) rm > 2 ^ f.eBits - 2)
    (hfinite : Model.isFinite (Model.Internal.Directed.roundDyadic (toFloatFormat f hf)
      (toIEEEMode rm) (Model.addDyadic d1 d2)) = true) :
    Model.cmpDyadic (Model.addDyadic d1 d2)
      (Model.finiteDyadic (Model.Internal.Directed.roundDyadic (toFloatFormat f hf)
        (toIEEEMode rm) (Model.addDyadic d1 d2)) hfinite) = .eq ↔
      FAddV3.specR f a b = 0 := by
  let exact := Model.addDyadic d1 d2
  let V := FAddV3.resultMagnitude f a b
  let sign := FAddV3.resultSign f a b rm
  let c := (toFloatFormat f hf).minSubnormalExponent
  let u := Nat.log2 V - f.mBits
  let q := V / 2 ^ u
  let r := V % 2 ^ u
  let inc := FAddV3.roundIncrement rm sign q r u
  let rounded := Model.Internal.Directed.roundDyadic (toFloatFormat f hf)
    (toIEEEMode rm) exact
  have hcmp := Model.cmpDyadic_eq_iff exact (Model.finiteDyadic rounded hfinite)
  rw [hcmp]
  rw [← Model.toReal_eq_toReal_finiteDyadic hfinite]
  have hexact := exactSum_toReal_eq f hf a b d1 d2 hd1 hd2 rm hsum
  have hround := roundDyadic_exact_toReal f hf a b d1 d2 hd1 hd2 rm hsum hno
  rw [hexact, hround]
  have hcancel := sign_mul_pow_eq_iff sign V ((q + inc) * 2 ^ u) c
  rw [show (if sign then (-1 : ℝ) else 1) * (V : ℝ) * (2 : ℝ) ^ c =
      (if sign then (-1 : ℝ) else 1) * (V : ℝ) * (2 : ℝ) ^ c from rfl]
  rw [hcancel]
  by_cases hVlt : V < 2 ^ f.mBits
  · have hu : u = 0 := by
      dsimp [u, V]
      exact log2_sub_eq_zero_of_lt _ _ hVlt
    have hq : q = V := by dsimp [q]; rw [hu]; simp
    have hr : r = 0 := by dsimp [r]; rw [hu]; exact Nat.mod_one V
    have hinc0 : inc = 0 := by
      dsimp [inc]
      rw [show r = 0 from hr]
      exact roundIncrement_zero_rem_general rm sign q u
    have hspecR : FAddV3.specR f a b = 0 := by
      unfold FAddV3.specR
      rw [show FAddV3.specU f a b = u from rfl, hu]
      exact Nat.mod_one V
    have hthis : V = (q + inc) * 2 ^ u := by
      rw [hq, hinc0, hu]
      simp
    simp [hthis, hspecR]
  · have hVge : 2 ^ f.mBits ≤ V := by omega
    have hVeq : V = q * 2 ^ u + r := by
      dsimp [q, r, u]
      exact (Nat.div_add_mod' V (2 ^ (Nat.log2 V - f.mBits))).symm
    have hr : r < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hinc : inc ≤ 1 := roundIncrement_le_one rm sign q r u
    have hinc0 : r = 0 → inc = 0 := by
      intro hr0
      dsimp [inc]
      rw [show r = 0 from hr0]
      exact roundIncrement_zero_rem_general rm sign q u
    have hspecR : FAddV3.specR f a b = r := by
      unfold FAddV3.specR
      change V % 2 ^ u = r
      rfl
    have hmain := div_add_mod_rounded_eq_iff V q r u inc hVeq hr hinc hinc0
    rw [hspecR]
    exact hmain

theorem minNormalDyadic_toReal (f : Format) (hf : f.Valid) :
    (Model.minNormalDyadic (toFloatFormat f hf)).toReal =
      ((2 ^ f.mBits : ℕ) : ℝ) *
        (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
  unfold Model.minNormalDyadic
  rw [fracWidth_toFloatFormat, Model.pow2_eq_two_pow]
  rw [FloatLib.Numerics.Dyadic.toReal_mk_false]

theorem underflowMidpoint_toReal_lt_minNormal (f : Format) (hf : f.Valid) :
    (Model.underflowMidpoint (toFloatFormat f hf)).toReal <
      (Model.minNormalDyadic (toFloatFormat f hf)).toReal := by
  unfold Model.underflowMidpoint
  rw [fracWidth_toFloatFormat, Model.pow2_eq_two_pow]
  rw [FloatLib.Numerics.Dyadic.toReal_mk_false, minNormalDyadic_toReal f hf]
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0) _ 2, zpow_two]
  have hpos : 0 < (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent :=
    zpow_pos (by norm_num) _
  have hfour : (0 : ℝ) < 4 := by norm_num
  rw [div_eq_mul_inv]
  push_cast
  norm_num
  nlinarith

theorem underflowPredecessor_toReal_lt_minNormal (f : Format) (hf : f.Valid) :
    (Model.underflowPredecessor (toFloatFormat f hf)).toReal <
      (Model.minNormalDyadic (toFloatFormat f hf)).toReal := by
  unfold Model.underflowPredecessor
  rw [fracWidth_toFloatFormat, Model.pow2_eq_two_pow]
  rw [FloatLib.Numerics.Dyadic.toReal_mk_false, minNormalDyadic_toReal f hf]
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0) _ 1]
  have hpos : 0 < (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent :=
    zpow_pos (by norm_num) _
  have hm : 0 ≤ ((2 * 2 ^ f.mBits - 1 : ℕ) : ℝ) := by positivity
  rw [div_eq_mul_inv]
  push_cast
  norm_num
  nlinarith

theorem roundExp_pos_of_ge (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool)
    (rm : RoundingMode) (hVge : 2 ^ f.mBits ≤ V) :
    1 ≤ FAddV3.roundExp f V sign rm := by
  let u := Nat.log2 V - f.mBits
  let q := V / 2 ^ u
  let r := V % 2 ^ u
  let inc := FAddV3.roundIncrement rm sign q r u
  have hE := roundExp_eq_of_ge' f hf V sign rm u q r rfl rfl rfl hVge
  rw [hE]
  have hif : 0 ≤ (if q + inc = 2 ^ (f.mBits + 1) then 1 else 0) := by
    split <;> omega
  omega

theorem minNormal_toReal_le_abs_exact (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode) (hsum : (Model.addDyadic d1 d2).significand ≠ 0)
    (hVge : 2 ^ f.mBits ≤ FAddV3.resultMagnitude f a b) :
    (Model.minNormalDyadic (toFloatFormat f hf)).toReal ≤
      |(Model.addDyadic d1 d2).toReal| := by
  rw [exactSum_toReal_eq f hf a b d1 d2 hd1 hd2 rm hsum,
    minNormalDyadic_toReal f hf]
  have hfrac : 0 < (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent :=
    zpow_pos (by norm_num) _
  have hV : 0 ≤ (FAddV3.resultMagnitude f a b : ℝ) := by positivity
  have hsign : (if FAddV3.resultSign f a b rm then (-1 : ℝ) else 1) =
      if FAddV3.resultSign f a b rm then (-1 : ℝ) else 1 := rfl
  have habs : |(if FAddV3.resultSign f a b rm then (-1 : ℝ) else 1) *
      (FAddV3.resultMagnitude f a b : ℝ) *
      (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent| =
      (FAddV3.resultMagnitude f a b : ℝ) *
        (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by
    rw [abs_mul, abs_mul]
    have hs : |(if FAddV3.resultSign f a b rm then (-1 : ℝ) else 1)| = 1 := by
      by_cases h : FAddV3.resultSign f a b rm = true <;> simp [h]
    have hv : |(FAddV3.resultMagnitude f a b : ℝ)| = (FAddV3.resultMagnitude f a b : ℝ) :=
      abs_of_nonneg hV
    rw [hs, hv, one_mul, abs_of_pos hfrac]
  rw [habs]
  have hm : ((2 ^ f.mBits : ℕ) : ℝ) ≤ (FAddV3.resultMagnitude f a b : ℝ) := by
    exact_mod_cast hVge
  exact mul_le_mul_of_nonneg_right hm (le_of_lt hfrac)

theorem dyadicIsTinyAfterRounding_false_of_specR_ne_zero (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode) (hsum : (Model.addDyadic d1 d2).significand ≠ 0)
    (hno : ¬ FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
      (FAddV3.resultSign f a b rm) rm > 2 ^ f.eBits - 2)
    (hspecR : FAddV3.specR f a b ≠ 0) :
    Model.dyadicIsTinyAfterRounding (toFloatFormat f hf) (toIEEEMode rm)
      (Model.addDyadic d1 d2)
      (Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        (Model.addDyadic d1 d2)) = false := by
  let exact := Model.addDyadic d1 d2
  let rounded := Model.Internal.Directed.roundDyadic (toFloatFormat f hf)
    (toIEEEMode rm) exact
  let V := FAddV3.resultMagnitude f a b
  let sign := FAddV3.resultSign f a b rm
  have hVge : 2 ^ f.mBits ≤ V := by
    by_contra h
    have hlt : V < 2 ^ f.mBits := by omega
    have hu0 : Nat.log2 V - f.mBits = 0 := log2_sub_eq_zero_of_lt V f.mBits hlt
    have hzero : FAddV3.specR f a b = 0 := by
      unfold FAddV3.specR FAddV3.specU
      rw [hu0]
      exact Nat.mod_one V
    exact hspecR hzero
  have hEpos : 1 ≤ FAddV3.roundExp f V sign rm := roundExp_pos_of_ge f hf V sign rm hVge
  have hE_le : FAddV3.roundExp f V sign rm ≤ 2 ^ f.eBits - 2 := by
    dsimp [V, sign]
    omega
  have hE_lt : FAddV3.roundExp f V sign rm < 2 ^ f.eBits := by
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    omega
  have hfinite : Model.isFinite rounded = true :=
    roundDyadic_exact_isFinite_of_no_overflow f hf a b d1 d2 hd1 hd2 rm hsum hno
  have hroundEq := roundDyadic_eq_ofFields_of_no_overflow f hf a b d1 d2 hd1 hd2 rm hsum hno
  have hexp : Model.expField rounded = FAddV3.roundExp f V sign rm := by
    rw [show rounded = Model.ofFields (toFloatFormat f hf) (FAddV3.resultSign f a b rm)
      (FAddV3.roundExp f V sign rm) (FAddV3.roundMant f V sign rm) from hroundEq,
      Model.expField_ofFields]
    change FAddV3.roundExp f V sign rm % 2 ^ f.eBits = FAddV3.roundExp f V sign rm
    exact Nat.mod_eq_of_lt hE_lt
  have htiny : Model.isTinyAfterRounding rounded = false := by
    unfold Model.isTinyAfterRounding
    rw [hfinite, hexp]
    simp [Nat.ne_of_gt hEpos]
  have hiff := Model.dyadicIsTinyAfterRounding_eq_true_iff (toFloatFormat f hf)
    (toIEEEMode rm) exact rounded
  have hmag : ({ exact with negative := false } : FloatLib.Numerics.Dyadic).toReal =
      |exact.toReal| := Model.Dyadic.toReal_magnitude exact
  have hmin := minNormal_toReal_le_abs_exact f hf a b d1 d2 hd1 hd2 rm hsum hVge
  have hmid := underflowMidpoint_toReal_lt_minNormal f hf
  have hpred := underflowPredecessor_toReal_lt_minNormal f hf
  have hnotlt_mid : ¬ (|exact.toReal| < (Model.underflowMidpoint (toFloatFormat f hf)).toReal) := by
    linarith
  have hnotlt_min : ¬ (|exact.toReal| < (Model.minNormalDyadic (toFloatFormat f hf)).toReal) := by
    linarith
  have hnotle_pred : ¬ (|exact.toReal| ≤
      (Model.underflowPredecessor (toFloatFormat f hf)).toReal) := by
    linarith
  have hnot : ¬ (Model.dyadicIsTinyAfterRounding (toFloatFormat f hf) (toIEEEMode rm)
      exact rounded = true) := by
    rw [hiff]
    rw [htiny]
    simp only [Bool.false_eq_true, false_or, true_and]
    cases hrm : toIEEEMode rm <;>
      simp [Model.IEEERoundingMode.roundsAwayFromZero, hmag, hnotlt_mid, hnotlt_min,
        hnotle_pred]
  cases hb : Model.dyadicIsTinyAfterRounding (toFloatFormat f hf) (toIEEEMode rm)
      exact rounded <;> simp_all

theorem flags_finite_nonzero (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hsum : (Model.addDyadic d1 d2).significand ≠ 0) :
    toIEEEStatus (FAddV5.specFlags f a b rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
  let fl := toFloatFormat f hf
  let mode := toIEEEMode rm
  let sumD := Model.addDyadic d1 d2
  let V := FAddV3.resultMagnitude f a b
  let sign := FAddV3.resultSign f a b rm
  let rounded := Model.Internal.Directed.roundDyadic fl mode sumD
  let x := toModel f hf a
  let y := toModel f hf b
  have hna : f.isNaN a = false := isFiniteNonzeroB_not_nan f a ha
  have hnb : f.isNaN b = false := isFiniteNonzeroB_not_nan f b hb
  have hia : f.isInf a = false := isFiniteNonzeroB_not_inf f a ha
  have hib : f.isInf b = false := isFiniteNonzeroB_not_inf f b hb
  have hsna : f.isSNaN a = false := isSNaN_eq_false_of_isNaN f a hna
  have hsnb : f.isSNaN b = false := isSNaN_eq_false_of_isNaN f b hnb
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    mode x y d1 d2 hd1 hd2
  have hvalue := Model.value_add x y mode
  have hdir_value : (Model.add x y (mode := mode) (status := true)).value =
      Model.Internal.Directed.add mode x y := by
    unfold Model.add
    simp [Model.Internal.Status.add, x, y, hd1, hd2]
  have hroundedSum : FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
      fl mode d1 d2 = rounded := by
    unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
    simp [sumD, rounded, hsum]
  have hdir : Model.Internal.Directed.add mode x y = rounded := by
    rw [← hdir_value, hvalue, hadd, hroundedSum]
  have hstatus : (Model.add x y (mode := mode) (status := true)).status =
      Model.dyadicRoundingStatus fl mode sumD rounded := by
    unfold Model.add
    simp [Model.Internal.Status.add, x, y, fl, mode, sumD, hd1, hd2, hdir, Model.dyadicRoundingOutcome_status]
  rw [hstatus]
  by_cases hov : FAddV3.roundExp f V sign rm > 2 ^ f.eBits - 2
  · have hov' : Model.dyadicRoundingOverflows fl mode sumD = true :=
      (dyadicRoundingOverflows_exact_iff f hf a b d1 d2 hd1 hd2 rm hsum).mpr hov
    have hlib : Model.dyadicRoundingStatus fl mode sumD rounded =
        { overflow := true, inexact := true } := by
      unfold Model.dyadicRoundingStatus
      rw [hov']
      simp
    have hovSpec : FAddV3.specExp f a b rm > 2 ^ f.eBits - 2 := by
      simpa [FAddV3.specExp, V, sign] using hov
    have hspec : toIEEEStatus (FAddV5.specFlags f a b rm) =
        { overflow := true, inexact := true } := by
      unfold FAddV5.specFlags toIEEEStatus
      simp [ha, hb, hovSpec, hna, hnb, hia, hib, hsna, hsnb]
    rw [hlib, hspec]
  · have hov' : Model.dyadicRoundingOverflows fl mode sumD = false := by
      cases h : Model.dyadicRoundingOverflows fl mode sumD with
      | false => rfl
      | true => exact absurd ((dyadicRoundingOverflows_exact_iff f hf a b d1 d2 hd1 hd2 rm hsum).mp h) hov
    have hfinite : Model.isFinite rounded = true :=
      roundDyadic_exact_isFinite_of_no_overflow f hf a b d1 d2 hd1 hd2 rm hsum hov
    have hcmp_iff := cmpDyadic_exact_rounded_eq_iff_specR f hf a b d1 d2 hd1 hd2 rm hsum hov hfinite
    have hineq : (Model.cmpDyadic sumD (Model.finiteDyadic rounded hfinite) != .eq) =
        decide (FAddV3.specR f a b ≠ 0) := by
      by_cases hsr : FAddV3.specR f a b = 0
      · have hcmp : Model.cmpDyadic sumD (Model.finiteDyadic rounded hfinite) = .eq :=
          hcmp_iff.mpr hsr
        simp [hcmp, hsr]
      · have hcmp : Model.cmpDyadic sumD (Model.finiteDyadic rounded hfinite) ≠ .eq := by
          intro h
          exact hsr (hcmp_iff.mp h)
        simp [hcmp, hsr]
    have hunder : (Model.dyadicIsTinyAfterRounding fl mode sumD rounded &&
        (Model.cmpDyadic sumD (Model.finiteDyadic rounded hfinite) != .eq)) = false := by
      by_cases hsr : FAddV3.specR f a b = 0
      · simp [hineq, hsr]
      · have htiny : Model.dyadicIsTinyAfterRounding fl mode sumD rounded = false := by
          simpa [sumD] using dyadicIsTinyAfterRounding_false_of_specR_ne_zero f hf a b d1 d2
            hd1 hd2 rm hsum hov hsr
        simp [htiny]
    have hlib : Model.dyadicRoundingStatus fl mode sumD rounded =
        { underflow := false, inexact := decide (FAddV3.specR f a b ≠ 0) } := by
      unfold Model.dyadicRoundingStatus
      rw [hov']
      simp only [Bool.false_eq_true, if_false]
      rw [dif_pos hfinite]
      rw [hineq]
      have hunder' : (Model.dyadicIsTinyAfterRounding fl mode sumD rounded &&
          decide (FAddV3.specR f a b ≠ 0)) = false := by
        simpa [hineq] using hunder
      rw [hunder']
    have hovSpec : ¬ (FAddV3.specExp f a b rm > 2 ^ f.eBits - 2) := by
      simpa [FAddV3.specExp, V, sign] using hov
    have hspec : toIEEEStatus (FAddV5.specFlags f a b rm) =
        { underflow := false, inexact := decide (FAddV3.specR f a b ≠ 0) } := by
      unfold FAddV5.specFlags toIEEEStatus
      simp [ha, hb, hovSpec, hna, hnb, hia, hib, hsna, hsnb]
    rw [hlib, hspec]

theorem flags_finite_nonzero_zero_sum (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (rm : RoundingMode)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hsum0 : (Model.addDyadic d1 d2).significand = 0) :
    toIEEEStatus (FAddV5.specFlags f a b rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
  let fl := toFloatFormat f hf
  let mode := toIEEEMode rm
  let sumD := Model.addDyadic d1 d2
  let rounded := Model.zero fl (mode.zeroSumSign d1.negative d2.negative)
  let x := toModel f hf a
  let y := toModel f hf b
  have hna : f.isNaN a = false := isFiniteNonzeroB_not_nan f a ha
  have hnb : f.isNaN b = false := isFiniteNonzeroB_not_nan f b hb
  have hia : f.isInf a = false := isFiniteNonzeroB_not_inf f a ha
  have hib : f.isInf b = false := isFiniteNonzeroB_not_inf f b hb
  have hsna : f.isSNaN a = false := isSNaN_eq_false_of_isNaN f a hna
  have hsnb : f.isSNaN b = false := isSNaN_eq_false_of_isNaN f b hnb
  have hadd := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.add_of_finite
    mode x y d1 d2 hd1 hd2
  have hvalue := Model.value_add x y mode
  have hdir_value : (Model.add x y (mode := mode) (status := true)).value =
      Model.Internal.Directed.add mode x y := by
    unfold Model.add
    simp [Model.Internal.Status.add, x, y, hd1, hd2]
  have hroundedSum : FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
      fl mode d1 d2 = rounded := by
    unfold FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundedSum
    simp [sumD, rounded, hsum0, Model.zeroForExactSum]
  have hdir : Model.Internal.Directed.add mode x y = rounded := by
    rw [← hdir_value, hvalue, hadd, hroundedSum]
  have hstatus : (Model.add x y (mode := mode) (status := true)).status =
      Model.dyadicRoundingStatus fl mode sumD rounded := by
    unfold Model.add
    simp [Model.Internal.Status.add, x, y, fl, mode, sumD, hd1, hd2, hdir,
      Model.dyadicRoundingOutcome_status]
  rw [hstatus]
  have hreal0 : sumD.toReal = 0 := (Model.Dyadic.toReal_eq_zero_iff sumD).mpr hsum0
  have hover : Model.dyadicRoundingOverflows fl mode sumD = false := by
    apply Model.dyadicRoundingOverflows_eq_false_of_abs_toReal_le_posMaxFinite
    rw [hreal0]
    simp only [abs_zero]
    exact Model.toReal_posMaxFinite_nonneg fl
  have hfinite : Model.isFinite rounded = true := by
    dsimp [rounded]
    exact Model.isFinite_eq_true_of_isZero_eq_true _ (Model.isZero_zero _ _)
  have hdec : Model.toDyadic? rounded =
      some { negative := rounded.signBit, significand := 0, exponent := 0 } := by
    dsimp [rounded]
    simpa using Model.toDyadic?_zero fl (mode.zeroSumSign d1.negative d2.negative)
  have hfd := Model.finiteDyadic_eq_of_toDyadic hfinite hdec
  have hcmp : Model.cmpDyadic sumD (Model.finiteDyadic rounded hfinite) = .eq := by
    apply Model.cmpDyadic_eq_eq_of_significand_eq_zero
    · exact hsum0
    · rw [hfd]
  have hlib : Model.dyadicRoundingStatus fl mode sumD rounded =
      FloatLib.Numerics.IEEEStatus.clear :=
    dyadicRoundingStatus_eq_clear fl mode sumD rounded hfinite hover hcmp
  rw [hlib]
  let c := fl.minSubnormalExponent
  have hdu : dyadicUnits sumD c = FAddV3.exactSum f a b := by
    dsimp [sumD]
    exact (exactSum_eq_dyadicSum f hf a b d1 d2 hd1 hd2).symm
  have hdu0 : dyadicUnits sumD c = 0 := (dyadicUnits_eq_zero_iff sumD c).mpr hsum0
  have hsumZero : FAddV3.exactSum f a b = 0 := by
    rw [← hdu]
    exact hdu0
  have hV0 : FAddV3.resultMagnitude f a b = 0 := by
    unfold FAddV3.resultMagnitude
    rw [hsumZero]
    rfl
  have hspecExp0 : FAddV3.specExp f a b rm = 0 := by
    unfold FAddV3.specExp
    simp [FAddV3.roundExp, hV0]
  have hspecR0 : FAddV3.specR f a b = 0 := by
    unfold FAddV3.specR
    rw [hV0]
    simp
  have hspec : toIEEEStatus (FAddV5.specFlags f a b rm) =
      FloatLib.Numerics.IEEEStatus.clear := by
    unfold FAddV5.specFlags toIEEEStatus
    simp [ha, hb, hspecExp0, hspecR0, hna, hnb, hia, hib, hsna, hsnb,
      FloatLib.Numerics.IEEEStatus.clear]
  rw [hspec]

theorem flags_all (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : RoundingMode) :
    toIEEEStatus (FAddV5.specFlags f a b rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
  by_cases hna : f.isNaN a = true
  · exact flags_nonfinite f hf a b rm (Or.inl hna)
  · have han : f.isNaN a = false := by
      cases h : f.isNaN a <;> simp_all
    by_cases hia : f.isInf a = true
    · exact flags_nonfinite f hf a b rm (Or.inr (Or.inl hia))
    · have hai : f.isInf a = false := by
        cases h : f.isInf a <;> simp_all
      by_cases hnb : f.isNaN b = true
      · exact flags_nonfinite f hf a b rm (Or.inr (Or.inr (Or.inl hnb)))
      · have hbn : f.isNaN b = false := by
          cases h : f.isNaN b <;> simp_all
        by_cases hib : f.isInf b = true
        · exact flags_nonfinite f hf a b rm (Or.inr (Or.inr (Or.inr hib)))
        · have hbi : f.isInf b = false := by
            cases h : f.isInf b <;> simp_all
          by_cases hza : f.isZero a = true
          · exact flags_finite_zero f hf hpad a b rm han hbn hai hbi (Or.inl hza)
          · have hzaf : f.isZero a = false := by
              cases h : f.isZero a <;> simp_all
            by_cases hzb : f.isZero b = true
            · exact flags_finite_zero f hf hpad a b rm han hbn hai hbi (Or.inr hzb)
            · have hzbf : f.isZero b = false := by
                cases h : f.isZero b <;> simp_all
              have ha : f.isFiniteNonzeroB a = true := by
                unfold Format.isFiniteNonzeroB
                simp [han, hai, hzaf]
              have hb : f.isFiniteNonzeroB b = true := by
                unfold Format.isFiniteNonzeroB
                simp [hbn, hbi, hzbf]
              obtain ⟨d1, hd1⟩ := exists_toDyadic?_of_isFiniteNonzeroB f hf a ha
              obtain ⟨d2, hd2⟩ := exists_toDyadic?_of_isFiniteNonzeroB f hf b hb
              by_cases hsum0 : (Model.addDyadic d1 d2).significand = 0
              · exact flags_finite_nonzero_zero_sum f hf a b d1 d2 hd1 hd2 rm ha hb hsum0
              · exact flags_finite_nonzero f hf a b d1 d2 hd1 hd2 rm ha hb hsum0

theorem flags_impl (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    toIEEEStatus (FAddV5 f a b rm tm).2 =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
  rw [FAddV5_correct f hf a b rm tm]
  simpa [FAddV5.spec] using flags_all f hf hpad a b rm

theorem final_pad0 (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    resultAgrees f (toFloatFormat f hf) (FAddV5 f a b rm tm).1
        (Model.add (toModel f hf a) (toModel f hf b)
          (mode := toIEEEMode rm) (status := true)).value ∧
      toIEEEStatus (FAddV5 f a b rm tm).2 =
        (Model.add (toModel f hf a) (toModel f hf b)
          (mode := toIEEEMode rm) (status := true)).status :=
  ⟨resultAgrees_impl f hf hpad a b rm tm, flags_impl f hf hpad a b rm tm⟩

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
      ring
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

theorem manField_toNat_eq_pad (f : Format) (x : BitVec f.width) :
    (f.manField x).toNat = x.toNat >>> f.pad % 2 ^ f.mBits := by
  unfold Format.manField
  rw [BitVec.extractLsb'_toNat]

theorem expField_toNat_eq_pad (f : Format) (x : BitVec f.width) :
    (f.expField x).toNat =
      x.toNat >>> (f.mBits + f.pad) % 2 ^ f.eBits := by
  unfold Format.expField
  rw [BitVec.extractLsb'_toNat]

theorem signField_toNat_eq_pad (f : Format) (x : BitVec f.width) :
    (f.signField x).toNat = x.toNat >>> (f.width - 1) % 2 := by
  unfold Format.signField
  rw [BitVec.extractLsb'_toNat]

theorem manField_pack_pad (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    (f.manField (f.pack s e m)).toNat = m.toNat := by
  rw [manField_toNat_eq_pad, pack_toNat]
  have hdiv : s.toNat * 2 ^ (f.eBits + f.mBits + f.pad) +
      e.toNat * 2 ^ (f.mBits + f.pad) + m.toNat * 2 ^ f.pad =
      (s.toNat * 2 ^ (f.eBits + f.mBits) +
        e.toNat * 2 ^ f.mBits + m.toNat) * 2 ^ f.pad := by ring
  rw [hdiv, Nat.shiftRight_eq_div_pow, Nat.mul_div_left _ (Nat.two_pow_pos _)]
  have h1 : s.toNat * 2 ^ (f.eBits + f.mBits) =
      (s.toNat * 2 ^ f.eBits) * 2 ^ f.mBits := by
    rw [Nat.pow_add]
    ring
  have h2 : (s.toNat * 2 ^ f.eBits) * 2 ^ f.mBits +
      e.toNat * 2 ^ f.mBits + m.toNat =
      m.toNat + (s.toNat * 2 ^ f.eBits + e.toNat) * 2 ^ f.mBits := by ring
  rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.isLt]

theorem expField_pack_pad (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    (f.expField (f.pack s e m)).toNat = e.toNat := by
  rw [expField_toNat_eq_pad, pack_toNat, Nat.shiftRight_eq_div_pow]
  have hdiv : s.toNat * 2 ^ (f.eBits + f.mBits + f.pad) +
      e.toNat * 2 ^ (f.mBits + f.pad) + m.toNat * 2 ^ f.pad =
      ((s.toNat * 2 ^ f.eBits + e.toNat) * 2 ^ f.mBits + m.toNat) *
        2 ^ f.pad := by ring
  rw [hdiv, show (f.mBits + f.pad) = f.mBits + f.pad by rfl,
    show 2 ^ (f.mBits + f.pad) = 2 ^ f.mBits * 2 ^ f.pad by rw [Nat.pow_add]]
  let X := (s.toNat * 2 ^ f.eBits + e.toNat) * 2 ^ f.mBits + m.toNat
  change X * 2 ^ f.pad / (2 ^ f.mBits * 2 ^ f.pad) % 2 ^ f.eBits = e.toNat
  rw [Nat.mul_div_mul_right X (2 ^ f.mBits) (Nat.two_pow_pos f.pad)]
  have hX : X = m.toNat + (s.toNat * 2 ^ f.eBits + e.toNat) * 2 ^ f.mBits := by
    dsimp [X]
    ring
  rw [hX, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt m.isLt]
  simp only [Nat.zero_add]
  have hY : s.toNat * 2 ^ f.eBits + e.toNat = e.toNat + s.toNat * 2 ^ f.eBits := by ring
  rw [hY, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt e.isLt]

theorem signField_pack_pad (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    (f.signField (f.pack s e m)).toNat = s.toNat := by
  rw [signField_toNat_eq_pad, pack_toNat]
  let K := 2 ^ (f.eBits + f.mBits + f.pad)
  have hwidth : f.width - 1 = f.eBits + f.mBits + f.pad := by
    unfold Format.width
    omega
  rw [hwidth]
  have hKpos : 0 < K := Nat.two_pow_pos _
  have hs : s.toNat < 2 := by simpa using s.isLt
  have he : e.toNat < 2 ^ f.eBits := e.isLt
  have hm : m.toNat < 2 ^ f.mBits := m.isLt
  let B := 2 ^ (f.mBits + f.pad)
  let C := 2 ^ f.pad
  have hB : B = 2 ^ f.mBits * C := by
    dsimp [B, C]
    rw [Nat.pow_add]
  have hA : K = 2 ^ f.eBits * B := by
    dsimp [K, B]
    rw [show f.eBits + f.mBits + f.pad = f.eBits + (f.mBits + f.pad) by omega,
      Nat.pow_add]
  have hterm2 : e.toNat * B ≤ K - B := by
    have hle : e.toNat * B ≤ (2 ^ f.eBits - 1) * B :=
      Nat.mul_le_mul_right _ (by omega)
    have heq : (2 ^ f.eBits - 1) * B = K - B := by
      rw [Nat.sub_mul, Nat.one_mul, ← hA]
    omega
  have hterm3 : m.toNat * C ≤ B - C := by
    have hle : m.toNat * C ≤ (2 ^ f.mBits - 1) * C :=
      Nat.mul_le_mul_right _ (by omega)
    have heq : (2 ^ f.mBits - 1) * C = B - C := by
      rw [Nat.sub_mul, Nat.one_mul, ← hB]
    omega
  have hCpos : 0 < C := Nat.two_pow_pos _
  have hBleK : B ≤ K := by
    rw [hA]
    exact Nat.le_mul_of_pos_left B (Nat.two_pow_pos _)
  have hBC : C ≤ B := by
    rw [hB]
    exact Nat.le_mul_of_pos_left C (Nat.two_pow_pos _)
  have hrest : e.toNat * B + m.toNat * C < K := by
    have hle : e.toNat * B + m.toNat * C ≤ (K - B) + (B - C) :=
      Nat.add_le_add hterm2 hterm3
    have hlt : (K - B) + (B - C) < K := by omega
    omega
  have hsplit : s.toNat * 2 ^ (f.eBits + f.mBits + f.pad) +
      e.toNat * 2 ^ (f.mBits + f.pad) + m.toNat * 2 ^ f.pad =
      (e.toNat * B + m.toNat * C) + s.toNat * K := by
    dsimp [K, B, C]
    ring
  rw [hsplit, Nat.shiftRight_eq_div_pow]
  change ((e.toNat * B + m.toNat * C) + s.toNat * K) / K % 2 = s.toNat
  rw [Nat.add_mul_div_right _ _ hKpos]
  rw [Nat.div_eq_of_lt hrest]
  simp only [Nat.zero_add]
  rw [Nat.mod_eq_of_lt hs]

theorem stripPadFormat_valid (f : Format) (hf : f.Valid) :
    (stripPadFormat f).Valid := hf

theorem stripPadWord_signField (f : Format) (x : BitVec f.width) :
    (stripPadFormat f).signField (stripPadWord f x) = f.signField x := by
  apply BitVec.toNat_inj.mp
  dsimp [stripPadWord]
  exact signField_pack_pad (stripPadFormat f) (f.signField x) (f.expField x) (f.manField x)

theorem stripPadWord_expField (f : Format) (x : BitVec f.width) :
    (stripPadFormat f).expField (stripPadWord f x) = f.expField x := by
  apply BitVec.toNat_inj.mp
  dsimp [stripPadWord]
  exact expField_pack_pad (stripPadFormat f) (f.signField x) (f.expField x) (f.manField x)

theorem stripPadWord_manField (f : Format) (x : BitVec f.width) :
    (stripPadFormat f).manField (stripPadWord f x) = f.manField x := by
  apply BitVec.toNat_inj.mp
  dsimp [stripPadWord]
  exact manField_pack_pad (stripPadFormat f) (f.signField x) (f.expField x) (f.manField x)

theorem toFloatFormat_stripPadFormat (f : Format) (hf : f.Valid) :
    toFloatFormat (stripPadFormat f) (stripPadFormat_valid f hf) = toFloatFormat f hf := rfl

theorem toModel_stripPadWord (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    toModel f hf x = toModel (stripPadFormat f) (stripPadFormat_valid f hf) (stripPadWord f x) := by
  unfold toModel
  change Model.ofFields (toFloatFormat f hf) ((f.signField x).getLsbD 0)
      (f.expField x).toNat (f.manField x).toNat =
    Model.ofFields (toFloatFormat f hf)
      (((stripPadFormat f).signField (stripPadWord f x)).getLsbD 0)
      ((stripPadFormat f).expField (stripPadWord f x)).toNat
      ((stripPadFormat f).manField (stripPadWord f x)).toNat
  rw [stripPadWord_signField f x, stripPadWord_expField f x, stripPadWord_manField f x]
  rfl

theorem stripPad_isNaN (f : Format) (x : BitVec f.width) :
    f.isNaN x = (stripPadFormat f).isNaN (stripPadWord f x) := by
  simp only [Format.isNaN]
  rw [stripPadWord_expField, stripPadWord_manField]
  simp [stripPadFormat]
  rfl

theorem stripPad_isInf (f : Format) (x : BitVec f.width) :
    f.isInf x = (stripPadFormat f).isInf (stripPadWord f x) := by
  simp only [Format.isInf]
  rw [stripPadWord_expField, stripPadWord_manField]
  simp [stripPadFormat]
  rfl

theorem stripPad_isZero (f : Format) (x : BitVec f.width) :
    f.isZero x = (stripPadFormat f).isZero (stripPadWord f x) := by
  simp only [Format.isZero]
  rw [stripPadWord_expField, stripPadWord_manField]
  simp [stripPadFormat]

theorem stripPad_isSNaN (f : Format) (x : BitVec f.width) :
    f.isSNaN x = (stripPadFormat f).isSNaN (stripPadWord f x) := by
  simp only [Format.isSNaN]
  rw [stripPad_isNaN, stripPadWord_manField]
  simp [stripPadFormat]

theorem stripPad_isFiniteNonzeroB (f : Format) (x : BitVec f.width) :
    f.isFiniteNonzeroB x = (stripPadFormat f).isFiniteNonzeroB (stripPadWord f x) := by
  simp only [Format.isFiniteNonzeroB]
  rw [stripPad_isZero, stripPad_isInf, stripPad_isNaN]

theorem signField_pack_eq (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    f.signField (f.pack s e m) = s := by
  apply BitVec.toNat_inj.mp
  exact signField_pack_pad f s e m

theorem expField_pack_eq (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    f.expField (f.pack s e m) = e := by
  apply BitVec.toNat_inj.mp
  exact expField_pack_pad f s e m

theorem manField_pack_eq (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    f.manField (f.pack s e m) = m := by
  apply BitVec.toNat_inj.mp
  exact manField_pack_pad f s e m

theorem stripPad_magnitudeUnits (f : Format) (x : BitVec f.width) :
    FAddV3.magnitudeUnits f x =
      FAddV3.magnitudeUnits (stripPadFormat f) (stripPadWord f x) := by
  unfold FAddV3.magnitudeUnits
  rw [stripPadWord_expField, stripPadWord_manField]
  simp [stripPadFormat]

theorem stripPad_signedUnits (f : Format) (x : BitVec f.width) :
    FAddV3.signedUnits f x =
      FAddV3.signedUnits (stripPadFormat f) (stripPadWord f x) := by
  unfold FAddV3.signedUnits
  rw [stripPadWord_signField, stripPad_magnitudeUnits]

theorem stripPad_exactSum (f : Format) (a b : BitVec f.width) :
    FAddV3.exactSum f a b =
      FAddV3.exactSum (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) := by
  unfold FAddV3.exactSum
  rw [stripPad_signedUnits f a, stripPad_signedUnits f b]

theorem stripPad_operandSign (f : Format) (x : BitVec f.width) :
    FAddV3.operandSign f x =
      FAddV3.operandSign (stripPadFormat f) (stripPadWord f x) := by
  unfold FAddV3.operandSign
  rw [stripPadWord_signField]

theorem stripPad_resultZeroSign (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FAddV3.resultZeroSign f a b rm =
      FAddV3.resultZeroSign (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm := by
  unfold FAddV3.resultZeroSign
  rw [stripPad_operandSign f a, stripPad_operandSign f b]

theorem stripPad_resultSign (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FAddV3.resultSign f a b rm =
      FAddV3.resultSign (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm := by
  unfold FAddV3.resultSign
  rw [stripPad_exactSum f a b, stripPad_resultZeroSign f a b rm]

theorem stripPad_resultMagnitude (f : Format) (a b : BitVec f.width) :
    FAddV3.resultMagnitude f a b =
      FAddV3.resultMagnitude (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) := by
  unfold FAddV3.resultMagnitude
  rw [stripPad_exactSum f a b]

theorem stripPad_specU (f : Format) (a b : BitVec f.width) :
    FAddV3.specU f a b =
      FAddV3.specU (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) := by
  unfold FAddV3.specU
  rw [stripPad_resultMagnitude f a b]
  simp [stripPadFormat]

theorem stripPad_specQ (f : Format) (a b : BitVec f.width) :
    FAddV3.specQ f a b =
      FAddV3.specQ (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) := by
  unfold FAddV3.specQ
  rw [stripPad_resultMagnitude f a b, stripPad_specU f a b]

theorem stripPad_specR (f : Format) (a b : BitVec f.width) :
    FAddV3.specR f a b =
      FAddV3.specR (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) := by
  unfold FAddV3.specR
  rw [stripPad_resultMagnitude f a b, stripPad_specU f a b]

theorem stripPad_specExp (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FAddV3.specExp f a b rm =
      FAddV3.specExp (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm := by
  unfold FAddV3.specExp
  rw [stripPad_resultMagnitude f a b, stripPad_resultSign f a b rm]
  simp [FAddV3.roundExp, stripPadFormat]
  rfl

theorem stripPad_specMant (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FAddV3.specMant f a b rm =
      FAddV3.specMant (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm := by
  unfold FAddV3.specMant
  rw [stripPad_resultMagnitude f a b, stripPad_resultSign f a b rm]
  simp [FAddV3.roundMant, stripPadFormat]
  rfl

theorem stripPad_specResult_signField (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.signField (FAddV3.spec f a b rm) =
      (stripPadFormat f).signField
        (FAddV3.spec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm) := by
  unfold FAddV3.spec
  rw [signField_pack_eq, signField_pack_eq, stripPad_resultSign f a b rm]

theorem stripPad_specResult_expField (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.expField (FAddV3.spec f a b rm) =
      (stripPadFormat f).expField
        (FAddV3.spec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm) := by
  unfold FAddV3.spec
  rw [expField_pack_eq, expField_pack_eq, stripPad_specExp f a b rm]
  simp [stripPadFormat]

theorem stripPad_specResult_manField (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.manField (FAddV3.spec f a b rm) =
      (stripPadFormat f).manField
        (FAddV3.spec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm) := by
  unfold FAddV3.spec
  rw [manField_pack_eq, manField_pack_eq, stripPad_specMant f a b rm]
  simp [stripPadFormat]

theorem stripPad_qNaN_signField (f : Format) :
    f.signField (FAddV4.qNaN f) =
      (stripPadFormat f).signField (FAddV4.qNaN (stripPadFormat f)) := by
  unfold FAddV4.qNaN
  rw [signField_pack_eq, signField_pack_eq]

theorem stripPad_qNaN_expField (f : Format) :
    f.expField (FAddV4.qNaN f) =
      (stripPadFormat f).expField (FAddV4.qNaN (stripPadFormat f)) := by
  unfold FAddV4.qNaN
  rw [expField_pack_eq, expField_pack_eq]
  simp [stripPadFormat]

theorem stripPad_qNaN_manField (f : Format) :
    f.manField (FAddV4.qNaN f) =
      (stripPadFormat f).manField (FAddV4.qNaN (stripPadFormat f)) := by
  unfold FAddV4.qNaN
  rw [manField_pack_eq, manField_pack_eq]
  simp [stripPadFormat]

theorem stripPad_inf_signField (f : Format) (sign : Bool) :
    f.signField (FAddV4.inf f sign) =
      (stripPadFormat f).signField (FAddV4.inf (stripPadFormat f) sign) := by
  unfold FAddV4.inf
  rw [signField_pack_eq, signField_pack_eq]

theorem stripPad_inf_expField (f : Format) (sign : Bool) :
    f.expField (FAddV4.inf f sign) =
      (stripPadFormat f).expField (FAddV4.inf (stripPadFormat f) sign) := by
  unfold FAddV4.inf
  rw [expField_pack_eq, expField_pack_eq]
  simp [stripPadFormat]

theorem stripPad_inf_manField (f : Format) (sign : Bool) :
    f.manField (FAddV4.inf f sign) =
      (stripPadFormat f).manField (FAddV4.inf (stripPadFormat f) sign) := by
  unfold FAddV4.inf
  rw [manField_pack_eq, manField_pack_eq]
  simp [stripPadFormat]

theorem stripPad_zero_signField (f : Format) (sign : Bool) :
    f.signField (FAddV4.zero f sign) =
      (stripPadFormat f).signField (FAddV4.zero (stripPadFormat f) sign) := by
  unfold FAddV4.zero
  rw [signField_pack_eq, signField_pack_eq]

theorem stripPad_zero_expField (f : Format) (sign : Bool) :
    f.expField (FAddV4.zero f sign) =
      (stripPadFormat f).expField (FAddV4.zero (stripPadFormat f) sign) := by
  unfold FAddV4.zero
  rw [expField_pack_eq, expField_pack_eq]
  simp [stripPadFormat]

theorem stripPad_zero_manField (f : Format) (sign : Bool) :
    f.manField (FAddV4.zero f sign) =
      (stripPadFormat f).manField (FAddV4.zero (stripPadFormat f) sign) := by
  unfold FAddV4.zero
  rw [manField_pack_eq, manField_pack_eq]
  simp [stripPadFormat]

theorem stripPad_maxFinite_signField (f : Format) (sign : Bool) :
    f.signField (FAddV4.maxFinite f sign) =
      (stripPadFormat f).signField (FAddV4.maxFinite (stripPadFormat f) sign) := by
  unfold FAddV4.maxFinite
  rw [signField_pack_eq, signField_pack_eq]

theorem stripPad_maxFinite_expField (f : Format) (sign : Bool) :
    f.expField (FAddV4.maxFinite f sign) =
      (stripPadFormat f).expField (FAddV4.maxFinite (stripPadFormat f) sign) := by
  unfold FAddV4.maxFinite
  rw [expField_pack_eq, expField_pack_eq]
  simp [stripPadFormat]

theorem stripPad_maxFinite_manField (f : Format) (sign : Bool) :
    f.manField (FAddV4.maxFinite f sign) =
      (stripPadFormat f).manField (FAddV4.maxFinite (stripPadFormat f) sign) := by
  unfold FAddV4.maxFinite
  rw [manField_pack_eq, manField_pack_eq]
  simp [stripPadFormat]

theorem stripPad_overflowResult_signField (f : Format) (sign : Bool)
    (rm : RoundingMode) :
    f.signField (FAddV4.overflowResult f sign rm) =
      (stripPadFormat f).signField
        (FAddV4.overflowResult (stripPadFormat f) sign rm) := by
  unfold FAddV4.overflowResult
  split_ifs <;> first | rw [stripPad_inf_signField] | rw [stripPad_maxFinite_signField]

theorem stripPad_overflowResult_expField (f : Format) (sign : Bool)
    (rm : RoundingMode) :
    f.expField (FAddV4.overflowResult f sign rm) =
      (stripPadFormat f).expField
        (FAddV4.overflowResult (stripPadFormat f) sign rm) := by
  unfold FAddV4.overflowResult
  split_ifs <;> first | rw [stripPad_inf_expField] | rw [stripPad_maxFinite_expField]

theorem stripPad_overflowResult_manField (f : Format) (sign : Bool)
    (rm : RoundingMode) :
    f.manField (FAddV4.overflowResult f sign rm) =
      (stripPadFormat f).manField
        (FAddV4.overflowResult (stripPadFormat f) sign rm) := by
  unfold FAddV4.overflowResult
  split_ifs <;> first | rw [stripPad_inf_manField] | rw [stripPad_maxFinite_manField]

theorem stripPad_copyOperand_signField (f : Format) (x : BitVec f.width) :
    f.signField (FAddV4.copyOperand f x) =
      (stripPadFormat f).signField
        (FAddV4.copyOperand (stripPadFormat f) (stripPadWord f x)) := by
  unfold FAddV4.copyOperand
  rw [signField_pack_eq, signField_pack_eq, stripPadWord_signField]

theorem stripPad_copyOperand_expField (f : Format) (x : BitVec f.width) :
    f.expField (FAddV4.copyOperand f x) =
      (stripPadFormat f).expField
        (FAddV4.copyOperand (stripPadFormat f) (stripPadWord f x)) := by
  unfold FAddV4.copyOperand
  rw [expField_pack_eq, expField_pack_eq, stripPadWord_expField]

theorem stripPad_copyOperand_manField (f : Format) (x : BitVec f.width) :
    f.manField (FAddV4.copyOperand f x) =
      (stripPadFormat f).manField
        (FAddV4.copyOperand (stripPadFormat f) (stripPadWord f x)) := by
  unfold FAddV4.copyOperand
  rw [manField_pack_eq, manField_pack_eq, stripPadWord_manField]

theorem stripPadFormat_eBits (f : Format) : (stripPadFormat f).eBits = f.eBits := rfl
theorem stripPadFormat_mBits (f : Format) : (stripPadFormat f).mBits = f.mBits := rfl

theorem stripPad_finiteSpec_signField (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.signField (FAddV4.finiteSpec f a b rm) =
      (stripPadFormat f).signField
        (FAddV4.finiteSpec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm) := by
  unfold FAddV4.finiteSpec
  dsimp only
  rw [stripPad_specExp f a b rm]
  rw [stripPadFormat_eBits]
  by_cases h : FAddV3.specExp (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm >
      2 ^ f.eBits - 2
  · simp only [h, if_true]
    rw [stripPad_resultSign f a b rm]
    exact stripPad_overflowResult_signField f
      (FAddV3.resultSign (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm) rm
  · simp only [h, if_false]
    exact stripPad_specResult_signField f a b rm

theorem stripPad_finiteSpec_expField (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.expField (FAddV4.finiteSpec f a b rm) =
      (stripPadFormat f).expField
        (FAddV4.finiteSpec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm) := by
  unfold FAddV4.finiteSpec
  dsimp only
  rw [stripPad_specExp f a b rm]
  rw [stripPadFormat_eBits]
  by_cases h : FAddV3.specExp (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm >
      2 ^ f.eBits - 2
  · simp only [h, if_true]
    rw [stripPad_resultSign f a b rm]
    exact stripPad_overflowResult_expField f
      (FAddV3.resultSign (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm) rm
  · simp only [h, if_false]
    exact stripPad_specResult_expField f a b rm

theorem stripPad_finiteSpec_manField (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.manField (FAddV4.finiteSpec f a b rm) =
      (stripPadFormat f).manField
        (FAddV4.finiteSpec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm) := by
  unfold FAddV4.finiteSpec
  dsimp only
  rw [stripPad_specExp f a b rm]
  rw [stripPadFormat_eBits]
  by_cases h : FAddV3.specExp (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm >
      2 ^ f.eBits - 2
  · simp only [h, if_true]
    rw [stripPad_resultSign f a b rm]
    exact stripPad_overflowResult_manField f
      (FAddV3.resultSign (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm) rm
  · simp only [h, if_false]
    exact stripPad_specResult_manField f a b rm

theorem stripPad_select_fields (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (finite : BitVec f.width)
    (finite0 : BitVec (stripPadFormat f).width)
    (hS : f.signField finite = (stripPadFormat f).signField finite0)
    (hE : f.expField finite = (stripPadFormat f).expField finite0)
    (hM : f.manField finite = (stripPadFormat f).manField finite0) :
    f.signField (FAddV4.select f a b rm finite) =
        (stripPadFormat f).signField
          (FAddV4.select (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm finite0) ∧
    f.expField (FAddV4.select f a b rm finite) =
        (stripPadFormat f).expField
          (FAddV4.select (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm finite0) ∧
    f.manField (FAddV4.select f a b rm finite) =
        (stripPadFormat f).manField
          (FAddV4.select (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm finite0) := by
  unfold FAddV4.select
  dsimp only
  rw [← stripPad_isNaN f a, ← stripPad_isNaN f b,
    ← stripPad_isInf f a, ← stripPad_isInf f b,
    ← stripPad_isZero f a, ← stripPad_isZero f b,
    stripPadWord_signField f a, stripPadWord_signField f b]
  by_cases h1 : (f.isNaN a || f.isNaN b) = true
  · simp only [h1, if_true]
    exact ⟨stripPad_qNaN_signField f, stripPad_qNaN_expField f, stripPad_qNaN_manField f⟩
  · have h1f : (f.isNaN a || f.isNaN b) = false := by
      cases h : (f.isNaN a || f.isNaN b) <;> simp_all
    simp only [h1f, if_false]
    by_cases h2 : (f.isInf a && f.isInf b) = true
    · simp only [h2, if_true]
      by_cases hs : ((f.signField a).getLsbD 0 = (f.signField b).getLsbD 0)
      · simp only [hs, if_true]
        exact ⟨stripPad_inf_signField f _, stripPad_inf_expField f _, stripPad_inf_manField f _⟩
      · simp only [hs, if_false]
        exact ⟨stripPad_qNaN_signField f, stripPad_qNaN_expField f, stripPad_qNaN_manField f⟩
    · have h2f : (f.isInf a && f.isInf b) = false := by
        cases h : (f.isInf a && f.isInf b) <;> simp_all
      simp only [h2f, if_false]
      by_cases h4 : f.isInf a = true
      · simp only [h4, if_true]
        exact ⟨stripPad_inf_signField f _, stripPad_inf_expField f _, stripPad_inf_manField f _⟩
      · have h4f : f.isInf a = false := by
          cases h : f.isInf a <;> simp_all
        simp only [h4f, if_false]
        by_cases h5 : f.isInf b = true
        · simp only [h5, if_true]
          exact ⟨stripPad_inf_signField f _, stripPad_inf_expField f _, stripPad_inf_manField f _⟩
        · have h5f : f.isInf b = false := by
            cases h : f.isInf b <;> simp_all
          simp only [h5f, if_false]
          by_cases h6 : (f.isZero a && f.isZero b) = true
          · simp only [h6, if_true]
            by_cases hs : ((f.signField a).getLsbD 0 = (f.signField b).getLsbD 0)
            · simp only [hs, if_true]
              exact ⟨stripPad_zero_signField f _, stripPad_zero_expField f _,
                stripPad_zero_manField f _⟩
            · simp only [hs, if_false]
              exact ⟨stripPad_zero_signField f _, stripPad_zero_expField f _,
                stripPad_zero_manField f _⟩
          · have h6f : (f.isZero a && f.isZero b) = false := by
              cases h : (f.isZero a && f.isZero b) <;> simp_all
            simp only [h6f, if_false]
            by_cases h8 : f.isZero a = true
            · simp only [h8, if_true]
              exact ⟨stripPad_copyOperand_signField f b, stripPad_copyOperand_expField f b,
                stripPad_copyOperand_manField f b⟩
            · have h8f : f.isZero a = false := by
                cases h : f.isZero a <;> simp_all
              simp only [h8f, if_false]
              by_cases h9 : f.isZero b = true
              · simp only [h9, if_true]
                exact ⟨stripPad_copyOperand_signField f a, stripPad_copyOperand_expField f a,
                  stripPad_copyOperand_manField f a⟩
              · have h9f : f.isZero b = false := by
                  cases h : f.isZero b <;> simp_all
                simp only [h9f, if_false]
                exact ⟨hS, hE, hM⟩

theorem pack_fields_eq_self_pad (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    f.pack (f.signField (f.pack s e m)) (f.expField (f.pack s e m))
      (f.manField (f.pack s e m)) = f.pack s e m := by
  rw [signField_pack_eq, expField_pack_eq, manField_pack_eq]

theorem qNaN_repack (f : Format) :
    f.pack (f.signField (FAddV4.qNaN f)) (f.expField (FAddV4.qNaN f))
      (f.manField (FAddV4.qNaN f)) = FAddV4.qNaN f := by
  unfold FAddV4.qNaN
  exact pack_fields_eq_self_pad f _ _ _

theorem inf_repack (f : Format) (sign : Bool) :
    f.pack (f.signField (FAddV4.inf f sign)) (f.expField (FAddV4.inf f sign))
      (f.manField (FAddV4.inf f sign)) = FAddV4.inf f sign := by
  unfold FAddV4.inf
  exact pack_fields_eq_self_pad f _ _ _

theorem zero_repack (f : Format) (sign : Bool) :
    f.pack (f.signField (FAddV4.zero f sign)) (f.expField (FAddV4.zero f sign))
      (f.manField (FAddV4.zero f sign)) = FAddV4.zero f sign := by
  unfold FAddV4.zero
  exact pack_fields_eq_self_pad f _ _ _

theorem copyOperand_repack (f : Format) (x : BitVec f.width) :
    f.pack (f.signField (FAddV4.copyOperand f x)) (f.expField (FAddV4.copyOperand f x))
      (f.manField (FAddV4.copyOperand f x)) = FAddV4.copyOperand f x := by
  unfold FAddV4.copyOperand
  exact pack_fields_eq_self_pad f _ _ _

set_option maxHeartbeats 800000 in
-- The nested select-branch proof needs a higher heartbeat limit because field
-- projections unfold deeply across all branch cases.
theorem select_repack (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (finite : BitVec f.width)
    (hfinite : f.pack (f.signField finite) (f.expField finite) (f.manField finite) = finite) :
    f.pack (f.signField (FAddV4.select f a b rm finite))
      (f.expField (FAddV4.select f a b rm finite))
      (f.manField (FAddV4.select f a b rm finite)) = FAddV4.select f a b rm finite := by
  unfold FAddV4.select
  dsimp only
  by_cases h1 : (f.isNaN a || f.isNaN b) = true
  · simp only [h1, ite_true]
    exact qNaN_repack f
  · have h1f : (f.isNaN a || f.isNaN b) = false := by
      cases h : (f.isNaN a || f.isNaN b) <;> simp_all
    simp only [h1f, ite_false]
    by_cases h2 : (f.isInf a && f.isInf b) = true
    · simp only [h2, ite_true]
      by_cases hs : ((f.signField a).getLsbD 0 = (f.signField b).getLsbD 0)
      · simp only [hs, ite_true]
        exact inf_repack f _
      · simp only [hs, ite_false]
        exact qNaN_repack f
    · have h2f : (f.isInf a && f.isInf b) = false := by
        cases h : (f.isInf a && f.isInf b) <;> simp_all
      simp only [h2f, ite_false]
      by_cases h4 : f.isInf a = true
      · simp only [h4, ite_true]
        exact inf_repack f _
      · have h4f : f.isInf a = false := by
          cases h : f.isInf a <;> simp_all
        simp only [h4f, ite_false]
        by_cases h5 : f.isInf b = true
        · simp only [h5, ite_true]
          exact inf_repack f _
        · have h5f : f.isInf b = false := by
            cases h : f.isInf b <;> simp_all
          simp only [h5f, ite_false]
          by_cases h6 : (f.isZero a && f.isZero b) = true
          · simp only [h6, ite_true]
            by_cases hs : ((f.signField a).getLsbD 0 = (f.signField b).getLsbD 0)
            · simp only [hs, ite_true]
              exact zero_repack f _
            · simp only [hs, ite_false]
              exact zero_repack f _
          · have h6f : (f.isZero a && f.isZero b) = false := by
              cases h : (f.isZero a && f.isZero b) <;> simp_all
            simp only [h6f, ite_false]
            by_cases h8 : f.isZero a = true
            · simp only [h8, ite_true]
              exact copyOperand_repack f b
            · have h8f : f.isZero a = false := by
                cases h : f.isZero a <;> simp_all
              simp only [h8f, ite_false]
              by_cases h9 : f.isZero b = true
              · simp only [h9, ite_true]
                exact copyOperand_repack f a
              · have h9f : f.isZero b = false := by
                  cases h : f.isZero b <;> simp_all
                simp only [h9f, ite_false]
                exact hfinite

theorem maxFinite_repack (f : Format) (sign : Bool) :
    f.pack (f.signField (FAddV4.maxFinite f sign))
      (f.expField (FAddV4.maxFinite f sign))
      (f.manField (FAddV4.maxFinite f sign)) = FAddV4.maxFinite f sign := by
  unfold FAddV4.maxFinite
  exact pack_fields_eq_self_pad f _ _ _

theorem overflowResult_repack (f : Format) (sign : Bool) (rm : RoundingMode) :
    f.pack (f.signField (FAddV4.overflowResult f sign rm))
      (f.expField (FAddV4.overflowResult f sign rm))
      (f.manField (FAddV4.overflowResult f sign rm)) =
        FAddV4.overflowResult f sign rm := by
  unfold FAddV4.overflowResult
  split_ifs <;> simp [inf_repack, maxFinite_repack]

theorem FAddV3_spec_repack (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.pack (f.signField (FAddV3.spec f a b rm))
      (f.expField (FAddV3.spec f a b rm))
      (f.manField (FAddV3.spec f a b rm)) = FAddV3.spec f a b rm := by
  unfold FAddV3.spec
  exact pack_fields_eq_self_pad f _ _ _

theorem finiteSpec_repack (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.pack (f.signField (FAddV4.finiteSpec f a b rm))
      (f.expField (FAddV4.finiteSpec f a b rm))
      (f.manField (FAddV4.finiteSpec f a b rm)) = FAddV4.finiteSpec f a b rm := by
  unfold FAddV4.finiteSpec
  dsimp only
  by_cases h : FAddV3.specExp f a b rm > 2 ^ f.eBits - 2
  · simp only [h, ite_true]
    exact overflowResult_repack f _ rm
  · simp only [h, ite_false]
    exact FAddV3_spec_repack f a b rm

theorem FAddV4_spec_repack (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.pack (f.signField (FAddV4.spec f a b rm))
      (f.expField (FAddV4.spec f a b rm))
      (f.manField (FAddV4.spec f a b rm)) = FAddV4.spec f a b rm := by
  unfold FAddV4.spec
  exact select_repack f a b rm (FAddV4.finiteSpec f a b rm) (finiteSpec_repack f a b rm)

theorem FAddV5_specResult_repack (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.pack (f.signField (FAddV5.specResult f a b rm))
      (f.expField (FAddV5.specResult f a b rm))
      (f.manField (FAddV5.specResult f a b rm)) = FAddV5.specResult f a b rm := by
  simpa [FAddV5.specResult] using FAddV4_spec_repack f a b rm

theorem pack_toNat_stripPad (f : Format) (s : BitVec 1) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    (f.pack s e m).toNat =
      ((stripPadFormat f).pack s e m).toNat * 2 ^ f.pad := by
  have h0 : ((stripPadFormat f).pack s e m).toNat =
      s.toNat * 2 ^ (f.eBits + f.mBits) + e.toNat * 2 ^ f.mBits + m.toNat := by
    simpa [stripPadFormat] using
      pack_toNat_pad0 (stripPadFormat f) (by rfl) s e m
  rw [pack_toNat, h0]
  rw [show f.eBits + f.mBits + f.pad = (f.eBits + f.mBits) + f.pad by omega,
    Nat.pow_add, Nat.pow_add]
  ring

theorem stripPad_finiteSpec_fields (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    (f.signField (FAddV4.finiteSpec f a b rm) =
        (stripPadFormat f).signField
          (FAddV4.finiteSpec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm)) ∧
      (f.expField (FAddV4.finiteSpec f a b rm) =
        (stripPadFormat f).expField
          (FAddV4.finiteSpec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm)) ∧
      (f.manField (FAddV4.finiteSpec f a b rm) =
        (stripPadFormat f).manField
          (FAddV4.finiteSpec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm)) :=
  ⟨stripPad_finiteSpec_signField f a b rm, stripPad_finiteSpec_expField f a b rm,
    stripPad_finiteSpec_manField f a b rm⟩

theorem stripPad_FAddV4Spec_fields (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    (f.signField (FAddV4.spec f a b rm) =
        (stripPadFormat f).signField
          (FAddV4.spec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm)) ∧
      (f.expField (FAddV4.spec f a b rm) =
        (stripPadFormat f).expField
          (FAddV4.spec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm)) ∧
      (f.manField (FAddV4.spec f a b rm) =
        (stripPadFormat f).manField
          (FAddV4.spec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm)) := by
  unfold FAddV4.spec
  exact stripPad_select_fields f a b rm (FAddV4.finiteSpec f a b rm)
    (FAddV4.finiteSpec (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm)
    (stripPad_finiteSpec_signField f a b rm)
    (stripPad_finiteSpec_expField f a b rm)
    (stripPad_finiteSpec_manField f a b rm)

theorem stripPad_specResult_fields (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    (f.signField (FAddV5.specResult f a b rm) =
        (stripPadFormat f).signField
          (FAddV5.specResult (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm)) ∧
      (f.expField (FAddV5.specResult f a b rm) =
        (stripPadFormat f).expField
          (FAddV5.specResult (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm)) ∧
      (f.manField (FAddV5.specResult f a b rm) =
        (stripPadFormat f).manField
          (FAddV5.specResult (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm)) := by
  simpa [FAddV5.specResult] using stripPad_FAddV4Spec_fields f a b rm

theorem toNat_stripPadWord_of_repack (f : Format) (x : BitVec f.width)
    (hx : f.pack (f.signField x) (f.expField x) (f.manField x) = x) :
    x.toNat = (stripPadWord f x).toNat * 2 ^ f.pad := by
  have h := pack_toNat_stripPad f (f.signField x) (f.expField x) (f.manField x)
  rw [hx] at h
  exact h

theorem specResult_stripPadWord (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FAddV5.specResult (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm =
      stripPadWord f (FAddV5.specResult f a b rm) := by
  let x := FAddV5.specResult f a b rm
  let x0 := FAddV5.specResult (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm
  have hx0 : x0 = (stripPadFormat f).pack ((stripPadFormat f).signField x0)
      ((stripPadFormat f).expField x0) ((stripPadFormat f).manField x0) :=
    (FAddV5_specResult_repack (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm).symm
  have hfields := stripPad_specResult_fields f a b rm
  have hS : f.signField x = (stripPadFormat f).signField x0 := hfields.1
  have hE : f.expField x = (stripPadFormat f).expField x0 := hfields.2.1
  have hM : f.manField x = (stripPadFormat f).manField x0 := hfields.2.2
  calc
    x0 = (stripPadFormat f).pack ((stripPadFormat f).signField x0)
        ((stripPadFormat f).expField x0) ((stripPadFormat f).manField x0) := hx0
    _ = (stripPadFormat f).pack (f.signField x) (f.expField x) (f.manField x) := by
      rw [← hS, ← hE, ← hM]
    _ = stripPadWord f x := rfl

theorem stripPad_specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FAddV5.specFlags f a b rm =
      FAddV5.specFlags (stripPadFormat f) (stripPadWord f a) (stripPadWord f b) rm := by
  unfold FAddV5.specFlags
  dsimp only
  rw [stripPad_isFiniteNonzeroB f a, stripPad_isFiniteNonzeroB f b,
    stripPad_isSNaN f a, stripPad_isSNaN f b,
    stripPad_isInf f a, stripPad_isInf f b,
    ← stripPadWord_signField f a, ← stripPadWord_signField f b,
    stripPad_specExp f a b rm, stripPad_specR f a b,
    stripPadFormat_eBits]

theorem resultAgreesPad_of_resultAgrees_stripPadWord (f : Format)
    (hf : f.Valid) (ours : BitVec f.width) (ref : Model (toFloatFormat f hf))
    (hx : f.pack (f.signField ours) (f.expField ours) (f.manField ours) = ours)
    (h : resultAgrees (stripPadFormat f) (toFloatFormat f hf)
      (stripPadWord f ours) ref) :
    resultAgreesPad f (toFloatFormat f hf) ours ref := by
  have hnan : f.isNaN ours = (stripPadFormat f).isNaN (stripPadWord f ours) :=
    stripPad_isNaN f ours
  have htoNat : ours.toNat = (stripPadWord f ours).toNat * 2 ^ f.pad :=
    toNat_stripPadWord_of_repack f ours hx
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨by rw [hnan]; exact h1, h2⟩
  · refine Or.inr ⟨?_, h2, ?_⟩
    · rw [hnan]; exact h1
    · rw [htoNat, h3]

theorem final_pad (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) :
    resultAgreesPad f (toFloatFormat f hf) (FAddV5 f a b rm tm).1
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).value ∧
    toIEEEStatus (FAddV5 f a b rm tm).2 =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
  let f0 := stripPadFormat f
  let hf0 := stripPadFormat_valid f hf
  let a0 := stripPadWord f a
  let b0 := stripPadWord f b
  have hma : toModel f hf a = toModel f0 hf0 a0 := toModel_stripPadWord f hf a
  have hmb : toModel f hf b = toModel f0 hf0 b0 := toModel_stripPadWord f hf b
  have h0 := final_pad0 f0 hf0 (by rfl) a0 b0 rm tm
  rw [← hma, ← hmb] at h0
  obtain ⟨h0res, h0flags⟩ := h0
  rw [FAddV5_correct f0 hf0 a0 b0 rm tm] at h0res h0flags
  dsimp [f0, a0, b0] at h0res h0flags
  rw [FAddV5.spec] at h0res h0flags
  rw [specResult_stripPadWord f a b rm] at h0res
  have h0res' : resultAgrees (stripPadFormat f) (toFloatFormat f hf)
      (stripPadWord f (FAddV5.specResult f a b rm))
      ((Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).value) := h0res
  have hpad_res := resultAgreesPad_of_resultAgrees_stripPadWord f hf
    (FAddV5.specResult f a b rm)
    ((Model.add (toModel f hf a) (toModel f hf b)
      (mode := toIEEEMode rm) (status := true)).value)
    (FAddV5_specResult_repack f a b rm) h0res'
  have h0flags' : toIEEEStatus (FAddV5.specFlags (stripPadFormat f)
      (stripPadWord f a) (stripPadWord f b) rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := h0flags
  have hflags : toIEEEStatus (FAddV5.specFlags f a b rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status := by
    rw [stripPad_specFlags f a b rm]
    exact h0flags'
  rw [FAddV5_correct f hf a b rm tm]
  change resultAgreesPad f (toFloatFormat f hf) (FAddV5.specResult f a b rm)
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).value ∧
    toIEEEStatus (FAddV5.specFlags f a b rm) =
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm) (status := true)).status
  exact ⟨hpad_res, hflags⟩

theorem final_pad_value (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    resultAgreesPad f (toFloatFormat f hf) (FAddV5 f a b rm tm).1
      (Model.add (toModel f hf a) (toModel f hf b)
        (mode := toIEEEMode rm)) := by
  have h := (final_pad f hf a b rm tm).1
  rwa [Model.value_add] at h

theorem final_pad_plain (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    resultAgreesPad f (toFloatFormat f hf) (FAddV5 f a b rm tm).1
        (Model.add (toModel f hf a) (toModel f hf b)
          (mode := toIEEEMode rm)) ∧
      toIEEEStatus (FAddV5 f a b rm tm).2 =
        (Model.add (toModel f hf a) (toModel f hf b)
          (mode := toIEEEMode rm) (status := true)).status :=
  ⟨final_pad_value f hf a b rm tm, (final_pad f hf a b rm tm).2⟩

end FAddV5IEEE
