import Fpu.FMul.Proof.FMulV5Proof
import Fpu.FMul.Spec.FMulV5SpecFloatLib
import Fpu.FAdd.Proof.FAddV5ProofFloatLib
import Lean.Elab.Tactic.Omega
import FloatLib.Floats.Formats.BinaryInterchange.Operations.FormatOf.Homogeneous

set_option linter.style.longFile 0

/-!
# FMulV5 against FloatLib's IEEE-754 specification

This file proves the formal IEEE-754 conformance of FMulV5 against FloatLib.
The mapping and the generic rounding lemmas from the FAddV5 FloatLib proof are
reused.  For finite nonzero operands the exact product is
`M * 2^(E - 2*mBits)` where `M = FMulV3.specM` and `E = FMulV3.specE`; the
proof normalizes this dyadic to the `mBits`-bit product grid and connects it to
FloatLib's `Model.mul`.  Special values and zero operands are discharged by
classification, and the flags are compared through FloatLib's
`dyadicRoundingStatus`.

The final theorems state result agreement and exception-status equality for
all valid formats (including padding), all inputs, all five rounding modes,
and both tininess modes.  Since FloatLib detects tininess after rounding, the
general theorem says that underflow is FloatLib's underflow for `tm = after`,
while for `tm = before` it is the exact-product-before-rounding tininess
condition conjoined with inexactness.
-/

namespace FMulV5IEEE

open Fpu
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## Generic quotient-rounding helpers -/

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
    simp [hr0, hne]
  · by_cases hlt : r < 2 ^ (u - 1)
    · have h2lt : 2 * r < 2 ^ u := by omega
      have hcond : ¬ (2 ^ (u - 1) < r ∨ (r = 2 ^ (u - 1) ∧ q % 2 = 1)) := by omega
      simp [hr0, h2lt, hcond]
    · by_cases heq : r = 2 ^ (u - 1)
      · have h2notlt : ¬ 2 * r < 2 ^ u := by omega
        have h2notgt : ¬ 2 ^ u < 2 * r := by omega
        simp [heq, hpow]
        by_cases hparity : q % 2 = 0
        · simp [hparity]
        · have hodd : q % 2 = 1 := by omega
          simp [hodd]
      · have hgt : 2 ^ (u - 1) < r := by omega
        have h2notlt : ¬ 2 * r < 2 ^ u := by omega
        have h2gt : 2 ^ u < 2 * r := by omega
        have hcond : 2 ^ (u - 1) < r ∨ (r = 2 ^ (u - 1) ∧ q % 2 = 1) := by omega
        simp [hr0, h2notlt, h2gt, hcond]

private theorem roundQuot_nearestAway_eq (q r u : Nat) (hu : 0 < u) (_hr : r < 2 ^ u) :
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

/-- `roundQuot` at an arbitrary binary shift equals `roundIncrement` on the
quotient and remainder.  Unlike the FAddV5 helper, the shift need not be
`log2 V - mBits`. -/
private theorem roundQuot_eq_roundIncrement_any (V u : Nat) (sign : Bool)
    (rm : Fpu.RoundingMode) :
    Model.Policy.roundQuot (toIEEEMode rm).toRoundingMode sign 0 V (2 ^ u)
      = V / 2 ^ u +
        FAddV3.roundIncrement rm sign (V / 2 ^ u) (V % 2 ^ u) u := by
  by_cases hu0 : u = 0
  · subst u
    cases rm <;>
      simp [Model.Policy.roundQuot, FAddV3.roundIncrement,
        FAddV3.roundIncrementBool, Nat.mod_one]
  · have hu : 0 < u := Nat.pos_of_ne_zero hu0
    let q := V / 2 ^ u
    let r := V % 2 ^ u
    have hr : r < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos _)
    unfold toIEEEMode FAddV5IEEE.toIEEEMode
    cases rm
    · simp only [Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      simp only [beq_iff_eq, decide_eq_true_eq]
      rw [roundQuot_nearest_eq q r u hu hr]
    · simp only [Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      simp only [beq_iff_eq]
      simp
    · simp only [Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      simp only [beq_iff_eq]
      rw [roundQuot_up_eq q r sign]
      simp [Bool.and_eq_true, decide_eq_true_eq, q, r]
    · simp only [Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      simp only [beq_iff_eq]
      rw [roundQuot_down_eq q r sign]
      simp [Bool.and_eq_true, decide_eq_true_eq, q, r]
    · simp only [Model.IEEERoundingMode.toRoundingMode, Model.Policy.roundQuot,
        FAddV3.roundIncrement, FAddV3.roundIncrementBool]
      simp only [beq_iff_eq, decide_eq_true_eq]
      rw [roundQuot_nearestAway_eq q r u hu hr]

/-! ## Normalized significand/exponent of a finite nonzero operand -/

/-- The left shift used by `FMulV3.specM` when the operand is subnormal. -/
private def operandShift (f : Format) (x : BitVec f.width) : Nat :=
  if FMulV3.specIsSubnormal f (f.expField x) (f.manField x) then
    f.mBits - Nat.log2 (f.manField x).toNat
  else 0

private theorem operandShift_eq (f : Format) (x : BitVec f.width) :
    operandShift f x =
      if FMulV3.isSubnormalField f (f.expField x) (f.manField x) then
        FMulV3.manLeftShiftOf f (f.manField x)
      else 0 := by
  unfold operandShift FMulV3.manLeftShiftOf FMulV3.isSubnormalField FMulV3.specIsSubnormal
  by_cases h0 : (f.expField x).toNat = 0
  · by_cases hm : (f.manField x).toNat = 0
    · simp [h0, hm]
    · simp [h0, hm]
  · simp [h0]

private theorem normMan_eq_dyadic_scale (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (d : FloatLib.Numerics.Dyadic)
    (hd : Model.toDyadic? (toModel f hf x) = some d)
    (hx : f.isFiniteNonzeroB x = true) :
    FMulV3.normMan f (f.expField x) (f.manField x) =
      d.significand * 2 ^ operandShift f x := by
  have hzeroM : Model.isZero (toModel f hf x) = false := by
    rw [FAddV5IEEE.isZero_toModel]
    exact FAddV5IEEE.isFiniteNonzeroB_not_zero f x hx
  have hdne : d.significand ≠ 0 :=
    Model.significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hd hzeroM
  have hExpM := FAddV5IEEE.expField_toModel f hf x
  have hFracM := FAddV5IEEE.fracField_toModel f hf x
  have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
  have hfracw := FAddV5IEEE.fracWidth_toFloatFormat f hf
  rcases Model.toDyadic?_some_cases hd with hzero | hsub | hnorm
  · exact absurd hzero.1 hdne
  · rcases hsub with ⟨heM, hfMne, hsig, hexp⟩
    have he0 : (f.expField x).toNat = 0 := by rw [← hExpM]; exact heM
    have hmne : (f.manField x).toNat ≠ 0 := by rw [← hFracM]; exact hfMne
    have hspec : FMulV3.specIsSubnormal f (f.expField x) (f.manField x) = true := by
      unfold FMulV3.specIsSubnormal
      simp [he0, hmne]
    have hsh : operandShift f x = f.mBits - Nat.log2 (f.manField x).toNat := by
      unfold operandShift
      simp [hspec]
    have hsig' : d.significand = (f.manField x).toNat := by
      rw [hsig, ← hFracM]
    unfold FMulV3.normMan
    simp only [hspec, ite_true]
    rw [hsig', hsh]
  · rcases hnorm with ⟨heMne, hsig, hexp⟩
    have hene : (f.expField x).toNat ≠ 0 := by rw [← hExpM]; exact heMne
    have hspec : FMulV3.specIsSubnormal f (f.expField x) (f.manField x) = false := by
      unfold FMulV3.specIsSubnormal
      simp [hene]
    have hsh : operandShift f x = 0 := by
      unfold operandShift
      simp [hspec]
    have hsig' : d.significand = 2 ^ f.mBits + (f.manField x).toNat := by
      rw [hsig, hfracw, Model.pow2_eq_two_pow, ← hFracM]
    unfold FMulV3.normMan
    simp only [hspec, Bool.false_eq_true, ite_false, hsh, pow_zero, mul_one]
    exact hsig'.symm

private theorem normExp_eq_dyadic_scale (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (d : FloatLib.Numerics.Dyadic)
    (hd : Model.toDyadic? (toModel f hf x) = some d)
    (hx : f.isFiniteNonzeroB x = true) :
    FMulV3.normExp f (f.expField x) (f.manField x) =
      d.exponent + (f.mBits : Int) - (operandShift f x : Int) := by
  have hzeroM : Model.isZero (toModel f hf x) = false := by
    rw [FAddV5IEEE.isZero_toModel]
    exact FAddV5IEEE.isFiniteNonzeroB_not_zero f x hx
  have hdne : d.significand ≠ 0 :=
    Model.significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hd hzeroM
  have hExpM := FAddV5IEEE.expField_toModel f hf x
  have hFracM := FAddV5IEEE.fracField_toModel f hf x
  have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
  have hbias := FAddV5IEEE.exponentBias_toFloatFormat f hf
  have hfracw := FAddV5IEEE.fracWidth_toFloatFormat f hf
  rcases Model.toDyadic?_some_cases hd with hzero | hsub | hnorm
  · exact absurd hzero.1 hdne
  · rcases hsub with ⟨heM, hfMne, hsig, hexp⟩
    have he0 : (f.expField x).toNat = 0 := by rw [← hExpM]; exact heM
    have hmne : (f.manField x).toNat ≠ 0 := by rw [← hFracM]; exact hfMne
    have hspec : FMulV3.specIsSubnormal f (f.expField x) (f.manField x) = true := by
      unfold FMulV3.specIsSubnormal
      simp [he0, hmne]
    have hsh : operandShift f x = f.mBits - Nat.log2 (f.manField x).toNat := by
      unfold operandShift
      simp [hspec]
    unfold FMulV3.normExp
    simp only [hspec, ite_true]
    rw [hexp, hmin, hsh]
    ring
  · rcases hnorm with ⟨heMne, hsig, hexp⟩
    have hene : (f.expField x).toNat ≠ 0 := by rw [← hExpM]; exact heMne
    have hspec : FMulV3.specIsSubnormal f (f.expField x) (f.manField x) = false := by
      unfold FMulV3.specIsSubnormal
      simp [hene]
    have hsh : operandShift f x = 0 := by
      unfold operandShift
      simp [hspec]
    unfold FMulV3.normExp
    simp only [hspec, Bool.false_eq_true, ite_false, hsh, Int.ofNat_zero, sub_zero]
    rw [hexp, hbias, hfracw, hExpM]
    simp only [Int.ofNat_eq_natCast]
    omega

/-! ## Exact product represented on the normalized product grid -/

private theorem toNat_sub_neg_toNat (x : Int) :
    (x.toNat : Int) - ((-x).toNat : Int) = x := by
  by_cases h : 0 ≤ x
  · have hx : (x.toNat : Int) = x := Int.toNat_of_nonneg h
    have hneg : (-x).toNat = 0 := by
      apply Int.toNat_of_nonpos
      omega
    rw [hx, hneg]
    simp
  · have hx0 : x.toNat = 0 := by
      apply Int.toNat_of_nonpos
      omega
    have hneg : ((-x).toNat : Int) = -x := Int.toNat_of_nonneg (by omega)
    rw [hx0, hneg]
    simp

private theorem specSign_eq_dyadic (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2) :
    FMulV3.specSign f a b = Bool.xor d1.negative d2.negative := by
  have h1 := FAddV5IEEE.negative_eq_signField f hf a d1 hd1
  have h2 := FAddV5IEEE.negative_eq_signField f hf b d2 hd2
  rw [FMulV3.specSign, ← h1, ← h2]

private theorem specM_eq_dyadic_scale (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true) :
    FMulV3.specM f a b =
      (d1.significand * d2.significand) * 2 ^ (operandShift f a + operandShift f b) := by
  have h1 := normMan_eq_dyadic_scale f hf a d1 hd1 ha
  have h2 := normMan_eq_dyadic_scale f hf b d2 hd2 hb
  unfold FMulV3.specM
  rw [h1, h2, Nat.pow_add]
  ring

private theorem specE_eq_dyadic_scale (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true) :
    FMulV3.specE f a b =
      d1.exponent + d2.exponent + 2 * (f.mBits : Int) -
        ((operandShift f a + operandShift f b : Nat) : Int) := by
  have h1 := normExp_eq_dyadic_scale f hf a d1 hd1 ha
  have h2 := normExp_eq_dyadic_scale f hf b d2 hd2 hb
  unfold FMulV3.specE
  rw [h1, h2]
  push_cast
  ring

private theorem specM_ne_zero (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true) :
    FMulV3.specM f a b ≠ 0 := by
  have hzeroA : Model.isZero (toModel f hf a) = false := by
    rw [FAddV5IEEE.isZero_toModel]
    exact FAddV5IEEE.isFiniteNonzeroB_not_zero f a ha
  have hzeroB : Model.isZero (toModel f hf b) = false := by
    rw [FAddV5IEEE.isZero_toModel]
    exact FAddV5IEEE.isFiniteNonzeroB_not_zero f b hb
  have hd1ne : d1.significand ≠ 0 :=
    Model.significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hd1 hzeroA
  have hd2ne : d2.significand ≠ 0 :=
    Model.significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hd2 hzeroB
  rw [specM_eq_dyadic_scale f hf a b d1 d2 hd1 hd2 ha hb]
  apply Nat.mul_ne_zero
  · exact Nat.mul_ne_zero hd1ne hd2ne
  · exact Nat.ne_of_gt (Nat.two_pow_pos _)

private theorem roundDyadic_mul_eq_normalized (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        { negative := Bool.xor d1.negative d2.negative,
          significand := d1.significand * d2.significand,
          exponent := d1.exponent + d2.exponent } =
      Model.Internal.Directed.roundDyadic (toFloatFormat f hf) (toIEEEMode rm)
        { negative := FMulV3.specSign f a b,
          significand := FMulV3.specM f a b,
          exponent := FMulV3.specE f a b - 2 * (f.mBits : Int) } := by
  let fl := toFloatFormat f hf
  let k := operandShift f a + operandShift f b
  let mag := d1.significand * d2.significand
  let diff : Int := d1.exponent + d2.exponent - fl.minSubnormalExponent
  let Ep := k + diff.toNat
  let Em := k + (-diff).toNat
  have hEpEm : (Ep : Int) - (Em : Int) = diff := by
    dsimp [Ep, Em]
    push_cast
    have h := toNat_sub_neg_toNat diff
    omega
  have hEp : k ≤ Ep := by dsimp [Ep]; omega
  have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
  have hshift := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundDyadic_shiftLeft
    fl (toIEEEMode rm) (Bool.xor d1.negative d2.negative) mag Ep Em k hEp
  have hM := specM_eq_dyadic_scale f hf a b d1 d2 hd1 hd2 ha hb
  have hE := specE_eq_dyadic_scale f hf a b d1 d2 hd1 hd2 ha hb
  have hsign := specSign_eq_dyadic f hf a b d1 d2 hd1 hd2
  have hLHSsig : mag <<< k = FMulV3.specM f a b := by
    dsimp [mag, k]
    rw [Nat.shiftLeft_eq, hM]
  have hRHSexp : (Ep : Int) - (Em : Int) + fl.minSubnormalExponent =
      d1.exponent + d2.exponent := by
    rw [hEpEm]; dsimp [diff, fl]
    omega
  have hEpEmk : (Ep : Int) - (k : Int) - (Em : Int) = diff - (k : Int) := by
    omega
  have hsubcast : ((Ep - k : Nat) : Int) = (Ep : Int) - (k : Int) := by
    have h := Nat.sub_add_cancel hEp
    have h' : ((Ep - k : Nat) : Int) + (k : Int) = (Ep : Int) := by exact_mod_cast h
    omega
  have hLHSexp : ((Ep - k : Nat) : Int) - (Em : Int) + fl.minSubnormalExponent =
      FMulV3.specE f a b - 2 * (f.mBits : Int) := by
    calc
      ((Ep - k : Nat) : Int) - (Em : Int) + fl.minSubnormalExponent
          = diff - (k : Int) + fl.minSubnormalExponent := by rw [hsubcast, hEpEmk]
      _ = d1.exponent + d2.exponent - (k : Int) := by
        dsimp [diff]
        omega
      _ = FMulV3.specE f a b - 2 * (f.mBits : Int) := by
        rw [hE]
        dsimp [k]
        push_cast
        ring
  -- rewrite the two endpoints of the shift theorem
  have hshift' := hshift
  have hleft : (⟨FMulV3.specSign f a b, FMulV3.specM f a b,
      FMulV3.specE f a b - 2 * (f.mBits : Int)⟩ : FloatLib.Numerics.Dyadic) =
      ⟨Bool.xor d1.negative d2.negative, mag <<< k,
        ((Ep - k : Nat) : Int) - (Em : Int) + fl.minSubnormalExponent⟩ := by
    rw [hsign, hLHSsig, hLHSexp]
  have hright : (⟨Bool.xor d1.negative d2.negative, mag,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic) =
      ⟨Bool.xor d1.negative d2.negative, mag,
        (Ep : Int) - (Em : Int) + fl.minSubnormalExponent⟩ := by
    rw [hRHSexp]
  have hnorm : Model.Internal.Directed.roundDyadic fl (toIEEEMode rm)
      ⟨FMulV3.specSign f a b, FMulV3.specM f a b,
        FMulV3.specE f a b - 2 * (f.mBits : Int)⟩ =
      Model.Internal.Directed.roundDyadic fl (toIEEEMode rm)
        ⟨Bool.xor d1.negative d2.negative, mag, d1.exponent + d2.exponent⟩ := by
    rw [hleft, hright]
    exact hshift'
  exact hnorm.symm

private theorem specM_log2_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    2 * f.mBits ≤ Nat.log2 (FMulV3.specM f a b) ∧
      Nat.log2 (FMulV3.specM f a b) ≤ 2 * f.mBits + 1 := by
  have hA := FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)
  have hB := FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)
  have hMge : 2 ^ (2 * f.mBits) ≤ FMulV3.specM f a b := by
    unfold FMulV3.specM
    rw [show 2 * f.mBits = f.mBits + f.mBits by omega, Nat.pow_add]
    exact Nat.mul_le_mul hA.1 hB.1
  have hMlt : FMulV3.specM f a b < 2 ^ (2 * f.mBits + 2) := by
    unfold FMulV3.specM
    have hBpos : 0 < FMulV3.normMan f (f.expField b) (f.manField b) :=
      lt_of_lt_of_le (Nat.two_pow_pos _) hB.1
    have h1 : FMulV3.normMan f (f.expField a) (f.manField a) *
        FMulV3.normMan f (f.expField b) (f.manField b) <
        2 ^ (f.mBits + 1) * FMulV3.normMan f (f.expField b) (f.manField b) :=
      Nat.mul_lt_mul_of_pos_right hA.2 hBpos
    have h2 : 2 ^ (f.mBits + 1) * FMulV3.normMan f (f.expField b) (f.manField b) <
        2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) :=
      Nat.mul_lt_mul_of_pos_left hB.2 (Nat.two_pow_pos _)
    have h3 := lt_trans h1 h2
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) = 2 ^ (2 * f.mBits + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rwa [hpow] at h3
  have hMne : FMulV3.specM f a b ≠ 0 := by
    have := Nat.le_trans (Nat.two_pow_pos (2 * f.mBits)) hMge
    omega
  constructor
  · exact (Nat.le_log2 hMne).mpr hMge
  · by_contra h
    have hpow : 2 ^ (2 * f.mBits + 2) ≤ 2 ^ Nat.log2 (FMulV3.specM f a b) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hle := Nat.log2_self_le hMne
    omega

private theorem spec_shift_arith (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    let M := FMulV3.specM f a b
    let D : Int := FMulV3.specE f a b - (f.eMin : Int) - f.mBits
    let Ep := D.toNat
    let Em := (-D).toNat
    let t := (FMulV3.specK f a b - f.eMin).toNat
    t = Nat.log2 M + 1 + Ep - (Em + f.mBits + 1) ∧
      Ep - (t + Em) = 0 ∧
      t + Em - Ep = FMulV3.specS f a b := by
  let M := FMulV3.specM f a b
  let D : Int := FMulV3.specE f a b - (f.eMin : Int) - f.mBits
  let Ep := D.toNat
  let Em := (-D).toNat
  let t := (FMulV3.specK f a b - f.eMin).toNat
  let l := Nat.log2 M
  let S : Nat := FMulV3.specS f a b
  have hD : (Ep : Int) - (Em : Int) = D := toNat_sub_neg_toNat D
  have hlog := specM_log2_bounds f hf a b
  have hlog' : 2 * f.mBits ≤ l ∧ l ≤ 2 * f.mBits + 1 := by
    simpa [M, l] using hlog
  have hKdef : FMulV3.specK f a b =
      FMulV3.specE f a b + (l : Int) - 2 * (f.mBits : Int) := by
    dsimp [FMulV3.specK, M, l]
    ring
  have hSdef : S = if f.eMin ≤ FMulV3.specK f a b then l - f.mBits
      else ((f.mBits : Int) + f.eMin - FMulV3.specE f a b).toNat := by
    dsimp [S, FMulV3.specS, M, l]
  by_cases hnormal : f.eMin ≤ FMulV3.specK f a b
  · have hS : S = l - f.mBits := by rw [hSdef]; simp [hnormal]
    have hKnonneg : 0 ≤ FMulV3.specK f a b - f.eMin := by omega
    have ht : (t : Int) = FMulV3.specK f a b - f.eMin :=
      Int.toNat_of_nonneg hKnonneg
    have hlge : (f.mBits : Int) ≤ (l : Int) := by
      have hml : f.mBits ≤ l := by omega
      exact_mod_cast hml
    have hDlo : D ≤ (t : Int) := by
      rw [ht, hKdef]
      dsimp [D]
      omega
    have hEp_le : Ep ≤ t + Em := by
      have hcast : (Ep : Int) ≤ (t : Int) + (Em : Int) := by omega
      exact_mod_cast hcast
    have hcast1 : ((t + Em - Ep : Nat) : Int) = (l : Int) - f.mBits := by
      rw [Nat.cast_sub hEp_le]
      push_cast
      rw [ht]
      rw [hKdef]
      omega
    have hEq1 : t + Em - Ep = S := by
      have hcast : ((t + Em - Ep : Nat) : Int) = (S : Int) := by
        rw [hS, hcast1, Nat.cast_sub (by omega : f.mBits ≤ l)]
      exact_mod_cast hcast
    have hEp_sub : Ep - (t + Em) = 0 := by
      apply Nat.sub_eq_zero_of_le
      exact hEp_le
    refine ⟨?_, hEp_sub, hEq1⟩
    have hAle : Em + f.mBits + 1 ≤ l + 1 + Ep := by
      have ht0 : (0 : Int) ≤ (t : Int) := by positivity
      have hcast : (Em : Int) + (f.mBits : Int) + 1 ≤
          (l : Int) + 1 + (Ep : Int) := by
        rw [ht] at ht0
        dsimp [D] at hD
        rw [hKdef] at ht0
        omega
      exact_mod_cast hcast
    have hcastT : ((l + 1 + Ep - (Em + f.mBits + 1) : Nat) : Int) = (t : Int) := by
      rw [Nat.cast_sub hAle]
      push_cast
      rw [ht]
      rw [hKdef]
      omega
    exact_mod_cast hcastT.symm
  · have hlt : FMulV3.specK f a b < f.eMin := by omega
    have hSsub : S = ((f.mBits : Int) + f.eMin - FMulV3.specE f a b).toNat := by
      rw [hSdef]; simp [hnormal]
    have ht0 : t = 0 := by
      dsimp [t]
      apply Int.toNat_of_nonpos
      omega
    have hDneg : D < 0 := by
      have hlge : 2 * f.mBits ≤ l := by omega
      dsimp [D]
      rw [hKdef] at hlt
      omega
    have hEp0 : Ep = 0 := by
      dsimp [Ep]
      apply Int.toNat_of_nonpos
      omega
    have hEmEq : (Em : Int) = -D := by
      dsimp [Em]
      exact Int.toNat_of_nonneg (by omega)
    have hSposInt : 0 ≤ (f.mBits : Int) + f.eMin - FMulV3.specE f a b := by
      dsimp [D] at hDneg
      omega
    have hEmS : Em = S := by
      rw [hSsub]
      dsimp [Em]
      congr 1
      dsimp [D]
      omega
    have hEp_le : Ep ≤ t + Em := by omega
    have hEq1 : t + Em - Ep = S := by omega
    have hEp_sub : Ep - (t + Em) = 0 := by omega
    refine ⟨?_, hEp_sub, hEq1⟩
    have hzero : l + 1 + Ep ≤ Em + f.mBits + 1 := by
      have hcast : (l : Int) + 1 + (Ep : Int) ≤
          (Em : Int) + (f.mBits : Int) + 1 := by
        dsimp [D] at hDneg
        rw [hKdef] at hlt
        have hEm : (Em : Int) = -D := hEmEq
        omega
      exact_mod_cast hcast
    rw [Nat.sub_eq_zero_of_le hzero]
    exact ht0

/-! ## Bit formula for rounding the exact product -/

private theorem roundDyadic_mul_normalized_bits (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    let fl := toFloatFormat f hf
    let M := FMulV3.specM f a b
    let sign := FMulV3.specSign f a b
    let E := FMulV3.specE f a b
    let K := FMulV3.specK f a b
    let D : Int := E - (f.eMin : Int) - f.mBits
    let Ep := D.toNat
    let Em := (-D).toNat
    let t := (K - f.eMin).toNat
    let q' := FMulV3.specQAfter f a b rm
    (Model.Internal.Directed.roundDyadic fl (toIEEEMode rm)
        ⟨sign, M, E - 2 * (f.mBits : Int)⟩).toNatBits =
      if q' = 0 then FloatLib.Floats.Formats.BinaryInterchange.KernelPath.zeroWord fl sign
      else if t * 2 ^ f.mBits + q' ≤
          FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite fl then
        (if sign then 2 ^ (f.eBits + f.mBits) else 0) +
          (t * 2 ^ f.mBits + q')
      else
        FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundOverflowWord
          fl (toIEEEMode rm) sign := by
  let fl := toFloatFormat f hf
  let M := FMulV3.specM f a b
  let sign := FMulV3.specSign f a b
  let E := FMulV3.specE f a b
  let K := FMulV3.specK f a b
  let D : Int := E - (f.eMin : Int) - f.mBits
  let Ep := D.toNat
  let Em := (-D).toNat
  let t := (K - f.eMin).toNat
  let S := FMulV3.specS f a b
  let q' := FMulV3.specQAfter f a b rm
  have hMne : M ≠ 0 := specM_ne_zero f hf a b d1 d2 hd1 hd2 ha hb
  have hArith := spec_shift_arith f hf a b
  dsimp only at hArith
  rcases hArith with ⟨ht_eq, hEp_sub, hS_eq⟩
  have ht_eq' : t = Nat.log2 M + 1 + Ep - (Em + f.mBits + 1) := by
    simpa [t, M, D, Ep, Em] using ht_eq
  have hEp_sub' : Ep - (t + Em) = 0 := by
    simpa [t, D, Ep, Em] using hEp_sub
  have hS_eq' : t + Em - Ep = S := by
    simpa [t, D, Ep, Em, S] using hS_eq
  have hD : (Ep : Int) - (Em : Int) = D := toNat_sub_neg_toNat D
  have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
  have hExp : E - 2 * (f.mBits : Int) =
      (Ep : Int) - (Em : Int) + fl.minSubnormalExponent := by
    rw [hD, hmin]
    dsimp [D, fl]
    ring
  have hmant : q' = Model.Policy.roundQuot (FAddV5IEEE.toIEEEMode rm).toRoundingMode
      sign 0 (M <<< (Ep - (t + Em))) (2 ^ (t + Em - Ep)) := by
    rw [hEp_sub', hS_eq']
    have hq := roundQuot_eq_roundIncrement_any M S sign rm
    simp only [Nat.shiftLeft_zero]
    change q' = Model.Policy.roundQuot (FAddV5IEEE.toIEEEMode rm).toRoundingMode
      sign 0 M (2 ^ S)
    rw [hq]
    simp [q', S, M, sign, FMulV3.specQAfter, FMulV3.specQ, FMulV3.specR]
  let p : FloatLib.Numerics.Dyadic := ⟨sign, M, E - 2 * (f.mBits : Int)⟩
  let p' : FloatLib.Numerics.Dyadic :=
    ⟨sign, M, (Ep : Int) - (Em : Int) + fl.minSubnormalExponent⟩
  have hp : p = p' := by
    dsimp [p, p']
    congr 1
  have hbits := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundDyadic_bits
    fl (FAddV5IEEE.toIEEEMode rm) 0 sign M Ep Em hMne t q' ht_eq' hmant
  change (Model.Internal.Directed.roundDyadic fl (toIEEEMode rm) p).toNatBits = _
  rw [hp]
  exact hbits

private theorem roundDyadic_mul_bits (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    let fl := toFloatFormat f hf
    let M := FMulV3.specM f a b
    let sign := FMulV3.specSign f a b
    let E := FMulV3.specE f a b
    let K := FMulV3.specK f a b
    let t := (K - f.eMin).toNat
    let q' := FMulV3.specQAfter f a b rm
    (Model.Internal.Directed.roundDyadic fl (toIEEEMode rm)
        ⟨Bool.xor d1.negative d2.negative,
          d1.significand * d2.significand,
          d1.exponent + d2.exponent⟩).toNatBits =
      if q' = 0 then FloatLib.Floats.Formats.BinaryInterchange.KernelPath.zeroWord fl sign
      else if t * 2 ^ f.mBits + q' ≤
          FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite fl then
        (if sign then 2 ^ (f.eBits + f.mBits) else 0) +
          (t * 2 ^ f.mBits + q')
      else
        FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundOverflowWord
          fl (toIEEEMode rm) sign := by
  let fl := toFloatFormat f hf
  let M := FMulV3.specM f a b
  let sign := FMulV3.specSign f a b
  let E := FMulV3.specE f a b
  let K := FMulV3.specK f a b
  let t := (K - f.eMin).toNat
  let q' := FMulV3.specQAfter f a b rm
  have hnorm := roundDyadic_mul_eq_normalized f hf a b d1 d2 hd1 hd2 ha hb rm
  have hbits := roundDyadic_mul_normalized_bits f hf a b d1 d2 hd1 hd2 ha hb rm
  dsimp only at hnorm hbits
  dsimp only
  rw [hnorm]
  exact hbits

/-! ## Rounding quotient and packed significand identities -/

private theorem specS_normal_eq (f : Format) (a b : BitVec f.width)
    (h : f.eMin ≤ FMulV3.specK f a b) :
    FMulV3.specS f a b = Nat.log2 (FMulV3.specM f a b) - f.mBits := by
  unfold FMulV3.specS
  simp [h]

private theorem specS_sub_eq (f : Format) (a b : BitVec f.width)
    (h : ¬ f.eMin ≤ FMulV3.specK f a b) :
    FMulV3.specS f a b =
      ((f.mBits : Int) + f.eMin - FMulV3.specE f a b).toNat := by
  unfold FMulV3.specS
  simp [h]

private theorem specM_ge_two_mul (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    2 ^ (2 * f.mBits) ≤ FMulV3.specM f a b := by
  have hA := FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)
  have hB := FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)
  unfold FMulV3.specM
  rw [show 2 * f.mBits = f.mBits + f.mBits by omega, Nat.pow_add]
  exact Nat.mul_le_mul hA.1 hB.1

private theorem specM_ne_zero_any (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) : FMulV3.specM f a b ≠ 0 := by
  have hge := specM_ge_two_mul f hf a b
  have hpos := Nat.two_pow_pos (2 * f.mBits)
  omega

private theorem specQ_bounds_normal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (h : f.eMin ≤ FMulV3.specK f a b) :
    2 ^ f.mBits ≤ FMulV3.specQ f a b ∧
      FMulV3.specQ f a b < 2 ^ (f.mBits + 1) := by
  let M := FMulV3.specM f a b
  have hlog := specM_log2_bounds f hf a b
  have hS := specS_normal_eq f a b h
  have hMge : 2 ^ f.mBits ≤ M := by
    have hge := specM_ge_two_mul f hf a b
    have hpow : 2 ^ f.mBits ≤ 2 ^ (2 * f.mBits) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans hpow (by simpa [M] using hge)
  have hb := FAddV5IEEE.log2_sub_div_bounds M f.mBits hMge
  unfold FMulV3.specQ
  rw [hS]
  simpa [M] using hb

private theorem specQ_lt_sub (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (h : ¬ f.eMin ≤ FMulV3.specK f a b) :
    FMulV3.specQ f a b < 2 ^ f.mBits := by
  let M := FMulV3.specM f a b
  let l := Nat.log2 M
  let S := FMulV3.specS f a b
  have hlog' : 2 * f.mBits ≤ l ∧ l ≤ 2 * f.mBits + 1 := by
    simpa [M, l] using specM_log2_bounds f hf a b
  have hKdef : FMulV3.specK f a b =
      FMulV3.specE f a b + (l : Int) - 2 * (f.mBits : Int) := by
    dsimp [FMulV3.specK, l, M]
    ring
  have hSsub := specS_sub_eq f a b h
  have hSge : l - f.mBits + 1 ≤ S := by
    have hRHS : S = ((f.mBits : Int) + f.eMin - FMulV3.specE f a b).toNat := by
      simpa [S] using hSsub
    rw [hRHS]
    have hlt : FMulV3.specK f a b ≤ f.eMin - 1 := by omega
    rw [hKdef] at hlt
    have hcast : (f.mBits : Int) + f.eMin - FMulV3.specE f a b ≥
        (l : Int) - (f.mBits : Int) + 1 := by omega
    have hnonneg : 0 ≤ (f.mBits : Int) + f.eMin - FMulV3.specE f a b := by omega
    have hAeq : ((l - f.mBits + 1 : Nat) : Int) =
        (l : Int) - (f.mBits : Int) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : f.mBits ≤ l)]
      push_cast
      rfl
    have hcastInt : ((l - f.mBits + 1 : Nat) : Int) ≤
        (((f.mBits : Int) + f.eMin - FMulV3.specE f a b).toNat : Int) := by
      rw [Int.toNat_of_nonneg hnonneg, hAeq]
      exact hcast
    exact_mod_cast hcastInt
  have hMlt : M < 2 ^ (l + 1) := by
    dsimp [l]
    exact Nat.lt_log2_self
  have hpowle : 2 ^ (l + 1) ≤ 2 ^ (f.mBits + S) := by
    apply Nat.pow_le_pow_right (by decide)
    omega
  unfold FMulV3.specQ
  change M / 2 ^ S < 2 ^ f.mBits
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S)]
  calc
    M < 2 ^ (l + 1) := hMlt
    _ ≤ 2 ^ (f.mBits + S) := hpowle
    _ = 2 ^ f.mBits * 2 ^ S := by rw [Nat.pow_add]

private theorem specQAfter_eq_q_add_inc (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FMulV3.specQAfter f a b rm =
      FMulV3.specQ f a b + FAddV3.roundIncrement rm (FMulV3.specSign f a b)
        (FMulV3.specQ f a b) (FMulV3.specR f a b) (FMulV3.specS f a b) := rfl

private theorem specMant_lt (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    FMulV3.specMant f a b rm < 2 ^ f.mBits := by
  let q := FMulV3.specQ f a b
  let r := FMulV3.specR f a b
  let S := FMulV3.specS f a b
  let inc := FAddV3.roundIncrement rm (FMulV3.specSign f a b) q r S
  let q' := FMulV3.specQAfter f a b rm
  have hq' : q' = q + inc := specQAfter_eq_q_add_inc f a b rm
  have hinc : inc ≤ 1 :=
    FAddV5IEEE.roundIncrement_le_one rm (FMulV3.specSign f a b) q r S
  unfold FMulV3.specMant
  change (if f.eMin ≤ FMulV3.specK f a b then
      (if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits)
    else (if q' = 2 ^ f.mBits then 0 else q')) < 2 ^ f.mBits
  by_cases h : f.eMin ≤ FMulV3.specK f a b
  · simp only [h, ite_true]
    have hqb := specQ_bounds_normal f hf a b h
    have hqge : 2 ^ f.mBits ≤ q := by simpa [q] using hqb.1
    have hqlt : q < 2 ^ (f.mBits + 1) := by simpa [q] using hqb.2
    have hq'le : q' ≤ 2 ^ (f.mBits + 1) := by rw [hq']; omega
    have hq'ge : 2 ^ f.mBits ≤ q' := by rw [hq']; omega
    by_cases hc : q' = 2 ^ (f.mBits + 1)
    · rw [if_pos hc]
      exact Nat.two_pow_pos _
    · rw [if_neg hc]
      omega
  · simp only [h, ite_false]
    have hqlt := specQ_lt_sub f hf a b h
    have hq'le : q' ≤ 2 ^ f.mBits := by rw [hq']; omega
    by_cases hc : q' = 2 ^ f.mBits
    · rw [if_pos hc]
      exact Nat.two_pow_pos _
    · rw [if_neg hc]
      omega

private theorem specExpInt_nonneg (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) :
    0 ≤ FMulV3.specExpInt f a b rm := by
  unfold FMulV3.specExpInt
  by_cases h : f.eMin ≤ FMulV3.specK f a b
  · simp only [h, ite_true]
    have hbias : f.eMin + (f.bias : Int) = 1 := by
      unfold Format.eMin
      ring
    have hif : 0 ≤ (if FMulV3.specQAfter f a b rm = 2 ^ (f.mBits + 1) then
        (1 : Int) else 0) := by split <;> omega
    have hK : f.eMin ≤ FMulV3.specK f a b := h
    omega
  · simp only [h, ite_false]
    split <;> omega

private theorem specPacked_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    (FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
        FMulV3.specMant f a b rm =
      let t := (FMulV3.specK f a b - f.eMin).toNat
      t * 2 ^ f.mBits + FMulV3.specQAfter f a b rm := by
  dsimp only
  let K := FMulV3.specK f a b
  let t := (K - f.eMin).toNat
  let q' := FMulV3.specQAfter f a b rm
  change (FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
      FMulV3.specMant f a b rm = t * 2 ^ f.mBits + q'
  by_cases h : f.eMin ≤ FMulV3.specK f a b
  · have htcast : (t : Int) = K - f.eMin :=
      Int.toNat_of_nonneg (by dsimp [K]; omega)
    have hbias : f.eMin + (f.bias : Int) = 1 := by
      unfold Format.eMin
      ring
    have hqnormal := specQ_bounds_normal f hf a b h
    have hq' : q' = FMulV3.specQ f a b + FAddV3.roundIncrement rm
        (FMulV3.specSign f a b) (FMulV3.specQ f a b) (FMulV3.specR f a b)
        (FMulV3.specS f a b) := specQAfter_eq_q_add_inc f a b rm
    have hinc := FAddV5IEEE.roundIncrement_le_one rm (FMulV3.specSign f a b)
      (FMulV3.specQ f a b) (FMulV3.specR f a b) (FMulV3.specS f a b)
    have hqge : 2 ^ f.mBits ≤ FMulV3.specQ f a b := by simpa using hqnormal.1
    have hqlt : FMulV3.specQ f a b < 2 ^ (f.mBits + 1) := by simpa using hqnormal.2
    have hq'ge : 2 ^ f.mBits ≤ q' := by rw [hq']; omega
    unfold FMulV3.specExpInt FMulV3.specMant
    simp only [h, ite_true]
    change (K + (f.bias : Int) +
        (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0)).toNat * 2 ^ f.mBits +
        (if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits) =
      t * 2 ^ f.mBits + q'
    have hExpEq : K + (f.bias : Int) +
        (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0) =
        (t : Int) + 1 + (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0) := by
      rw [htcast]
      omega
    have hExpToNat : (K + (f.bias : Int) +
        (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0)).toNat =
        t + 1 + (if q' = 2 ^ (f.mBits + 1) then 1 else 0) := by
      rw [hExpEq]
      have hω : 0 ≤ (t : Int) + 1 +
          (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0) := by
        split <;> omega
      have hcast : ((((t : Int) + 1 +
          (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0)).toNat : Nat) : Int) =
          ((t + 1 + (if q' = 2 ^ (f.mBits + 1) then 1 else 0) : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hω]
        push_cast
        rfl
      exact_mod_cast hcast
    rw [hExpToNat]
    by_cases hc : q' = 2 ^ (f.mBits + 1)
    · simp only [hc, ite_true, ite_false]
      ring
    · simp only [hc, ite_false, Nat.add_zero]
      have hq'dec : q' = 2 ^ f.mBits + (q' - 2 ^ f.mBits) := by omega
      calc
        (t + 1) * 2 ^ f.mBits + (q' - 2 ^ f.mBits)
            = (t * 2 ^ f.mBits + 2 ^ f.mBits) + (q' - 2 ^ f.mBits) := by
              rw [Nat.add_mul, one_mul]
        _ = t * 2 ^ f.mBits + (2 ^ f.mBits + (q' - 2 ^ f.mBits)) := by
              rw [Nat.add_assoc]
        _ = t * 2 ^ f.mBits + q' := by rw [← hq'dec]
  · have ht0 : t = 0 := by
      dsimp [t, K]
      apply Int.toNat_of_nonpos
      omega
    have hq' : q' = FMulV3.specQ f a b + FAddV3.roundIncrement rm
        (FMulV3.specSign f a b) (FMulV3.specQ f a b) (FMulV3.specR f a b)
        (FMulV3.specS f a b) := specQAfter_eq_q_add_inc f a b rm
    have hqlt := specQ_lt_sub f hf a b h
    have hinc := FAddV5IEEE.roundIncrement_le_one rm (FMulV3.specSign f a b)
      (FMulV3.specQ f a b) (FMulV3.specR f a b) (FMulV3.specS f a b)
    have hq'le : q' ≤ 2 ^ f.mBits := by rw [hq']; omega
    unfold FMulV3.specExpInt FMulV3.specMant
    simp only [h, ite_false]
    rw [ht0, Nat.zero_mul, Nat.zero_add]
    change (if q' = 2 ^ f.mBits then (1 : Int) else 0).toNat * 2 ^ f.mBits +
        (if q' = 2 ^ f.mBits then 0 else q') = q'
    by_cases hc : q' = 2 ^ f.mBits
    · have hto : (if q' = 2 ^ f.mBits then (1 : Int) else 0) = 1 := by simp [hc]
      rw [hto, if_pos hc]
      simpa [hc]
    · have hto : (if q' = 2 ^ f.mBits then (1 : Int) else 0) = 0 := by simp [hc]
      rw [hto, if_neg hc]
      norm_num

private theorem zeroWord_toNat (f : Format) (hf : f.Valid) (sign : Bool) :
    (FloatLib.Floats.Formats.BinaryInterchange.KernelPath.zeroWord
        (toFloatFormat f hf) sign) =
      if sign then 2 ^ (f.eBits + f.mBits) else 0 := by
  rw [FloatLib.Floats.Formats.BinaryInterchange.KernelPath.zeroWord_eq]
  exact FAddV5IEEE.modelZero_toNat f hf sign

private theorem specQAfter_zero_imp_t_zero (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hq0 : FMulV3.specQAfter f a b rm = 0) :
    (FMulV3.specK f a b - f.eMin).toNat = 0 := by
  by_cases h : f.eMin ≤ FMulV3.specK f a b
  · have hqb := specQ_bounds_normal f hf a b h
    have hq' := specQAfter_eq_q_add_inc f a b rm
    have hinc := FAddV5IEEE.roundIncrement_le_one rm (FMulV3.specSign f a b)
      (FMulV3.specQ f a b) (FMulV3.specR f a b) (FMulV3.specS f a b)
    have hqge : 2 ^ f.mBits ≤ FMulV3.specQ f a b := by simpa using hqb.1
    have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
    rw [hq'] at hq0
    omega
  · apply Int.toNat_of_nonpos
    omega

private theorem specExpInt_le_max_of_no_overflow (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    (FMulV3.specExpInt f a b rm).toNat ≤ 2 ^ f.eBits - 2 := by
  have hnonneg := specExpInt_nonneg f hf a b rm
  have hle : FMulV3.specExpInt f a b rm ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
    omega
  have hcast : (((FMulV3.specExpInt f a b rm).toNat : Nat) : Int) =
      FMulV3.specExpInt f a b rm := Int.toNat_of_nonneg hnonneg
  have hcastLe : (((FMulV3.specExpInt f a b rm).toNat : Nat) : Int) ≤
      ((2 ^ f.eBits - 2 : Nat) : Int) := by
    rw [hcast]
    exact hle
  exact_mod_cast hcastLe

private theorem spec_toNat_eq_packed (f : Format) (hf : f.Valid) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    (FMulV3.spec f a b rm).toNat =
      (if FMulV3.specSign f a b then 2 ^ (f.eBits + f.mBits) else 0) +
        ((FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
          FMulV3.specMant f a b rm) := by
  have hExpLe := specExpInt_le_max_of_no_overflow f hf a b rm hno
  have hExpLt : (FMulV3.specExpInt f a b rm).toNat < 2 ^ f.eBits := by
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    omega
  have hMantLt := specMant_lt f hf a b rm
  unfold FMulV3.spec
  rw [FAddV5IEEE.pack_toNat_pad0 f hpad]
  change (BitVec.ofBool (FMulV3.specSign f a b)).toNat * 2 ^ (f.eBits + f.mBits) +
      (BitVec.ofNat f.eBits (FMulV3.specExp f a b rm)).toNat * 2 ^ f.mBits +
      (BitVec.ofNat f.mBits (FMulV3.specMant f a b rm)).toNat = _
  unfold FMulV3.specExp
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hExpLt,
    Nat.mod_eq_of_lt hMantLt]
  cases hs : FMulV3.specSign f a b <;> simp [hs, BitVec.toNat_ofBool] <;> ring

private theorem packed_le_maxFinite_of_no_overflow (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    (FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
        FMulV3.specMant f a b rm ≤
      FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite
        (toFloatFormat f hf) := by
  have hExp := specExpInt_le_max_of_no_overflow f hf a b rm hno
  have hMantLt := specMant_lt f hf a b rm
  have hMant : FMulV3.specMant f a b rm ≤ 2 ^ f.mBits - 1 := by omega
  rw [FAddV5IEEE.maxFinite_toFloatFormat f hf]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hExp) hMant

private theorem packed_gt_maxFinite_of_overflow (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hov : ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite
        (toFloatFormat f hf) <
      (FMulV3.specK f a b - f.eMin).toNat * 2 ^ f.mBits +
        FMulV3.specQAfter f a b rm := by
  have hnonneg := specExpInt_nonneg f hf a b rm
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  have hcastNat : (((FMulV3.specExpInt f a b rm).toNat : Nat) : Int) =
      FMulV3.specExpInt f a b rm := Int.toNat_of_nonneg hnonneg
  have hExpGe : 2 ^ f.eBits - 1 ≤ (FMulV3.specExpInt f a b rm).toNat := by
    have hcastSub : ((2 ^ f.eBits - 1 : Nat) : Int) =
        ((2 ^ f.eBits - 2 : Nat) : Int) + 1 := by
      have hEq : 2 ^ f.eBits - 1 = (2 ^ f.eBits - 2) + 1 := by omega
      exact_mod_cast hEq
    have hInt : ((2 ^ f.eBits - 1 : Nat) : Int) ≤
        ((FMulV3.specExpInt f a b rm).toNat : Int) := by
      rw [hcastNat, hcastSub]
      omega
    exact_mod_cast hInt
  have hmaxLt : FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite
      (toFloatFormat f hf) < (2 ^ f.eBits - 1) * 2 ^ f.mBits := by
    rw [FAddV5IEEE.maxFinite_toFloatFormat f hf]
    have hMpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
    have hstep : (2 ^ f.eBits - 2) * 2 ^ f.mBits + (2 ^ f.mBits - 1) <
        (2 ^ f.eBits - 1) * 2 ^ f.mBits := by
      have heq : 2 ^ f.eBits - 1 = (2 ^ f.eBits - 2) + 1 := by omega
      rw [heq, Nat.add_mul, one_mul]
      omega
    exact hstep
  have hmul : (2 ^ f.eBits - 1) * 2 ^ f.mBits ≤
      (FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits :=
    Nat.mul_le_mul_right _ hExpGe
  have hle : (FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits ≤
      (FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
        FMulV3.specMant f a b rm := Nat.le_add_right _ _
  have hpack : (FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
      FMulV3.specMant f a b rm =
      (FMulV3.specK f a b - f.eMin).toNat * 2 ^ f.mBits +
        FMulV3.specQAfter f a b rm := by
    simpa using specPacked_eq f hf a b rm
  rw [← hpack]
  exact lt_of_lt_of_le hmaxLt (le_trans hmul hle)

private theorem FMulV4.spec_eq_finiteSpec_of_finiteNonzero (f : Format)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    FMulV4.spec f a b rm = FMulV4.finiteSpec f a b rm := by
  have hza : f.isZero a = false := FAddV5IEEE.isFiniteNonzeroB_not_zero f a ha
  have hia : f.isInf a = false := FAddV5IEEE.isFiniteNonzeroB_not_inf f a ha
  have hna : f.isNaN a = false := FAddV5IEEE.isFiniteNonzeroB_not_nan f a ha
  have hzb : f.isZero b = false := FAddV5IEEE.isFiniteNonzeroB_not_zero f b hb
  have hib : f.isInf b = false := FAddV5IEEE.isFiniteNonzeroB_not_inf f b hb
  have hnb : f.isNaN b = false := FAddV5IEEE.isFiniteNonzeroB_not_nan f b hb
  simp [FMulV4.spec, FMulV4.selectSpec, hza, hia, hna, hzb, hib, hnb]

private theorem FMulV3.spec_toNat_eq_roundFormula (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    (FMulV3.spec f a b rm).toNat =
      if FMulV3.specQAfter f a b rm = 0 then
        (if FMulV3.specSign f a b then 2 ^ (f.eBits + f.mBits) else 0)
      else
        (if FMulV3.specSign f a b then 2 ^ (f.eBits + f.mBits) else 0) +
          ((FMulV3.specK f a b - f.eMin).toNat * 2 ^ f.mBits +
            FMulV3.specQAfter f a b rm) := by
  have hspec := spec_toNat_eq_packed f hf hpad a b rm hno
  have hpacked := specPacked_eq f hf a b rm
  dsimp only at hpacked
  have hbits : (if FMulV3.specSign f a b then 2 ^ (f.eBits + f.mBits) else 0) +
      (FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
      FMulV3.specMant f a b rm =
      (if FMulV3.specSign f a b then 2 ^ (f.eBits + f.mBits) else 0) +
      ((FMulV3.specK f a b - f.eMin).toNat * 2 ^ f.mBits +
        FMulV3.specQAfter f a b rm) := by
    rw [Nat.add_assoc, hpacked]
  rw [hspec]
  by_cases hq : FMulV3.specQAfter f a b rm = 0
  · have ht : (FMulV3.specK f a b - f.eMin).toNat = 0 :=
      specQAfter_zero_imp_t_zero f hf a b rm hq
    have hzero : (FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
        FMulV3.specMant f a b rm = 0 := by
      have := congrArg (fun n => n) hpacked
      rw [hq, ht] at this
      simpa using this
    have hcalc : (if FMulV3.specSign f a b then 2 ^ (f.eBits + f.mBits) else 0) +
        ((FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
          FMulV3.specMant f a b rm) =
        if FMulV3.specSign f a b then 2 ^ (f.eBits + f.mBits) else 0 := by
      rw [hzero, Nat.add_zero]
    rw [hcalc]
    simp [hq]
  · rw [if_neg hq]
    have hassoc : (if FMulV3.specSign f a b then 2 ^ (f.eBits + f.mBits) else 0) +
        (FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
        FMulV3.specMant f a b rm =
        (if FMulV3.specSign f a b then 2 ^ (f.eBits + f.mBits) else 0) +
        ((FMulV3.specExpInt f a b rm).toNat * 2 ^ f.mBits +
          FMulV3.specMant f a b rm) := by
      rw [Nat.add_assoc]
    rw [← hassoc]
    exact hbits

private theorem finiteSpec_toNat_eq_roundBits (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    (FMulV4.spec f a b rm).toNat =
      if FMulV3.specQAfter f a b rm = 0 then
        FloatLib.Floats.Formats.BinaryInterchange.KernelPath.zeroWord
          (toFloatFormat f hf) (FMulV3.specSign f a b)
      else if (FMulV3.specK f a b - f.eMin).toNat * 2 ^ f.mBits +
          FMulV3.specQAfter f a b rm ≤
          FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite
            (toFloatFormat f hf) then
        (if FMulV3.specSign f a b then 2 ^ (f.eBits + f.mBits) else 0) +
          ((FMulV3.specK f a b - f.eMin).toNat * 2 ^ f.mBits +
            FMulV3.specQAfter f a b rm)
      else
        FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundOverflowWord
          (toFloatFormat f hf) (FAddV5IEEE.toIEEEMode rm)
          (FMulV3.specSign f a b) := by
  rw [FMulV4.spec_eq_finiteSpec_of_finiteNonzero f a b ha hb rm]
  unfold FMulV4.finiteSpec
  by_cases hov : ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm
  · rw [if_pos hov]
    have hgt := packed_gt_maxFinite_of_overflow f hf a b rm hov
    have hqne : ¬ FMulV3.specQAfter f a b rm = 0 := by
      intro hq
      have ht0 := specQAfter_zero_imp_t_zero f hf a b rm hq
      rw [ht0, hq] at hgt
      simp at hgt
    have hle : ¬ (FMulV3.specK f a b - f.eMin).toNat * 2 ^ f.mBits +
        FMulV3.specQAfter f a b rm ≤
        FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite
          (toFloatFormat f hf) := by
      omega
    rw [if_neg hqne, if_neg hle]
    exact FAddV5IEEE.overflowResult_toNat_eq_roundOverflowWord f hf hpad
      (FMulV3.specSign f a b) rm
  · rw [if_neg hov]
    rw [FMulV3.spec_toNat_eq_roundFormula f hf hpad a b rm hov]
    have hlePack := packed_le_maxFinite_of_no_overflow f hf a b rm hov
    have hpack := specPacked_eq f hf a b rm
    dsimp only at hpack
    rw [hpack] at hlePack
    by_cases hq : FMulV3.specQAfter f a b rm = 0
    · have ht0 := specQAfter_zero_imp_t_zero f hf a b rm hq
      have hval : (FMulV3.specK f a b - f.eMin).toNat * 2 ^ f.mBits +
          FMulV3.specQAfter f a b rm = 0 := by
        rw [ht0, hq]
        simp
      have hcond : (FMulV3.specK f a b - f.eMin).toNat * 2 ^ f.mBits +
          FMulV3.specQAfter f a b rm ≤
          FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite
            (toFloatFormat f hf) := by
        rw [hval]
        exact Nat.zero_le _
      rw [if_pos hq, if_pos hq]
      exact (zeroWord_toNat f hf (FMulV3.specSign f a b)).symm
    · have hcond : (FMulV3.specK f a b - f.eMin).toNat * 2 ^ f.mBits +
          FMulV3.specQAfter f a b rm ≤
          FloatLib.Floats.Formats.BinaryInterchange.KernelPath.maxFinite
            (toFloatFormat f hf) := hlePack
      rw [if_neg hq, if_neg hq, if_pos hcond]

private theorem modelMul_finite_nonzero_toNat (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)).toNatBits =
      (FMulV4.spec f a b rm).toNat := by
  have hmul := FloatLib.Floats.Formats.BinaryInterchange.KernelPath.mul_of_finite
    (FAddV5IEEE.toIEEEMode rm) (toModel f hf a) (toModel f hf b)
    d1 d2 hd1 hd2
  rw [hmul]
  rw [roundDyadic_mul_bits f hf a b d1 d2 hd1 hd2 ha hb rm]
  rw [← finiteSpec_toNat_eq_roundBits f hf hpad a b d1 d2 hd1 hd2 ha hb rm]

private theorem roundIncrement_scale (rm : Fpu.RoundingMode) (sign : Bool)
    (q r u d : Nat) (hu : 1 ≤ u) :
    FAddV3.roundIncrement rm sign q (r * 2 ^ d) (u + d) =
      FAddV3.roundIncrement rm sign q r u := by
  unfold FAddV3.roundIncrement FAddV3.roundIncrementBool
  have hdpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have hpow : 2 ^ (u + d - 1) = 2 ^ (u - 1) * 2 ^ d := by
    rw [show u + d - 1 = (u - 1) + d by omega, Nat.pow_add]
  have hlt : ∀ a b : Nat, a * 2 ^ d < b * 2 ^ d ↔ a < b := fun a b =>
    Nat.mul_lt_mul_right hdpos
  have heq : ∀ a b : Nat, a * 2 ^ d = b * 2 ^ d ↔ a = b := by
    intro a b
    constructor
    · intro h
      exact Nat.mul_right_cancel hdpos h
    · intro h
      rw [h]
  have hposmul : ∀ a : Nat, 0 < a * 2 ^ d ↔ 0 < a := by
    intro a
    constructor
    · intro h
      by_contra hz
      have ha0 : a = 0 := by omega
      rw [ha0] at h
      simp at h
    · intro h
      exact Nat.mul_pos h hdpos
  rw [hpow]
  cases rm <;> simp only [hlt, heq, hposmul] <;> simp

private theorem roundExp_eq_specExp_of_D_nonneg (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode)
    (hD : 0 ≤ FMulV3.specE f a b - (f.eMin : Int) - f.mBits) :
    FAddV3.roundExp f
        (FMulV3.specM f a b <<< (FMulV3.specE f a b - (f.eMin : Int) - f.mBits).toNat)
        (FMulV3.specSign f a b) rm =
      (FMulV3.specExpInt f a b rm).toNat := by
  let M := FMulV3.specM f a b
  let l := Nat.log2 M
  let D : Int := FMulV3.specE f a b - (f.eMin : Int) - f.mBits
  let d := D.toNat
  let S := FMulV3.specS f a b
  let V := M <<< d
  have hDcast : (d : Int) = D := Int.toNat_of_nonneg hD
  have hMne : M ≠ 0 := specM_ne_zero_any f hf a b
  have hlog := specM_log2_bounds f hf a b
  have hlog' : 2 * f.mBits ≤ l ∧ l ≤ 2 * f.mBits + 1 := by simpa [M,l] using hlog
  have hm : f.mBits ≤ l := by omega
  have hKdef : FMulV3.specK f a b =
      FMulV3.specE f a b + (l : Int) - 2 * (f.mBits : Int) := by
    dsimp [FMulV3.specK, M, l]
    ring
  have hnormal : f.eMin ≤ FMulV3.specK f a b := by
    have hml : (f.mBits : Int) ≤ (l : Int) := by exact_mod_cast hm
    rw [hKdef]
    omega
  have hS : S = l - f.mBits := by
    simpa [S] using specS_normal_eq f a b hnormal
  have hVlog : Nat.log2 V = l + d := by
    dsimp [V, l]
    exact Nat.log2_shiftLeft_of_ne_zero M d hMne
  have hVge : 2 ^ f.mBits ≤ V := by
    dsimp [V]
    rw [Nat.shiftLeft_eq]
    have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hMge : M ≤ M * 2 ^ d := by
      simpa using Nat.mul_le_mul_left M hp
    have hMge2m : 2 ^ f.mBits ≤ M := by
      have hge := specM_ge_two_mul f hf a b
      have hpow : 2 ^ f.mBits ≤ 2 ^ (2 * f.mBits) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans hpow (by simpa [M] using hge)
    exact le_trans hMge2m hMge
  have hVne : V ≠ 0 := by
    have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
    omega
  have hu : Nat.log2 V - f.mBits = S + d := by
    rw [hVlog, hS]
    omega
  have hSspec : FMulV3.specS f a b = l - f.mBits := by
    simpa [S] using hS
  have hq : V / 2 ^ (Nat.log2 V - f.mBits) = FMulV3.specQ f a b := by
    rw [hVlog]
    have hu0 : l + d - f.mBits = (l - f.mBits) + d := by omega
    rw [hu0]
    unfold FMulV3.specQ
    rw [hSspec]
    dsimp [V, M]
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    rw [Nat.mul_div_mul_right _ (2 ^ (l - f.mBits)) (Nat.two_pow_pos d)]
  have hr : V % 2 ^ (Nat.log2 V - f.mBits) =
      FMulV3.specR f a b * 2 ^ d := by
    rw [hVlog]
    have hu0 : l + d - f.mBits = (l - f.mBits) + d := by omega
    rw [hu0]
    unfold FMulV3.specR
    rw [hSspec]
    dsimp [V, M]
    rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_mod_mul_right]
  have hinc : FAddV3.roundIncrement rm (FMulV3.specSign f a b)
      (V / 2 ^ (Nat.log2 V - f.mBits))
      (V % 2 ^ (Nat.log2 V - f.mBits))
      (Nat.log2 V - f.mBits) =
      FAddV3.roundIncrement rm (FMulV3.specSign f a b)
        (FMulV3.specQ f a b) (FMulV3.specR f a b) (FMulV3.specS f a b) := by
    rw [hq, hr, hu, hSspec, hS]
    exact roundIncrement_scale rm (FMulV3.specSign f a b)
      (FMulV3.specQ f a b) (FMulV3.specR f a b) (l - f.mBits) d
      (by have hm1 := hf.2; omega)
  let inc := FAddV3.roundIncrement rm (FMulV3.specSign f a b)
    (FMulV3.specQ f a b) (FMulV3.specR f a b) (FMulV3.specS f a b)
  let carry : Nat :=
    if FMulV3.specQ f a b + inc = 2 ^ (f.mBits + 1) then 1 else 0
  have hcarry : (if FMulV3.specQAfter f a b rm = 2 ^ (f.mBits + 1) then 1 else 0) = carry := by
    have hq' : FMulV3.specQAfter f a b rm = FMulV3.specQ f a b + inc :=
      specQAfter_eq_q_add_inc f a b rm
    dsimp [carry]
    rw [hq']
  have hround : FAddV3.roundExp f V (FMulV3.specSign f a b) rm =
      Nat.log2 V - f.mBits + 1 + carry := by
    unfold FAddV3.roundExp
    rw [if_neg hVne, if_neg (by omega : ¬ V < 2 ^ f.mBits)]
    dsimp only
    rw [hinc, hq]
  have hleVlog : f.mBits ≤ Nat.log2 V := by omega
  have hdiff : ((Nat.log2 V - f.mBits : Nat) : Int) =
      FMulV3.specK f a b - f.eMin := by
    rw [Nat.cast_sub hleVlog, hVlog]
    dsimp [D] at hDcast
    rw [hKdef]
    have hD' : (d : Int) = FMulV3.specE f a b - f.eMin - f.mBits := hDcast
    omega
  have hbias : f.eMin + (f.bias : Int) = 1 := by unfold Format.eMin; ring
  have hExpInt : FMulV3.specExpInt f a b rm =
      (((Nat.log2 V - f.mBits : Nat) : Int) + 1 + (carry : Int)) := by
    unfold FMulV3.specExpInt
    rw [if_pos hnormal]
    have hcond : (if FMulV3.specQAfter f a b rm = 2 ^ (f.mBits + 1) then
        (1 : Int) else 0) = (carry : Int) := by
      have hc := congrArg (fun n : Nat => (n : Int)) hcarry
      simpa using hc
    rw [hcond]
    rw [hdiff]
    omega
  have hExpIntNat : FMulV3.specExpInt f a b rm =
      ((Nat.log2 V - f.mBits + 1 + carry : Nat) : Int) := by
    rw [hExpInt]
    push_cast
    rfl
  have hToNat : (FMulV3.specExpInt f a b rm).toNat =
      Nat.log2 V - f.mBits + 1 + carry := by
    rw [hExpIntNat, Int.toNat_natCast]
  rw [hround, hToNat]

/-! ## Real values of the operand and product dyadics -/

private theorem operand_toReal_eq_norm (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (d : FloatLib.Numerics.Dyadic)
    (hd : Model.toDyadic? (toModel f hf x) = some d)
    (hx : f.isFiniteNonzeroB x = true) :
    d.toReal = (if d.negative then (-1 : ℝ) else 1) *
      (FMulV3.normMan f (f.expField x) (f.manField x) : ℝ) *
      (2 : ℝ) ^ (FMulV3.normExp f (f.expField x) (f.manField x) - f.mBits) := by
  let sh := operandShift f x
  have hM := normMan_eq_dyadic_scale f hf x d hd hx
  have hE := normExp_eq_dyadic_scale f hf x d hd hx
  have hreal : d.toReal =
      (if d.negative then (-1 : ℝ) else 1) *
        (d.significand : ℝ) * (2 : ℝ) ^ d.exponent := by
    rw [FloatLib.Numerics.Dyadic.toReal,
      FloatLib.Numerics.Dyadic.cast_signedSignificand]
  rw [hreal]
  have hM' : FMulV3.normMan f (f.expField x) (f.manField x) =
      d.significand * 2 ^ sh := by simpa [sh] using hM
  have hE' : FMulV3.normExp f (f.expField x) (f.manField x) =
      d.exponent + (f.mBits : Int) - (sh : Int) := by simpa [sh] using hE
  rw [hM', hE']
  have hp : ((d.significand * 2 ^ sh : Nat) : ℝ) =
      (d.significand : ℝ) * (2 : ℝ) ^ (sh : Int) := by
    push_cast
    rw [zpow_natCast]
  rw [hp]
  have hexp : d.exponent + (f.mBits : Int) - (sh : Int) - f.mBits =
      d.exponent - (sh : Int) := by ring
  rw [hexp]
  have hpow : (2 : ℝ) ^ (sh : Int) * (2 : ℝ) ^ (d.exponent - (sh : Int)) =
      (2 : ℝ) ^ d.exponent := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  calc
    (if d.negative then (-1 : ℝ) else 1) * (d.significand : ℝ) *
        (2 : ℝ) ^ d.exponent
        = (if d.negative then (-1 : ℝ) else 1) * (d.significand : ℝ) *
            ((2 : ℝ) ^ (sh : Int) * (2 : ℝ) ^ (d.exponent - (sh : Int))) := by
          rw [hpow]
    _ = (if d.negative then (-1 : ℝ) else 1) *
          ((d.significand : ℝ) * (2 : ℝ) ^ (sh : Int)) *
          (2 : ℝ) ^ (d.exponent - (sh : Int)) := by ring

private theorem mulRaw_toReal (d1 d2 : FloatLib.Numerics.Dyadic) :
    (⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal =
      d1.toReal * d2.toReal := by
  rw [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.toReal,
    FloatLib.Numerics.Dyadic.toReal,
    FloatLib.Numerics.Dyadic.cast_signedSignificand,
    FloatLib.Numerics.Dyadic.cast_signedSignificand,
    FloatLib.Numerics.Dyadic.cast_signedSignificand]
  cases d1.negative <;> cases d2.negative <;>
    simp [Bool.xor, FloatLib.Numerics.Dyadic.signedSignificand, zpow_add₀
      (by norm_num : (2 : ℝ) ≠ 0)] <;> ring

private theorem product_toReal_eq_normalized (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true) :
    (⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal =
      (if FMulV3.specSign f a b then (-1 : ℝ) else 1) *
        (FMulV3.specM f a b : ℝ) *
        (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) := by
  rw [mulRaw_toReal, operand_toReal_eq_norm f hf a d1 hd1 ha,
    operand_toReal_eq_norm f hf b d2 hd2 hb]
  have hsign := specSign_eq_dyadic f hf a b d1 d2 hd1 hd2
  have hsignReal : (if Bool.xor d1.negative d2.negative then (-1 : ℝ) else 1) =
      (if d1.negative then (-1 : ℝ) else 1) *
        (if d2.negative then (-1 : ℝ) else 1) := by
    cases d1.negative <;> cases d2.negative <;> norm_num [Bool.xor]
  rw [hsign, hsignReal]
  unfold FMulV3.specM FMulV3.specE
  have hpow : (2 : ℝ) ^ (FMulV3.normExp f (f.expField a) (f.manField a) - f.mBits) *
      (2 : ℝ) ^ (FMulV3.normExp f (f.expField b) (f.manField b) - f.mBits) =
      (2 : ℝ) ^ (FMulV3.normExp f (f.expField a) (f.manField a) +
        FMulV3.normExp f (f.expField b) (f.manField b) - 2 * (f.mBits : Int)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  rw [← hpow]
  push_cast
  ring

private theorem normalized_toReal (f : Format) (a b : BitVec f.width) :
    (⟨FMulV3.specSign f a b, FMulV3.specM f a b,
      FMulV3.specE f a b - 2 * (f.mBits : Int)⟩ :
        FloatLib.Numerics.Dyadic).toReal =
      (if FMulV3.specSign f a b then (-1 : ℝ) else 1) *
        (FMulV3.specM f a b : ℝ) *
        (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) := by
  rw [FloatLib.Numerics.Dyadic.toReal,
    FloatLib.Numerics.Dyadic.cast_signedSignificand]

private theorem specM_lt_two_mul_add_two (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    FMulV3.specM f a b < 2 ^ (2 * f.mBits + 2) := by
  have hA := FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)
  have hB := FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)
  unfold FMulV3.specM
  have hBpos : 0 < FMulV3.normMan f (f.expField b) (f.manField b) :=
    lt_of_lt_of_le (Nat.two_pow_pos _) hB.1
  have h1 : FMulV3.normMan f (f.expField a) (f.manField a) *
      FMulV3.normMan f (f.expField b) (f.manField b) <
      2 ^ (f.mBits + 1) * FMulV3.normMan f (f.expField b) (f.manField b) :=
    Nat.mul_lt_mul_of_pos_right hA.2 hBpos
  have h2 : 2 ^ (f.mBits + 1) * FMulV3.normMan f (f.expField b) (f.manField b) <
      2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) :=
    Nat.mul_lt_mul_of_pos_left hB.2 (Nat.two_pow_pos _)
  have h3 := lt_trans h1 h2
  have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) = 2 ^ (2 * f.mBits + 2) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rwa [hpow] at h3

private theorem product_toReal_eq_canonical (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hD : 0 ≤ FMulV3.specE f a b - (f.eMin : Int) - f.mBits) :
    (⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal =
      (FAddV5IEEE.canonicalDyadic f hf
        (FMulV3.specM f a b <<<
          (FMulV3.specE f a b - (f.eMin : Int) - f.mBits).toNat)
        (FMulV3.specSign f a b)).toReal := by
  let M := FMulV3.specM f a b
  let D : Int := FMulV3.specE f a b - (f.eMin : Int) - f.mBits
  let d := D.toNat
  let sign := FMulV3.specSign f a b
  rw [product_toReal_eq_normalized f hf a b d1 d2 hd1 hd2 ha hb,
    FAddV5IEEE.canonicalDyadic_toReal]
  have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
  have hDcast : (d : Int) = D := Int.toNat_of_nonneg hD
  have hVcast : ((M <<< d : Nat) : ℝ) = (M : ℝ) * (2 : ℝ) ^ (d : Int) := by
    rw [Nat.shiftLeft_eq]
    push_cast
    rw [zpow_natCast]
  have hexp : (toFloatFormat f hf).minSubnormalExponent + (d : Int) =
      FMulV3.specE f a b - 2 * (f.mBits : Int) := by
    dsimp [D] at hDcast
    rw [hmin, hDcast]
    ring
  have hpow : (2 : ℝ) ^ (d : Int) *
      (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent =
      (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [add_comm]
    exact hexp
  have hsignFactor : (if sign then -((M <<< d : Nat) : ℝ) else ((M <<< d : Nat) : ℝ)) =
      (if sign then (-1 : ℝ) else 1) * ((M <<< d : Nat) : ℝ) := by
    cases sign <;> norm_num
  rw [hsignFactor, hVcast]
  have hpow' : (2 : ℝ) ^ (d : Int) *
      (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent =
      (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) := hpow
  calc
    (if sign then (-1 : ℝ) else 1) * (M : ℝ) *
        (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int))
        = (if sign then (-1 : ℝ) else 1) * (M : ℝ) *
            ((2 : ℝ) ^ (d : Int) *
              (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent) := by
          rw [hpow']
    _ = (if sign then (-1 : ℝ) else 1) *
          ((M : ℝ) * (2 : ℝ) ^ (d : Int)) *
          (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := by ring

private theorem mBits_add_two_le_maxFiniteExp (f : Format) (hf : f.Valid)
    (hm : f.mBits < f.bias) :
    f.mBits + 2 ≤ 2 ^ f.eBits - 2 := by
  have hm' : f.mBits + 2 ≤ 2 ^ (f.eBits - 1) := by
    unfold Format.bias at hm
    have hb : 2 ≤ f.eBits := hf.1
    have hbits : 1 ≤ f.eBits - 1 := by omega
    omega
  have hbits : 2 ≤ f.eBits := hf.1
  have hstep : 2 ^ (f.eBits - 1) ≤ 2 ^ f.eBits - 2 := by
    have heq : f.eBits = (f.eBits - 1) + 1 := by omega
    have hbits1 : 1 ≤ f.eBits - 1 := by omega
    have hpow : 2 ≤ 2 ^ (f.eBits - 1) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (f.eBits - 1) := Nat.pow_le_pow_right (by decide) hbits1
    have hpow2 : 2 ^ f.eBits = 2 ^ (f.eBits - 1) * 2 := by
      conv_lhs => rw [heq]
      rw [Nat.pow_succ]
    rw [hpow2]
    omega
  omega

private theorem specExpInt_le_max_of_D_neg (f : Format) (hf : f.Valid)
    (hm : f.mBits < f.bias) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode)
    (hD : FMulV3.specE f a b - (f.eMin : Int) - f.mBits < 0) :
    FMulV3.specExpInt f a b rm ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow4 : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  have hm2 := mBits_add_two_le_maxFiniteExp f hf hm
  have hbias : f.eMin + (f.bias : Int) = 1 := by unfold Format.eMin; ring
  have hlog := specM_log2_bounds f hf a b
  let l := Nat.log2 (FMulV3.specM f a b)
  have hlog' : 2 * f.mBits ≤ l ∧ l ≤ 2 * f.mBits + 1 := by simpa [l] using hlog
  have hKdef : FMulV3.specK f a b =
      FMulV3.specE f a b + (l : Int) - 2 * (f.mBits : Int) := by
    dsimp [FMulV3.specK, l]
    ring
  unfold FMulV3.specExpInt
  by_cases hnormal : f.eMin ≤ FMulV3.specK f a b
  · rw [if_pos hnormal]
    have hKle : FMulV3.specK f a b ≤ f.eMin + f.mBits := by
      rw [hKdef]
      omega
    have hcarry : (if FMulV3.specQAfter f a b rm = 2 ^ (f.mBits + 1) then
        (1 : Int) else 0) ≤ 1 := by
      split <;> omega
    have hmcast : (f.mBits : Int) + 2 ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
      exact_mod_cast hm2
    omega
  · rw [if_neg hnormal]
    split <;> omega

private theorem abs_product_toReal_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true) :
    |(⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| =
      (FMulV3.specM f a b : ℝ) *
        (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) := by
  rw [product_toReal_eq_normalized f hf a b d1 d2 hd1 hd2 ha hb]
  have hMpos : 0 < (FMulV3.specM f a b : ℝ) := by
    have hge := specM_ge_two_mul f hf a b
    have hpos : 0 < 2 ^ (2 * f.mBits) := Nat.two_pow_pos _
    have hpos' : (0 : ℝ) < (2 ^ (2 * f.mBits) : Nat) := by exact_mod_cast hpos
    exact lt_of_lt_of_le hpos' (by exact_mod_cast hge)
  have hpowpos : 0 < (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) :=
    zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hsign : |(if FMulV3.specSign f a b then (-1 : ℝ) else 1)| = 1 := by
    cases FMulV3.specSign f a b <;> norm_num
  rw [abs_mul, abs_mul, hsign, abs_of_pos hMpos, abs_of_pos hpowpos]
  ring

private theorem abs_product_toReal_lt_of_D_neg (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hD : FMulV3.specE f a b - (f.eMin : Int) - f.mBits < 0) :
    |(⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| <
      (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent +
        2 * (f.mBits : Int) + 1) := by
  rw [abs_product_toReal_eq f hf a b d1 d2 hd1 hd2 ha hb]
  have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
  have hMltNat := specM_lt_two_mul_add_two f hf a b
  have hMlt : (FMulV3.specM f a b : ℝ) <
      (2 : ℝ) ^ (2 * (f.mBits : Int) + 2) := by
    have hnat : (FMulV3.specM f a b : ℝ) < (2 : ℝ) ^ (2 * f.mBits + 2) := by
      exact_mod_cast hMltNat
    have hcast : (2 : ℝ) ^ (2 * f.mBits + 2) =
        (2 : ℝ) ^ (2 * (f.mBits : Int) + 2) := by
      rw [show 2 * (f.mBits : Int) + 2 = ((2 * f.mBits + 2 : Nat) : Int) by
        push_cast; ring]
      rw [zpow_natCast]
    rwa [hcast] at hnat
  have hExpLe : FMulV3.specE f a b - 2 * (f.mBits : Int) ≤
      (toFloatFormat f hf).minSubnormalExponent - 1 := by
    rw [hmin]
    omega
  have hpowpos : 0 < (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) :=
    zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hpowle : (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) ≤
      (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent - 1) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hExpLe
  have hstep : (FMulV3.specM f a b : ℝ) *
      (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) <
      (2 : ℝ) ^ (2 * (f.mBits : Int) + 2) *
        (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) :=
    mul_lt_mul_of_pos_right hMlt hpowpos
  have hcombine : (2 : ℝ) ^ (2 * (f.mBits : Int) + 2) *
      (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) =
      (2 : ℝ) ^ (FMulV3.specE f a b + 2) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  have hExpLe2 : FMulV3.specE f a b + 2 ≤
      (toFloatFormat f hf).minSubnormalExponent + 2 * (f.mBits : Int) + 1 := by
    omega
  calc
    (FMulV3.specM f a b : ℝ) *
        (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int))
        < (2 : ℝ) ^ (2 * (f.mBits : Int) + 2) *
            (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) := hstep
    _ = (2 : ℝ) ^ (FMulV3.specE f a b + 2) := hcombine
    _ ≤ (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent +
          2 * (f.mBits : Int) + 1) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hExpLe2

private theorem two_pow_le_posMaxFinite (f : Format) (hf : f.Valid)
    (hm : f.mBits < f.bias) :
    (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent +
        2 * (f.mBits : Int) + 1) ≤
      Model.toReal (Model.posMaxFinite (toFloatFormat f hf)) := by
  let C : Nat := (2 ^ (f.mBits + 1) - 1) * 2 ^ (2 ^ f.eBits - 3)
  have hm2 := mBits_add_two_le_maxFiniteExp f hf hm
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow4 : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  have hmle : f.mBits ≤ 2 ^ (f.eBits - 1) - 2 := by
    unfold Format.bias at hm
    omega
  have hExpGe : 2 * f.mBits + 1 ≤ f.mBits + 2 ^ f.eBits - 3 := by
    have he1 : 1 ≤ f.eBits - 1 := by omega
    have hpow : 2 ≤ 2 ^ (f.eBits - 1) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (f.eBits - 1) := Nat.pow_le_pow_right (by decide) he1
    have heq : f.eBits = (f.eBits - 1) + 1 := by omega
    have hstep : 2 ^ (f.eBits - 1) ≤ 2 ^ f.eBits :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hCge : 2 ^ (f.mBits + 2 ^ f.eBits - 3) ≤ C := by
    dsimp [C]
    have hbase : 2 ^ f.mBits ≤ 2 ^ (f.mBits + 1) - 1 := by
      have hm1 : 1 ≤ f.mBits := hf.2
      rw [Nat.pow_succ]
      omega
    have hmul := Nat.mul_le_mul_right (2 ^ (2 ^ f.eBits - 3)) hbase
    have hpow : 2 ^ f.mBits * 2 ^ (2 ^ f.eBits - 3) =
        2 ^ (f.mBits + 2 ^ f.eBits - 3) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rwa [hpow] at hmul
  have hTwoLeC : 2 ^ (2 * f.mBits + 1) ≤ C :=
    le_trans (Nat.pow_le_pow_right (by decide) hExpGe) hCge
  have hCreal : (2 : ℝ) ^ (2 * (f.mBits : Int) + 1) ≤ (C : ℝ) := by
    have hnat : (2 : ℝ) ^ (2 * f.mBits + 1) ≤ (C : ℝ) := by
      exact_mod_cast hTwoLeC
    have hcast : (2 : ℝ) ^ (2 * f.mBits + 1) =
        (2 : ℝ) ^ (2 * (f.mBits : Int) + 1) := by
      rw [show 2 * (f.mBits : Int) + 1 = ((2 * f.mBits + 1 : Nat) : Int) by
        push_cast; ring]
      rw [zpow_natCast]
    rwa [hcast] at hnat
  have hpos : 0 < (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent :=
    zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hmul := mul_le_mul_of_nonneg_right hCreal hpos.le
  have hposBase : 0 ≤ (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent := hpos.le
  have hleft : (2 : ℝ) ^ (2 * (f.mBits : Int) + 1) *
      (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent =
      (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent +
        2 * (f.mBits : Int) + 1) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  have hmax : (C : ℝ) * (2 : ℝ) ^ (toFloatFormat f hf).minSubnormalExponent =
      Model.toReal (Model.posMaxFinite (toFloatFormat f hf)) := by
    rw [← Model.Dyadic.toReal_maxFiniteDyadic (toFloatFormat f hf),
      FAddV5IEEE.maxFiniteDyadic_toReal_minSub f hf]
  rw [hleft, hmax] at hmul
  exact hmul

private theorem dyadicRoundingOverflows_eq_overflowCond (f : Format) (hf : f.Valid)
    (hm : f.mBits < f.bias) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    Model.dyadicRoundingOverflows (toFloatFormat f hf) (FAddV5IEEE.toIEEEMode rm)
        (⟨Bool.xor d1.negative d2.negative,
          d1.significand * d2.significand,
          d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic) =
      decide (((2 ^ f.eBits - 2 : Nat) : Int) <
        FMulV3.specExpInt f a b rm) := by
  let D : Int := FMulV3.specE f a b - (f.eMin : Int) - f.mBits
  by_cases hDnonneg : 0 ≤ D
  · let V := FMulV3.specM f a b <<< D.toNat
    have hD' : 0 ≤ FMulV3.specE f a b - (f.eMin : Int) - f.mBits := by
      simpa [D] using hDnonneg
    have hreal := product_toReal_eq_canonical f hf a b d1 d2 hd1 hd2 ha hb hD'
    have hneg : (⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).negative =
        (FAddV5IEEE.canonicalDyadic f hf V (FMulV3.specSign f a b)).negative := by
      have hsign := specSign_eq_dyadic f hf a b d1 d2 hd1 hd2
      dsimp [FAddV5IEEE.canonicalDyadic]
      exact hsign.symm
    have hcongr := FAddV5IEEE.dyadicRoundingOverflows_congr f hf
      _ (FAddV5IEEE.canonicalDyadic f hf V (FMulV3.specSign f a b))
      (FAddV5IEEE.toIEEEMode rm) hreal hneg
    rw [hcongr]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    rw [FAddV5IEEE.canonical_overflows_all f hf V (FMulV3.specSign f a b) rm]
    have hround := roundExp_eq_specExp_of_D_nonneg f hf a b d1 d2 hd1 hd2 ha hb rm hD'
    have hnonneg := specExpInt_nonneg f hf a b rm
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow4 : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    constructor
    · intro hgt
      rw [hround] at hgt
      have hcast : ((2 ^ f.eBits - 2 : Nat) : Int) <
          ((FMulV3.specExpInt f a b rm).toNat : Int) := by
        exact_mod_cast hgt
      rwa [Int.toNat_of_nonneg hnonneg] at hcast
    · intro hlt
      rw [hround]
      have hcast : ((2 ^ f.eBits - 2 : Nat) : Int) <
          ((FMulV3.specExpInt f a b rm).toNat : Int) := by
        rw [Int.toNat_of_nonneg hnonneg]
        exact hlt
      exact_mod_cast hcast
  · have hDneg : D < 0 := by omega
    have hDnegRaw : FMulV3.specE f a b - (f.eMin : Int) - f.mBits < 0 := by
      simpa [D] using hDneg
    have hnoFloat : Model.dyadicRoundingOverflows (toFloatFormat f hf)
        (FAddV5IEEE.toIEEEMode rm)
        (⟨Bool.xor d1.negative d2.negative,
          d1.significand * d2.significand,
          d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic) = false := by
      apply FloatLib.Floats.Formats.BinaryInterchange.Model.dyadicRoundingOverflows_eq_false_of_abs_toReal_le_posMaxFinite
      have hlt := abs_product_toReal_lt_of_D_neg f hf a b d1 d2 hd1 hd2 ha hb hDnegRaw
      have hle := two_pow_le_posMaxFinite f hf hm
      exact (lt_of_lt_of_le hlt hle).le
    have hnoCond : ¬ (((2 ^ f.eBits - 2 : Nat) : Int) <
        FMulV3.specExpInt f a b rm) := by
      have hle := specExpInt_le_max_of_D_neg f hf hm a b rm hDnegRaw
      omega
    rw [hnoFloat, decide_eq_false hnoCond]

private theorem specExp_toNat_lt_two_pow (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    (FMulV3.specExpInt f a b rm).toNat < 2 ^ f.eBits := by
  have hnonneg := specExpInt_nonneg f hf a b rm
  have hle := specExpInt_le_max_of_no_overflow f hf a b rm hno
  have hleNat := hle
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow4 : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  omega

private theorem expField_FMulV3_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    (f.expField (FMulV3.spec f a b rm)).toNat =
      (FMulV3.specExpInt f a b rm).toNat := by
  unfold FMulV3.spec
  rw [FAddV5IEEE.expField_pack_pad]
  rw [BitVec.toNat_ofNat]
  have hExpLt := specExp_toNat_lt_two_pow f hf a b rm hno
  unfold FMulV3.specExp
  rw [Nat.mod_eq_of_lt hExpLt]

private theorem manField_FMulV3_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    (f.manField (FMulV3.spec f a b rm)).toNat =
      FMulV3.specMant f a b rm := by
  unfold FMulV3.spec
  rw [FAddV5IEEE.manField_pack_pad]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (specMant_lt f hf a b rm)]

private theorem signBit_FMulV3_spec (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode) :
    (f.signField (FMulV3.spec f a b rm)).getLsbD 0 =
      FMulV3.specSign f a b := by
  unfold FMulV3.spec
  have hnat := FAddV5IEEE.signField_pack_pad f
    (BitVec.ofBool (FMulV3.specSign f a b))
    (BitVec.ofNat f.eBits (FMulV3.specExp f a b rm))
    (BitVec.ofNat f.mBits (FMulV3.specMant f a b rm))
  have hto : (f.signField (f.pack (BitVec.ofBool (FMulV3.specSign f a b))
      (BitVec.ofNat f.eBits (FMulV3.specExp f a b rm))
      (BitVec.ofNat f.mBits (FMulV3.specMant f a b rm)))).toNat =
      if FMulV3.specSign f a b then 1 else 0 := by
    rw [hnat]
    cases FMulV3.specSign f a b <;> simp
  have hif := FAddV5IEEE.signField_toNat_eq_if f
    (f.pack (BitVec.ofBool (FMulV3.specSign f a b))
      (BitVec.ofNat f.eBits (FMulV3.specExp f a b rm))
      (BitVec.ofNat f.mBits (FMulV3.specMant f a b rm)))
  rw [hto] at hif
  cases hs : FMulV3.specSign f a b <;> simpa [hs] using hif

private theorem toModel_FMulV3_spec_eq_ofFields (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    toModel f hf (FMulV3.spec f a b rm) =
      Model.ofFields (toFloatFormat f hf) (FMulV3.specSign f a b)
        (FMulV3.specExpInt f a b rm).toNat
        (FMulV3.specMant f a b rm) := by
  unfold toModel FAddV5IEEE.toModel
  rw [signBit_FMulV3_spec f a b rm,
    expField_FMulV3_spec f hf a b rm hno,
    manField_FMulV3_spec f hf a b rm]

private theorem ofFields_zero_toReal (f : Format) (hf : f.Valid) (sign : Bool) :
    (Model.ofFields (toFloatFormat f hf) sign 0 0).toReal = 0 := by
  have hsupp : (toFloatFormat f hf).supportsSignedZero = true :=
    FloatFormat.supportsSignedZero_eq_true_of_isIEEE (toFloatFormat f hf)
      (FAddV5IEEE.isIEEE_toFloatFormat f hf)
  cases sign
  · simp [Model.ofFields_false_zero_zero]
  · simp [Model.ofFields_true_zero_zero, Model.toReal_negZero, hsupp]

private theorem real_two_pow_toNat (x : Int) (hx : 0 ≤ x) :
    (2 : ℝ) ^ (x.toNat : Int) = (2 : ℝ) ^ x := by
  rw [Int.toNat_of_nonneg hx]

private theorem FMulV3_spec_model_toReal_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    (toModel f hf (FMulV3.spec f a b rm)).toReal =
      (if FMulV3.specSign f a b then (-1 : ℝ) else 1) *
        (FMulV3.specQAfter f a b rm : ℝ) *
        (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int) +
          (FMulV3.specS f a b : Int)) := by
  let sign := FMulV3.specSign f a b
  let q := FMulV3.specQ f a b
  let r := FMulV3.specR f a b
  let S := FMulV3.specS f a b
  let inc := FAddV3.roundIncrement rm sign q r S
  let q' := FMulV3.specQAfter f a b rm
  rw [toModel_FMulV3_spec_eq_ofFields f hf a b rm hno]
  change (Model.ofFields (FAddV5IEEE.toFloatFormat f hf) sign
      (FMulV3.specExpInt f a b rm).toNat (FMulV3.specMant f a b rm)).toReal =
    (if sign then (-1 : ℝ) else 1) * (q' : ℝ) *
      (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int) + (S : Int))
  have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
  have hMantLt := specMant_lt f hf a b rm
  have hqinc : q' = q + inc := specQAfter_eq_q_add_inc f a b rm
  have hinc_le : inc ≤ 1 :=
    FAddV5IEEE.roundIncrement_le_one rm sign q r S
  have hbias : f.eMin + (f.bias : Int) = 1 := by unfold Format.eMin; ring
  have hLtAllOnes : (FMulV3.specExpInt f a b rm).toNat < 2 ^ f.eBits - 1 := by
    have hle := specExpInt_le_max_of_no_overflow f hf a b rm hno
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow4 : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    omega
  by_cases hnormal : f.eMin ≤ FMulV3.specK f a b
  · have hqb := specQ_bounds_normal f hf a b hnormal
    have hqge : 2 ^ f.mBits ≤ q := by simpa [q] using hqb.1
    have hqlt : q < 2 ^ (f.mBits + 1) := by simpa [q] using hqb.2
    have hq'ge : 2 ^ f.mBits ≤ q' := by rw [hqinc]; omega
    have hq'le : q' ≤ 2 ^ (f.mBits + 1) := by rw [hqinc]; omega
    have hExpPos : 0 < FMulV3.specExpInt f a b rm := by
      unfold FMulV3.specExpInt
      rw [if_pos hnormal]
      have hK := hnormal
      have hcarr : 0 ≤ (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0) := by
        split <;> omega
      omega
    have hEpos : (FMulV3.specExpInt f a b rm).toNat ≠ 0 := by
      have hnonneg := specExpInt_nonneg f hf a b rm
      have hcast := Int.toNat_of_nonneg hnonneg
      omega
    have hform := FAddV5IEEE.model_ofFields_toReal_normal f hf sign
      (FMulV3.specExpInt f a b rm).toNat (FMulV3.specMant f a b rm)
      hEpos hLtAllOnes hMantLt
    rw [hform]
    have hMantEq : FMulV3.specMant f a b rm =
        if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits := by
      unfold FMulV3.specMant
      rw [if_pos hnormal]
    have hExpEq : FMulV3.specExpInt f a b rm =
        FMulV3.specK f a b + (f.bias : Int) +
          (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0) := by
      unfold FMulV3.specExpInt
      rw [if_pos hnormal]
    have hS : S = Nat.log2 (FMulV3.specM f a b) - f.mBits := by
      simpa [S] using specS_normal_eq f a b hnormal
    have hSc : (S : Int) = (Nat.log2 (FMulV3.specM f a b) : Int) - f.mBits := by
      have hlog := specM_log2_bounds f hf a b
      have hle : f.mBits ≤ Nat.log2 (FMulV3.specM f a b) := by omega
      rw [hS, Nat.cast_sub hle]
    have hKdef : FMulV3.specK f a b =
        FMulV3.specE f a b + (Nat.log2 (FMulV3.specM f a b) : Int) -
          2 * (f.mBits : Int) := by
      unfold FMulV3.specK
      ring
    rw [hMantEq, hExpEq]
    by_cases hc : q' = 2 ^ (f.mBits + 1)
    · simp only [hc, ite_true]
      have hExpZ : (FAddV5IEEE.toFloatFormat f hf).minSubnormalExponent +
          Int.ofNat (FMulV3.specK f a b + (f.bias : Int) + 1).toNat - 1 =
          (FMulV3.specE f a b - 2 * (f.mBits : Int) + (S : Int)) + 1 := by
        have hpos : 0 ≤ FMulV3.specK f a b + (f.bias : Int) + 1 := by
          have hbias' := hbias
          omega
        have hcast : Int.ofNat (FMulV3.specK f a b + (f.bias : Int) + 1).toNat =
            FMulV3.specK f a b + (f.bias : Int) + 1 := by
          exact Int.toNat_of_nonneg hpos
        rw [show (FAddV5IEEE.toFloatFormat f hf).minSubnormalExponent = (f.eMin : Int) - f.mBits from hmin,
          hcast]
        rw [hSc, hKdef]
        omega
      rw [hExpZ, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
      have hpow2 : (2 : ℝ) ^ (f.mBits + 1) = (2 : ℝ) ^ f.mBits * 2 := by
        rw [pow_succ]
      rw [hpow2]
      ring
    · simp only [hc, ite_false, Int.add_zero]
      have hbase : 2 ^ f.mBits + (q' - 2 ^ f.mBits) = q' := by omega
      rw [hbase]
      have hExpZ : (FAddV5IEEE.toFloatFormat f hf).minSubnormalExponent +
          Int.ofNat (FMulV3.specK f a b + (f.bias : Int)).toNat - 1 =
          FMulV3.specE f a b - 2 * (f.mBits : Int) + (S : Int) := by
        have hpos : 0 ≤ FMulV3.specK f a b + (f.bias : Int) := by omega
        have hcast : Int.ofNat (FMulV3.specK f a b + (f.bias : Int)).toNat =
            FMulV3.specK f a b + (f.bias : Int) := by
          exact Int.toNat_of_nonneg hpos
        rw [show (FAddV5IEEE.toFloatFormat f hf).minSubnormalExponent = (f.eMin : Int) - f.mBits from hmin,
          hcast]
        rw [hSc, hKdef]
        omega
      rw [hExpZ]
  · have hSsub : S = ((f.mBits : Int) + f.eMin - FMulV3.specE f a b).toNat := by
      simpa [S] using specS_sub_eq f a b hnormal
    have hStepNeg : (f.mBits : Int) + f.eMin - FMulV3.specE f a b ≥ 0 := by
      have hKdef : FMulV3.specK f a b =
          FMulV3.specE f a b + (Nat.log2 (FMulV3.specM f a b) : Int) -
            2 * (f.mBits : Int) := by
        unfold FMulV3.specK
        ring
      have hlog := specM_log2_bounds f hf a b
      have hlt : FMulV3.specK f a b < f.eMin := by omega
      rw [hKdef] at hlt
      omega
    have hSint : (S : Int) = (f.mBits : Int) + f.eMin - FMulV3.specE f a b := by
      rw [hSsub, Int.toNat_of_nonneg hStepNeg]
    have hExpSub : FMulV3.specE f a b - 2 * (f.mBits : Int) + (S : Int) =
        (FAddV5IEEE.toFloatFormat f hf).minSubnormalExponent := by
      rw [hSint, show (FAddV5IEEE.toFloatFormat f hf).minSubnormalExponent = (f.eMin : Int) - f.mBits from hmin]
      ring
    have hqlt := specQ_lt_sub f hf a b hnormal
    have hq'le : q' ≤ 2 ^ f.mBits := by rw [hqinc]; omega
    have hMantEq : FMulV3.specMant f a b rm =
        if q' = 2 ^ f.mBits then 0 else q' := by
      unfold FMulV3.specMant
      rw [if_neg hnormal]
    have hExpEq : FMulV3.specExpInt f a b rm =
        if q' = 2 ^ f.mBits then (1 : Int) else 0 := by
      unfold FMulV3.specExpInt
      rw [if_neg hnormal]
    rw [hMantEq, hExpEq, hExpSub]
    by_cases hc : q' = 2 ^ f.mBits
    · simp only [hc, ite_true]
      change (Model.ofFields (FAddV5IEEE.toFloatFormat f hf) sign 1 0).toReal =
        (if sign then (-1 : ℝ) else 1) * ((2 ^ f.mBits : Nat) : ℝ) *
          (2 : ℝ) ^ (FAddV5IEEE.toFloatFormat f hf).minSubnormalExponent
      rw [FAddV5IEEE.model_ofFields_toReal_normal f hf sign
        1 0 (by norm_num) (by omega) (Nat.two_pow_pos _)]
      norm_num
    · simp only [hc, ite_false]
      by_cases hq0 : q' = 0
      · rw [hq0]
        change (Model.ofFields (FAddV5IEEE.toFloatFormat f hf) sign 0 0).toReal =
          (if sign then (-1 : ℝ) else 1) * (0 : ℝ) *
            (2 : ℝ) ^ (FAddV5IEEE.toFloatFormat f hf).minSubnormalExponent
        rw [ofFields_zero_toReal f hf sign]
        ring
      · have hqpos : q' ≠ 0 := hq0
        have hqlt' : q' < 2 ^ f.mBits := by omega
        change (Model.ofFields (FAddV5IEEE.toFloatFormat f hf) sign 0 q').toReal =
          (if sign then (-1 : ℝ) else 1) * (q' : ℝ) *
            (2 : ℝ) ^ (FAddV5IEEE.toFloatFormat f hf).minSubnormalExponent
        rw [FAddV5IEEE.model_ofFields_toReal_subnormal f hf sign
          q' hqpos hqlt']
        cases sign <;> simp

private theorem specExp_toNat_lt_allOnes (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    (FMulV3.specExpInt f a b rm).toNat < 2 ^ f.eBits - 1 := by
  have hle := specExpInt_le_max_of_no_overflow f hf a b rm hno
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow4 : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  omega

private theorem isNaN_FMulV3_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    f.isNaN (FMulV3.spec f a b rm) = false := by
  have hexp := expField_FMulV3_spec f hf a b rm hno
  have hne : (f.expField (FMulV3.spec f a b rm)).toNat ≠ 2 ^ f.eBits - 1 := by
    rw [hexp]
    have := specExp_toNat_lt_allOnes f hf a b rm hno
    omega
  unfold Format.isNaN
  simp [hne]

private theorem isInf_FMulV3_spec (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    f.isInf (FMulV3.spec f a b rm) = false := by
  have hexp := expField_FMulV3_spec f hf a b rm hno
  have hne : (f.expField (FMulV3.spec f a b rm)).toNat ≠ 2 ^ f.eBits - 1 := by
    rw [hexp]
    have := specExp_toNat_lt_allOnes f hf a b rm hno
    omega
  unfold Format.isInf
  simp [hne]

private theorem FMulV4_spec_eq_FMulV3_spec_of_no_overflow (f : Format)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    FMulV4.spec f a b rm = FMulV3.spec f a b rm := by
  rw [FMulV4.spec_eq_finiteSpec_of_finiteNonzero f a b ha hb rm]
  unfold FMulV4.finiteSpec
  rw [if_neg hno]

private theorem modelMul_finite_nonzero_eq_toModel_FMulV4 (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm) =
      toModel f hf (FMulV4.spec f a b rm) := by
  apply Model.toNatBits_injective
  rw [modelMul_finite_nonzero_toNat f hf hpad a b d1 d2 hd1 hd2 ha hb rm]
  exact (FAddV5IEEE.toModel_toNatBits_eq f hf hpad (FMulV4.spec f a b rm)).symm

private theorem modelMul_finite_nonzero_eq_toModel_FMulV3 (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm) =
      toModel f hf (FMulV3.spec f a b rm) := by
  rw [modelMul_finite_nonzero_eq_toModel_FMulV4 f hf hpad a b d1 d2 hd1 hd2 ha hb rm]
  rw [FMulV4_spec_eq_FMulV3_spec_of_no_overflow f a b ha hb rm hno]

private theorem modelMul_finite_nonzero_finite (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    Model.isFinite
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) = true := by
  rw [modelMul_finite_nonzero_eq_toModel_FMulV3 f hf hpad a b d1 d2 hd1 hd2 ha hb rm hno]
  exact FAddV5IEEE.Model.isFinite_toModel_of_finite f hf (FMulV3.spec f a b rm)
    (isNaN_FMulV3_spec f hf a b rm hno) (isInf_FMulV3_spec f hf a b rm hno)

private theorem finite_nonzero_inexact_eq (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm)
    (hfinite : Model.isFinite
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) = true) :
    (Model.cmpDyadic
        (⟨Bool.xor d1.negative d2.negative,
          d1.significand * d2.significand,
          d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic)
        (Model.finiteDyadic
          (Model.mul (toModel f hf a) (toModel f hf b)
            (mode := FAddV5IEEE.toIEEEMode rm)) hfinite) != Ordering.eq) =
      decide (FMulV3.specR f a b ≠ 0) := by
  let S := FMulV3.specS f a b
  let q := FMulV3.specQ f a b
  let r := FMulV3.specR f a b
  let inc := FAddV3.roundIncrement rm (FMulV3.specSign f a b) q r S
  let q' := FMulV3.specQAfter f a b rm
  have hqinc : q' = q + inc := by
    simpa [q', q, r, S, inc] using specQAfter_eq_q_add_inc f a b rm
  have hinc_le : inc ≤ 1 := by
    simpa [q, r, S, inc] using
      FAddV5IEEE.roundIncrement_le_one rm (FMulV3.specSign f a b) q r S
  have hMne : FMulV3.specM f a b ≠ 0 := specM_ne_zero_any f hf a b
  have hMpos : (0 : ℝ) < (FMulV3.specM f a b : ℝ) := by
    have hge := specM_ge_two_mul f hf a b
    have hpos : (0 : ℝ) < ((2 ^ (2 * f.mBits) : Nat) : ℝ) := by
      exact_mod_cast Nat.two_pow_pos _
    exact lt_of_lt_of_le hpos (by exact_mod_cast hge)
  have hpowpos : 0 < (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) :=
    zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hsignne : (if FMulV3.specSign f a b then (-1 : ℝ) else 1) ≠ 0 := by
    cases FMulV3.specSign f a b <;> norm_num
  have hact := modelMul_finite_nonzero_eq_toModel_FMulV3 f hf hpad a b d1 d2 hd1 hd2
    ha hb rm hno
  have hEqIff : Model.cmpDyadic
      (⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic)
      (Model.finiteDyadic
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm)) hfinite) = Ordering.eq ↔
      FMulV3.specR f a b = 0 := by
    rw [Model.cmpDyadic_eq_iff]
    rw [product_toReal_eq_normalized f hf a b d1 d2 hd1 hd2 ha hb]
    rw [← Model.toReal_eq_toReal_finiteDyadic hfinite]
    rw [hact, FMulV3_spec_model_toReal_eq f hf a b rm hno]
    have hpowSplit : (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int) + (S : Int)) =
        (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int)) *
          (2 : ℝ) ^ (S : Int) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hpowSplit]
    have hpowS : (2 : ℝ) ^ (S : Int) = ((2 ^ S : Nat) : ℝ) := by
      rw [zpow_natCast, Nat.cast_pow]
      norm_num
    rw [hpowS]
    let P := (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int))
    have hPpos : 0 < P := hpowpos
    have hPne : P ≠ 0 := hPpos.ne'
    have hcancel : (if FMulV3.specSign f a b then (-1 : ℝ) else 1) *
          (FMulV3.specM f a b : ℝ) * P =
        (if FMulV3.specSign f a b then (-1 : ℝ) else 1) *
          (q' : ℝ) * (P * ((2 ^ S : Nat) : ℝ)) ↔
        (FMulV3.specM f a b : ℝ) = (q' : ℝ) * ((2 ^ S : Nat) : ℝ) := by
      constructor
      · intro h
        have h' : ((if FMulV3.specSign f a b then (-1 : ℝ) else 1) *
              (FMulV3.specM f a b : ℝ)) * P =
            ((if FMulV3.specSign f a b then (-1 : ℝ) else 1) *
              ((q' : ℝ) * ((2 ^ S : Nat) : ℝ))) * P := by
          rw [h]
          ring
        have h'' := mul_right_cancel₀ hPne h'
        exact mul_left_cancel₀ hsignne h''
      · intro h
        rw [h]
        ring
    rw [hcancel]
    have hMdec : FMulV3.specM f a b = q * 2 ^ S + r := by
      dsimp [q, r, S]
      exact (Nat.div_add_mod' (FMulV3.specM f a b) (2 ^ FMulV3.specS f a b)).symm
    have hEqNat : FMulV3.specM f a b = q' * 2 ^ S ↔ r = inc * 2 ^ S := by
      rw [hMdec, hqinc, Nat.add_mul]
      constructor <;> intro h <;> omega
    have hRiff : r = inc * 2 ^ S ↔ r = 0 := by
      have hrLt : r < 2 ^ S := by
        dsimp [r, S]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      constructor
      · intro h
        have hi0 : inc = 0 := by
          by_contra hi
          have hi1 : inc = 1 := by omega
          rw [hi1, Nat.one_mul] at h
          omega
        rw [h, hi0, Nat.zero_mul]
      · intro h
        have hi0 : inc = 0 := by
          dsimp [inc]
          rw [show r = 0 from h]
          exact FAddV5IEEE.roundIncrement_zero_rem_general rm (FMulV3.specSign f a b) q S
        rw [h, hi0, Nat.zero_mul]
    have hNatReal : ((FMulV3.specM f a b : ℝ) =
        (q' : ℝ) * ((2 ^ S : Nat) : ℝ)) ↔ FMulV3.specM f a b = q' * 2 ^ S := by
      constructor <;> intro h <;> exact_mod_cast h
    rw [hNatReal, hEqNat, hRiff]
  by_cases hR : FMulV3.specR f a b = 0
  · have hcmp : Model.cmpDyadic
        (⟨Bool.xor d1.negative d2.negative,
          d1.significand * d2.significand,
          d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic)
        (Model.finiteDyadic
          (Model.mul (toModel f hf a) (toModel f hf b)
            (mode := FAddV5IEEE.toIEEEMode rm)) hfinite) = Ordering.eq :=
      hEqIff.mpr hR
    simp [hR, hcmp]
  · have hcmp : Model.cmpDyadic
        (⟨Bool.xor d1.negative d2.negative,
          d1.significand * d2.significand,
          d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic)
        (Model.finiteDyadic
          (Model.mul (toModel f hf a) (toModel f hf b)
            (mode := FAddV5IEEE.toIEEEMode rm)) hfinite) ≠ Ordering.eq :=
      fun h => hR (hEqIff.mp h)
    simp [hR, hcmp]

private theorem minNormal_toReal_eq (f : Format) (hf : f.Valid) :
    (Model.minNormalDyadic (toFloatFormat f hf)).toReal =
      (2 : ℝ) ^ (f.eMin : Int) := by
  rw [FAddV5IEEE.minNormalDyadic_toReal f hf]
  have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
  have hpow : ((2 ^ f.mBits : Nat) : ℝ) = (2 : ℝ) ^ (f.mBits : Int) := by
    rw [zpow_natCast, Nat.cast_pow]
    norm_num
  rw [hpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  rw [hmin]
  ring

private theorem underflowMidpoint_toReal_eq (f : Format) (hf : f.Valid) :
    (Model.underflowMidpoint (toFloatFormat f hf)).toReal =
      (((2 ^ (f.mBits + 2) - 1 : Nat)) : ℝ) *
        (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent - 2) := by
  unfold Model.underflowMidpoint
  rw [FAddV5IEEE.fracWidth_toFloatFormat f hf, Model.pow2_eq_two_pow]
  rw [FloatLib.Numerics.Dyadic.toReal_mk_false]
  have hpow : 4 * 2 ^ f.mBits = 2 ^ (f.mBits + 2) := by
    rw [show f.mBits + 2 = 2 + f.mBits by omega, Nat.pow_add]
  rw [hpow]

private theorem underflowPredecessor_toReal_eq (f : Format) (hf : f.Valid) :
    (Model.underflowPredecessor (toFloatFormat f hf)).toReal =
      (((2 ^ (f.mBits + 1) - 1 : Nat)) : ℝ) *
        (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent - 1) := by
  unfold Model.underflowPredecessor
  rw [FAddV5IEEE.fracWidth_toFloatFormat f hf, Model.pow2_eq_two_pow]
  rw [FloatLib.Numerics.Dyadic.toReal_mk_false]
  have hpow : 2 * 2 ^ f.mBits = 2 ^ (f.mBits + 1) := by
    rw [show f.mBits + 1 = 1 + f.mBits by omega, Nat.pow_add]
  rw [hpow]

private theorem specNormal_decomp (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    let S0 := Nat.log2 (FMulV3.specM f a b) - f.mBits
    let Q := FMulV5.specNormalQ f a b
    let R := FMulV5.specNormalR f a b
    2 ^ f.mBits ≤ Q ∧ Q < 2 ^ (f.mBits + 1) ∧ R < 2 ^ S0 ∧
      FMulV3.specM f a b = Q * 2 ^ S0 + R := by
  let S0 := Nat.log2 (FMulV3.specM f a b) - f.mBits
  let Q := FMulV5.specNormalQ f a b
  let R := FMulV5.specNormalR f a b
  have hMne : FMulV3.specM f a b ≠ 0 := specM_ne_zero_any f hf a b
  have hlog := specM_log2_bounds f hf a b
  have hMge : 2 ^ f.mBits ≤ FMulV3.specM f a b := by
    have hge := specM_ge_two_mul f hf a b
    have hpow : 2 ^ f.mBits ≤ 2 ^ (2 * f.mBits) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans hpow hge
  have hb := FAddV5IEEE.log2_sub_div_bounds (FMulV3.specM f a b) f.mBits hMge
  have hQdef : Q = FMulV3.specM f a b / 2 ^ S0 := rfl
  have hRdef : R = FMulV3.specM f a b % 2 ^ S0 := rfl
  have hQge : 2 ^ f.mBits ≤ Q := by simpa [Q, S0, FMulV5.specNormalQ] using hb.1
  have hQlt : Q < 2 ^ (f.mBits + 1) := by
    simpa [Q, S0, FMulV5.specNormalQ] using hb.2
  have hRlt : R < 2 ^ S0 := by
    rw [hRdef]
    exact Nat.mod_lt _ (Nat.two_pow_pos S0)
  have hdec : FMulV3.specM f a b = Q * 2 ^ S0 + R := by
    rw [hQdef, hRdef]
    exact (Nat.div_add_mod' (FMulV3.specM f a b) (2 ^ S0)).symm
  exact ⟨hQge, hQlt, hRlt, hdec⟩

private theorem tiny_boundary_comparisons (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hK : FMulV3.specK f a b = (f.eMin : Int) - 1) :
    let S0 := Nat.log2 (FMulV3.specM f a b) - f.mBits
    let Q := FMulV5.specNormalQ f a b
    let R := FMulV5.specNormalR f a b
    let maxQ := 2 ^ (f.mBits + 1) - 1
    (|(⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| <
          (Model.underflowMidpoint (toFloatFormat f hf)).toReal ↔
        ¬ (Q = maxQ ∧ 2 ^ (S0 - 1) ≤ R)) ∧
      (|(⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| ≤
          (Model.underflowPredecessor (toFloatFormat f hf)).toReal ↔
        Q ≠ maxQ ∨ R = 0) ∧
      (|(⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| <
          (Model.minNormalDyadic (toFloatFormat f hf)).toReal) := by
  let M := FMulV3.specM f a b
  let l := Nat.log2 M
  let S0 := l - f.mBits
  let Q := FMulV5.specNormalQ f a b
  let R := FMulV5.specNormalR f a b
  let maxQ := 2 ^ (f.mBits + 1) - 1
  let P := 2 ^ S0
  let half := 2 ^ (S0 - 1)
  let base : ℝ := (2 : ℝ) ^ (FMulV3.specE f a b - 2 * (f.mBits : Int))
  have hlog := specM_log2_bounds f hf a b
  have hlog' : 2 * f.mBits ≤ l ∧ l ≤ 2 * f.mBits + 1 := by
    simpa [l, M] using hlog
  have hS0ge : f.mBits ≤ S0 := by omega
  have hS0ge1 : 1 ≤ S0 := by
    have hm1 : 1 ≤ f.mBits := hf.2
    omega
  have hMne : M ≠ 0 := specM_ne_zero_any f hf a b
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have hge := specM_ge_two_mul f hf a b
    have hpos : (0 : ℝ) < ((2 ^ (2 * f.mBits) : Nat) : ℝ) := by
      exact_mod_cast Nat.two_pow_pos _
    exact lt_of_lt_of_le hpos (by exact_mod_cast hge)
  have hbasepos : 0 < base := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hKdef : FMulV3.specK f a b =
      FMulV3.specE f a b + (l : Int) - 2 * (f.mBits : Int) := by
    dsimp [FMulV3.specK, M, l]
    ring
  have hEexp : FMulV3.specE f a b - 2 * (f.mBits : Int) =
      (f.eMin : Int) - 1 - (l : Int) := by
    omega
  have hdec := specNormal_decomp f hf a b
  dsimp only at hdec
  rcases hdec with ⟨hQge, hQlt, hRlt, hMdec⟩
  have hQlt' : Q < 2 ^ (f.mBits + 1) := by simpa [Q] using hQlt
  have hQle : Q ≤ maxQ := by omega
  have hRlt' : R < P := by simpa [R, P, S0, l] using hRlt
  have hMdec' : M = Q * P + R := by simpa [M, Q, R, P, S0, l] using hMdec
  have hP2 : P = 2 * half := by
    calc
      P = 2 ^ S0 := rfl
      _ = 2 ^ ((S0 - 1) + 1) := by
        conv_lhs => rw [show S0 = (S0 - 1) + 1 by omega]
      _ = 2 ^ (S0 - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * half := by dsimp [half]; ring
  have habs : |(⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| =
      (M : ℝ) * base := by
    simpa [M, base] using abs_product_toReal_eq f hf a b d1 d2 hd1 hd2 ha hb
  have hpowCast (n : Nat) : ((2 ^ n : Nat) : ℝ) = (2 : ℝ) ^ (n : Int) := by
    rw [zpow_natCast, Nat.cast_pow]
    norm_num
  have hminFactor : (Model.minNormalDyadic (toFloatFormat f hf)).toReal =
      ((2 ^ (l + 1) : Nat) : ℝ) * base := by
    rw [minNormal_toReal_eq f hf]
    have hexp : (f.eMin : Int) = ((l + 1 : Nat) : Int) +
        (FMulV3.specE f a b - 2 * (f.mBits : Int)) := by omega
    calc
      (2 : ℝ) ^ (f.eMin : Int)
          = (2 : ℝ) ^ (((l + 1 : Nat) : Int) +
              (FMulV3.specE f a b - 2 * (f.mBits : Int))) := by rw [hexp]
      _ = (2 : ℝ) ^ ((l + 1 : Nat) : Int) * base := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = ((2 ^ (l + 1) : Nat) : ℝ) * base := by rw [hpowCast]
  have hmidFactor : (Model.underflowMidpoint (toFloatFormat f hf)).toReal =
      (((2 ^ (f.mBits + 2) - 1) * half : Nat) : ℝ) * base := by
    rw [underflowMidpoint_toReal_eq f hf]
    have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
    have hexp : (toFloatFormat f hf).minSubnormalExponent - 2 =
        (FMulV3.specE f a b - 2 * (f.mBits : Int)) + ((S0 - 1 : Nat) : Int) := by
      have hSc : ((S0 - 1 : Nat) : Int) = (S0 : Int) - 1 := by
        rw [Nat.cast_sub hS0ge1]
        push_cast
        ring
      rw [hmin, hSc]
      dsimp [S0, l]
      omega
    rw [hexp]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hpowS : (2 : ℝ) ^ ((S0 - 1 : Nat) : Int) = (half : ℝ) := by
      rw [hpowCast]
    rw [hpowS]
    push_cast
    ring
  have hpredFactor : (Model.underflowPredecessor (toFloatFormat f hf)).toReal =
      (((2 ^ (f.mBits + 1) - 1) * P : Nat) : ℝ) * base := by
    rw [underflowPredecessor_toReal_eq f hf]
    have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
    have hexp : (toFloatFormat f hf).minSubnormalExponent - 1 =
        (FMulV3.specE f a b - 2 * (f.mBits : Int)) + (S0 : Int) := by
      rw [hmin]
      dsimp [S0, l]
      omega
    rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hpowS : (2 : ℝ) ^ (S0 : Int) = (P : ℝ) := by
      rw [hpowCast]
    rw [hpowS]
    push_cast
    ring
  have hnatMid : M < (2 ^ (f.mBits + 2) - 1) * half ↔
      ¬ (Q = maxQ ∧ half ≤ R) := by
    have hPpos := Nat.two_pow_pos S0
    have hT : (2 ^ (f.mBits + 2) - 1) * half = maxQ * P + half := by
      have hpow2 : 2 ^ (f.mBits + 2) = 2 * 2 ^ (f.mBits + 1) := by
        rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
        ring
      have h2max : 2 ^ (f.mBits + 2) - 1 = 2 * maxQ + 1 := by
        dsimp [maxQ]
        have hpos := Nat.two_pow_pos (f.mBits + 1)
        omega
      rw [h2max, hP2]
      ring
    rw [hT, hMdec']
    constructor
    · intro h hbad
      rcases hbad with ⟨hQeq, hRge⟩
      rw [hQeq] at h
      omega
    · intro hnot
      by_cases hQmax : Q = maxQ
      · have hRltHalf : R < half := by
          by_contra hge
          exact hnot ⟨hQmax, by omega⟩
        rw [hQmax]
        omega
      · have hQlt' : Q ≤ maxQ - 1 := by omega
        have hmul := Nat.mul_le_mul_right P hQlt'
        have hsub : (maxQ - 1) * P + P = maxQ * P := by
          calc
            (maxQ - 1) * P + P = (maxQ - 1) * P + 1 * P := by rw [one_mul]
            _ = ((maxQ - 1) + 1) * P := by rw [Nat.add_mul]
            _ = maxQ * P := by congr 1; omega
        omega
  have hnatPred : M ≤ maxQ * P ↔ Q ≠ maxQ ∨ R = 0 := by
    rw [hMdec']
    have hPpos := Nat.two_pow_pos S0
    constructor
    · intro h
      by_contra hbad
      push_neg at hbad
      rcases hbad with ⟨hQeq, hRne⟩
      have hRge : 1 ≤ R := by omega
      rw [hQeq] at h
      omega
    · intro h
      by_cases hQmax : Q = maxQ
      · have hR0 : R = 0 := by
          rcases h with hQne | hR0
          · exact absurd hQmax hQne
          · exact hR0
        rw [hQmax, hR0]
        simp
      · have hQlt' : Q ≤ maxQ - 1 := by omega
        have hmul := Nat.mul_le_mul_right P hQlt'
        have hsub : (maxQ - 1) * P + P = maxQ * P := by
          calc
            (maxQ - 1) * P + P = (maxQ - 1) * P + 1 * P := by rw [one_mul]
            _ = ((maxQ - 1) + 1) * P := by rw [Nat.add_mul]
            _ = maxQ * P := by congr 1; omega
        have hRle := Nat.le_of_lt hRlt'
        omega
  have hpowmax : (maxQ + 1) * P = 2 ^ (l + 1) := by
    dsimp [maxQ, P]
    have hmax1 : 2 ^ (f.mBits + 1) - 1 + 1 = 2 ^ (f.mBits + 1) :=
      Nat.sub_add_cancel (Nat.two_pow_pos _)
    rw [hmax1, ← Nat.pow_add]
    congr 1
    dsimp [S0]
    omega
  have hnatMin : M < (maxQ + 1) * P := by
    have hmul := Nat.mul_le_mul_right P hQle
    have hRle := Nat.le_of_lt hRlt'
    have hmax : (maxQ + 1) * P = maxQ * P + P := by
      rw [Nat.add_mul, one_mul]
    rw [hMdec', hmax]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [habs, hmidFactor]
    rw [mul_lt_mul_iff_of_pos_right hbasepos]
    rw [Nat.cast_lt]
    exact hnatMid
  · rw [habs, hpredFactor]
    rw [mul_le_mul_iff_of_pos_right hbasepos]
    rw [Nat.cast_le]
    exact hnatPred
  · rw [habs, hminFactor]
    rw [mul_lt_mul_iff_of_pos_right hbasepos]
    rw [Nat.cast_lt, ← hpowmax]
    exact hnatMin

private theorem specS_at_boundary (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hK : FMulV3.specK f a b = (f.eMin : Int) - 1) :
    FMulV3.specS f a b = Nat.log2 (FMulV3.specM f a b) - f.mBits + 1 := by
  have hlog := specM_log2_bounds f hf a b
  let l := Nat.log2 (FMulV3.specM f a b)
  have hKdef : FMulV3.specK f a b =
      FMulV3.specE f a b + (l : Int) - 2 * (f.mBits : Int) := by
    dsimp [FMulV3.specK, l]
    ring
  have hnot : ¬ f.eMin ≤ FMulV3.specK f a b := by omega
  have hSsub := specS_sub_eq f a b hnot
  rw [show FMulV3.specS f a b =
      ((f.mBits : Int) + f.eMin - FMulV3.specE f a b).toNat from hSsub]
  have hle : f.mBits ≤ l := by omega
  have harg : (f.mBits : Int) + f.eMin - FMulV3.specE f a b =
      ((l - f.mBits + 1 : Nat) : Int) := by
    have hcast : ((l - f.mBits + 1 : Nat) : Int) =
        (l : Int) - (f.mBits : Int) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hle]
      push_cast
      ring
    rw [hcast]
    omega
  rw [harg, Int.toNat_natCast]

private theorem specQR_at_boundary (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hK : FMulV3.specK f a b = (f.eMin : Int) - 1)
    (hQmax : FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1) :
    FMulV3.specQ f a b = 2 ^ f.mBits - 1 ∧
      FMulV3.specR f a b =
        2 ^ (Nat.log2 (FMulV3.specM f a b) - f.mBits) +
          FMulV5.specNormalR f a b := by
  let M := FMulV3.specM f a b
  let S0 := Nat.log2 M - f.mBits
  let P := 2 ^ S0
  let Q := FMulV5.specNormalQ f a b
  let R := FMulV5.specNormalR f a b
  have hS : FMulV3.specS f a b = S0 + 1 := by
    simpa [S0] using specS_at_boundary f hf a b hK
  have hdec := specNormal_decomp f hf a b
  dsimp only at hdec
  rcases hdec with ⟨hQge, hQlt, hRlt, hMdec⟩
  have hMdec' : M = Q * P + R := by simpa [M, Q, R, P, S0] using hMdec
  have hRlt' : R < P := by simpa [R, P, S0] using hRlt
  have hQmax' : Q = 2 ^ (f.mBits + 1) - 1 := by simpa [Q] using hQmax
  have hQeq : Q = 2 ^ f.mBits * 2 - 1 := by
    rw [hQmax', Nat.pow_succ]
  have hMrew : M = (2 ^ f.mBits - 1) * 2 ^ (S0 + 1) + (P + R) := by
    rw [hMdec', hQeq]
    have h2S : 2 ^ (S0 + 1) = 2 * P := by
      dsimp [P]
      rw [Nat.pow_succ]
      ring
    rw [h2S]
    have hm1 : 1 ≤ 2 ^ f.mBits := Nat.one_le_two_pow
    -- normalise both sides with ring after eliminating small subtraction
    have hQrew : 2 ^ f.mBits * 2 - 1 = 2 * (2 ^ f.mBits - 1) + 1 := by omega
    rw [hQrew]
    ring
  have hPpos : 0 < P := Nat.two_pow_pos S0
  have h2Spos : 0 < 2 ^ (S0 + 1) := Nat.two_pow_pos _
  have hlo : (2 ^ f.mBits - 1) * 2 ^ (S0 + 1) ≤ M := by
    rw [hMrew]
    omega
  have hhi : M < ((2 ^ f.mBits - 1) + 1) * 2 ^ (S0 + 1) := by
    rw [hMrew]
    have h2S : 2 ^ (S0 + 1) = 2 * P := by
      dsimp [P]
      rw [Nat.pow_succ]
      ring
    rw [h2S]
    have hRltP := hRlt'
    have hm1 : 1 ≤ 2 ^ f.mBits := Nat.one_le_two_pow
    have hsub : (2 ^ f.mBits - 1) + 1 = 2 ^ f.mBits :=
      Nat.sub_add_cancel hm1
    rw [hsub]
    have : P + R < 2 * P := by omega
    -- ring with inequalities
    nlinarith
  have hQeq' : FMulV3.specQ f a b = 2 ^ f.mBits - 1 := by
    unfold FMulV3.specQ
    rw [hS]
    exact Nat.div_eq_of_lt_le hlo hhi
  have hReq' : FMulV3.specR f a b = P + R := by
    unfold FMulV3.specR
    rw [hS]
    change M % 2 ^ (S0 + 1) = P + R
    have hlt : P + R < 2 ^ (S0 + 1) := by
      have h2S : 2 ^ (S0 + 1) = 2 * P := by
        dsimp [P]
        rw [Nat.pow_succ]
        ring
      rw [h2S]
      omega
    rw [hMrew]
    rw [show (2 ^ f.mBits - 1) * 2 ^ (S0 + 1) =
        2 ^ (S0 + 1) * (2 ^ f.mBits - 1) by rw [Nat.mul_comm]]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  exact ⟨hQeq', by simpa [P, R, S0] using hReq'⟩

private theorem modelMul_finite_nonzero_expField (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    Model.expField (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) =
      (FMulV3.specExpInt f a b rm).toNat := by
  rw [modelMul_finite_nonzero_eq_toModel_FMulV3 f hf hpad a b d1 d2 hd1 hd2 ha hb rm hno]
  rw [toModel_FMulV3_spec_eq_ofFields f hf a b rm hno]
  rw [Model.expField_ofFields]
  have hExpLt := specExp_toNat_lt_two_pow f hf a b rm hno
  change (FMulV3.specExpInt f a b rm).toNat % 2 ^ f.eBits =
    (FMulV3.specExpInt f a b rm).toNat
  exact Nat.mod_eq_of_lt hExpLt

private theorem specQAfter_at_boundary (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hK : FMulV3.specK f a b = (f.eMin : Int) - 1)
    (hQmax : FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1)
    (hincN : FMulV5.specNormalIncrement f a b rm = 1) :
    FMulV3.specQAfter f a b rm = 2 ^ f.mBits := by
  let S0 := Nat.log2 (FMulV3.specM f a b) - f.mBits
  let P := 2 ^ S0
  let Q := FMulV5.specNormalQ f a b
  let R := FMulV5.specNormalR f a b
  have hS : FMulV3.specS f a b = S0 + 1 := by
    simpa [S0] using specS_at_boundary f hf a b hK
  have hQR := specQR_at_boundary f hf a b hK hQmax
  have hQv : FMulV3.specQ f a b = 2 ^ f.mBits - 1 := hQR.1
  have hRv : FMulV3.specR f a b = P + R := by
    simpa [P, R, S0] using hQR.2
  have hQAfter := specQAfter_eq_q_add_inc f a b rm
  have hm1 : 1 ≤ f.mBits := hf.2
  have hPpos : 0 < P := Nat.two_pow_pos S0
  have hQodd : (2 ^ f.mBits - 1) % 2 = 1 :=
    FAddV5IEEE.pow_two_sub_one_mod_two f.mBits hm1
  have hincN' : FAddV3.roundIncrement rm (FMulV3.specSign f a b) Q R S0 = 1 := by
    simpa [Q, R, S0, FMulV5.specNormalIncrement, FMulV5.specNormalQ,
      FMulV5.specNormalR] using hincN
  have hincSub : FAddV3.roundIncrement rm (FMulV3.specSign f a b)
      (2 ^ f.mBits - 1) (P + R) (S0 + 1) = 1 := by
    have hhalf : 2 ^ (S0 + 1 - 1) = P := by
      rw [show S0 + 1 - 1 = S0 by omega]
    cases rm with
    | RNE =>
        have hcond : 2 ^ (S0 + 1 - 1) < P + R ∨
            (P + R = 2 ^ (S0 + 1 - 1) ∧ (2 ^ f.mBits - 1) % 2 = 1) := by
          rw [hhalf]
          by_cases hR0 : R = 0
          · right
            simp [hR0, hQodd]
          · left
            omega
        unfold FAddV3.roundIncrement FAddV3.roundIncrementBool
        simp only [decide_eq_true_eq]
        rw [if_pos hcond]
    | RNA =>
        have hcond : 2 ^ (S0 + 1 - 1) ≤ P + R := by
          rw [hhalf]
          omega
        unfold FAddV3.roundIncrement FAddV3.roundIncrementBool
        simp only [decide_eq_true_eq]
        rw [if_pos hcond]
    | RUP =>
        have hsign : FMulV3.specSign f a b = false := by
          by_contra hs
          have hst : FMulV3.specSign f a b = true := by
            cases h : FMulV3.specSign f a b <;> simp_all
          unfold FAddV3.roundIncrement FAddV3.roundIncrementBool at hincN'
          simp [hst] at hincN'
        have hrpos : 0 < P + R := by omega
        unfold FAddV3.roundIncrement FAddV3.roundIncrementBool
        simp [hsign, hrpos]
    | RDN =>
        have hsign : FMulV3.specSign f a b = true := by
          by_contra hs
          have hsf : FMulV3.specSign f a b = false := by
            cases h : FMulV3.specSign f a b <;> simp_all
          unfold FAddV3.roundIncrement FAddV3.roundIncrementBool at hincN'
          simp [hsf] at hincN'
        have hrpos : 0 < P + R := by omega
        unfold FAddV3.roundIncrement FAddV3.roundIncrementBool
        simp [hsign, hrpos]
    | RTZ =>
        unfold FAddV3.roundIncrement FAddV3.roundIncrementBool at hincN'
        simp at hincN'
  rw [hQAfter, hQv, hRv, hS, hincSub]
  have hp : 1 ≤ 2 ^ f.mBits := Nat.one_le_two_pow
  omega

private theorem specTinyAfterRound_at_boundary (f : Format) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode)
    (hK : FMulV3.specK f a b = (f.eMin : Int) - 1) :
    FMulV5.specTinyAfterRound f a b rm =
      if FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1 then
        decide (FMulV5.specNormalIncrement f a b rm = 0)
      else true := by
  unfold FMulV5.specTinyAfterRound
  simp [hK]

private theorem isTinyAfterRounding_eq_false_of_expField_ne_zero
    {fmt : FloatFormat} (x : Model fmt)
    (hfin : Model.isFinite x = true) (hexp : Model.expField x ≠ 0) :
    Model.isTinyAfterRounding x = false := by
  unfold Model.isTinyAfterRounding
  have hbeq : (Model.expField x == 0) = false := by
    cases h : Model.expField x with
    | zero => exact absurd h hexp
    | succ n => simp
  simp [hfin, hbeq]

private theorem boundary_isTiny_false_of_inc (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm)
    (hK : FMulV3.specK f a b = (f.eMin : Int) - 1)
    (hQmax : FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1)
    (hincN : FMulV5.specNormalIncrement f a b rm = 1) :
    Model.isTinyAfterRounding
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) = false := by
  have hQAfter := specQAfter_at_boundary f hf a b rm hK hQmax hincN
  have hnotnormal : ¬ f.eMin ≤ FMulV3.specK f a b := by omega
  have hExpInt : FMulV3.specExpInt f a b rm = 1 := by
    unfold FMulV3.specExpInt
    rw [if_neg hnotnormal]
    simp [hQAfter]
  have hexp := modelMul_finite_nonzero_expField f hf hpad a b d1 d2 hd1 hd2
    ha hb rm hno
  have hfin := modelMul_finite_nonzero_finite f hf hpad a b d1 d2 hd1 hd2
    ha hb rm hno
  apply isTinyAfterRounding_eq_false_of_expField_ne_zero
  · exact hfin
  · rw [hexp, hExpInt]
    norm_num

private theorem boundary_incR (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (hK : FMulV3.specK f a b = (f.eMin : Int) - 1)
    (hQmax : FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1) :
    let S0 := Nat.log2 (FMulV3.specM f a b) - f.mBits
    let R := FMulV5.specNormalR f a b
    let half := 2 ^ (S0 - 1)
    (FMulV5.specNormalIncrement f a b .RNE = 1 ↔ half ≤ R) ∧
      (FMulV5.specNormalIncrement f a b .RNA = 1 ↔ half ≤ R) ∧
      (FMulV5.specNormalIncrement f a b .RTZ = 0) ∧
      (FMulV5.specNormalIncrement f a b .RUP = 1 ↔
        FMulV3.specSign f a b = false ∧ 0 < R) ∧
      (FMulV5.specNormalIncrement f a b .RDN = 1 ↔
        FMulV3.specSign f a b = true ∧ 0 < R) := by
  set S0 := Nat.log2 (FMulV3.specM f a b) - f.mBits with hS0
  set Q := FMulV5.specNormalQ f a b with hQ
  set R := FMulV5.specNormalR f a b with hRdef
  set half := 2 ^ (S0 - 1) with hhalf
  have hlog := specM_log2_bounds f hf a b
  have hS0ge1 : 1 ≤ S0 := by
    have hm1 : 1 ≤ f.mBits := hf.2
    omega
  have hQeq : Q = 2 ^ (f.mBits + 1) - 1 := hQmax
  have hQodd : Q % 2 = 1 := by
    rw [hQeq]
    exact FAddV5IEEE.pow_two_sub_one_mod_two (f.mBits + 1) (by omega)
  have hhalfEq : 2 ^ (S0 - 1) = half := hhalf.symm
  have hincDef (rm : Fpu.RoundingMode) :
      FMulV5.specNormalIncrement f a b rm =
        if FAddV3.roundIncrementBool rm (FMulV3.specSign f a b)
            Q R S0 then 1 else 0 := by
    unfold FMulV5.specNormalIncrement FAddV3.roundIncrement
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hincDef]
    unfold FAddV3.roundIncrementBool
    have hcond : decide (2 ^ (S0 - 1) < R ∨
        (R = 2 ^ (S0 - 1) ∧ Q % 2 = 1)) = decide (half ≤ R) := by
      apply decide_eq_decide.mpr
      constructor
      · rintro (hlt | ⟨heq, _⟩)
        · exact le_of_lt (by simpa [half] using hlt)
        · exact le_of_eq (by simpa [half] using heq.symm)
      · intro hle
        have hle' : 2 ^ (S0 - 1) ≤ R := by simpa [half] using hle
        rcases lt_or_eq_of_le hle' with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq.symm, hQodd⟩
    simp only [hcond]
    change (if decide (half ≤ R) = true then 1 else 0) = 1 ↔ half ≤ R
    by_cases hR : half ≤ R <;> simp [hR]
  · rw [hincDef]
    unfold FAddV3.roundIncrementBool
    have hcond : decide (2 ^ (S0 - 1) ≤ R) = decide (half ≤ R) := by
      congr 1
    simp only [hcond]
    change (if decide (half ≤ R) = true then 1 else 0) = 1 ↔ half ≤ R
    by_cases hR : half ≤ R <;> simp [hR]
  · rw [hincDef]
    unfold FAddV3.roundIncrementBool
    simp
  · rw [hincDef]
    unfold FAddV3.roundIncrementBool
    simp only [decide_eq_true_eq]
    by_cases hs : FMulV3.specSign f a b = false
    · by_cases hR : 0 < R
      · simp [hs, hR]
      · have hR0 : R = 0 := by omega
        simp [hs, hR, hR0]
    · have hst : FMulV3.specSign f a b = true := by
        cases h : FMulV3.specSign f a b <;> simp_all
      simp [hst, hs]
  · rw [hincDef]
    unfold FAddV3.roundIncrementBool
    simp only [decide_eq_true_eq]
    by_cases hs : FMulV3.specSign f a b = true
    · by_cases hR : 0 < R
      · simp [hs, hR]
      · have hR0 : R = 0 := by omega
        simp [hs, hR, hR0]
    · have hsf : FMulV3.specSign f a b = false := by
        cases h : FMulV3.specSign f a b <;> simp_all
      simp [hsf, hs]

private def tinyBoundaryThreshold (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (rm : Fpu.RoundingMode) : Prop :=
  let exact : FloatLib.Numerics.Dyadic :=
    ⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩
  match FAddV5IEEE.toIEEEMode rm with
  | .nearest | .nearestAway =>
      |exact.toReal| < (Model.underflowMidpoint (toFloatFormat f hf)).toReal
  | .towardZero =>
      |exact.toReal| < (Model.minNormalDyadic (toFloatFormat f hf)).toReal
  | .up | .down | .away =>
      if (FAddV5IEEE.toIEEEMode rm).roundsAwayFromZero exact.negative then
        |exact.toReal| ≤ (Model.underflowPredecessor (toFloatFormat f hf)).toReal
      else
        |exact.toReal| < (Model.minNormalDyadic (toFloatFormat f hf)).toReal

private theorem boundary_threshold_iff_inc_zero (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode)
    (hK : FMulV3.specK f a b = (f.eMin : Int) - 1)
    (hQmax : FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1) :
    tinyBoundaryThreshold f hf a b d1 d2 rm ↔
      FMulV5.specNormalIncrement f a b rm = 0 := by
  let S0 := Nat.log2 (FMulV3.specM f a b) - f.mBits
  let R := FMulV5.specNormalR f a b
  let half := 2 ^ (S0 - 1)
  have hcomp := tiny_boundary_comparisons f hf a b d1 d2 hd1 hd2 ha hb hK
  dsimp only at hcomp
  rcases hcomp with ⟨hMid, hPred, hMin⟩
  have hIncR := boundary_incR f hf a b hK hQmax
  dsimp only at hIncR
  rcases hIncR with ⟨hRNE, hRNA, hRTZ, hRUP, hRDN⟩
  have hinc_le : FMulV5.specNormalIncrement f a b rm ≤ 1 := by
    unfold FMulV5.specNormalIncrement
    exact FAddV5IEEE.roundIncrement_le_one rm (FMulV3.specSign f a b)
      (FMulV5.specNormalQ f a b) (FMulV5.specNormalR f a b) S0
  have hsign : (⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).negative =
      FMulV3.specSign f a b := (specSign_eq_dyadic f hf a b d1 d2 hd1 hd2).symm
  have hxor : (Bool.xor d1.negative d2.negative) = FMulV3.specSign f a b :=
    (specSign_eq_dyadic f hf a b d1 d2 hd1 hd2).symm
  cases rm with
  | RNE =>
      unfold tinyBoundaryThreshold
      dsimp only
      change (|(⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| <
          (Model.underflowMidpoint (toFloatFormat f hf)).toReal) ↔
        FMulV5.specNormalIncrement f a b .RNE = 0
      rw [hMid]
      have hnot : ¬(FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1 ∧
          half ≤ FMulV5.specNormalR f a b) ↔
          ¬(half ≤ FMulV5.specNormalR f a b) := by
        simp [hQmax]
      rw [hnot, ← hRNE]
      constructor <;> intro h
      · omega
      · omega
  | RNA =>
      unfold tinyBoundaryThreshold
      dsimp only
      change (|(⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| <
          (Model.underflowMidpoint (toFloatFormat f hf)).toReal) ↔
        FMulV5.specNormalIncrement f a b .RNA = 0
      rw [hMid]
      have hnot : ¬(FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1 ∧
          half ≤ FMulV5.specNormalR f a b) ↔
          ¬(half ≤ FMulV5.specNormalR f a b) := by
        simp [hQmax]
      rw [hnot, ← hRNA]
      constructor <;> intro h
      · omega
      · omega
  | RTZ =>
      unfold tinyBoundaryThreshold
      dsimp only
      change (|(⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| <
          (Model.minNormalDyadic (toFloatFormat f hf)).toReal) ↔
        FMulV5.specNormalIncrement f a b .RTZ = 0
      exact iff_of_true hMin hRTZ
  | RUP =>
      unfold tinyBoundaryThreshold
      dsimp only
      simp only [FAddV5IEEE.toIEEEMode]
      by_cases hs : FMulV3.specSign f a b = false
      · have hx0 : (Bool.xor d1.negative d2.negative) = false := by
          rw [hxor]
          exact hs
        rw [hx0] at hPred hMin
        rw [hx0]
        simp only [Model.IEEERoundingMode.roundsAwayFromZero, Bool.not_false,
          Bool.not_true, Bool.false_eq_true, eq_self_iff_true, if_true, if_false]
        rw [hPred]
        have hpred : (FMulV5.specNormalQ f a b ≠ 2 ^ (f.mBits + 1) - 1 ∨
            FMulV5.specNormalR f a b = 0) ↔ FMulV5.specNormalR f a b = 0 := by
          simp [hQmax]
        rw [hpred]
        have hinc1 : FMulV5.specNormalIncrement f a b .RUP = 1 ↔
            0 < FMulV5.specNormalR f a b := by
          simpa [hs] using hRUP
        constructor
        · intro hR0
          by_contra hne
          have h1 : FMulV5.specNormalIncrement f a b .RUP = 1 := by omega
          have hpos := hinc1.mp h1
          omega
        · intro hinc0
          by_contra hRne
          have hpos : 0 < FMulV5.specNormalR f a b := by omega
          have h1 := hinc1.mpr hpos
          omega
      · have hst : FMulV3.specSign f a b = true := by
          cases h : FMulV3.specSign f a b <;> simp_all
        have hx1 : (Bool.xor d1.negative d2.negative) = true := by
          rw [hxor]
          exact hst
        rw [hx1] at hPred hMin
        rw [hx1]
        simp only [FAddV5IEEE.toIEEEMode, Model.IEEERoundingMode.roundsAwayFromZero,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true,
          if_true, if_false]
        have hnot1 : FMulV5.specNormalIncrement f a b .RUP ≠ 1 := by
          intro h1
          have hc := hRUP.mp h1
          simp [hst] at hc
        have hinc0 : FMulV5.specNormalIncrement f a b .RUP = 0 := by omega
        exact iff_of_true hMin hinc0
  | RDN =>
      unfold tinyBoundaryThreshold
      dsimp only
      simp only [FAddV5IEEE.toIEEEMode]
      by_cases hs : FMulV3.specSign f a b = false
      · have hx0 : (Bool.xor d1.negative d2.negative) = false := by
          rw [hxor]
          exact hs
        rw [hx0] at hPred hMin
        rw [hx0]
        simp only [Model.IEEERoundingMode.roundsAwayFromZero, Bool.not_false,
          Bool.not_true, Bool.false_eq_true, eq_self_iff_true, if_true, if_false]
        have hnot1 : FMulV5.specNormalIncrement f a b .RDN ≠ 1 := by
          intro h1
          have hc := hRDN.mp h1
          simp [hs] at hc
        have hinc0 : FMulV5.specNormalIncrement f a b .RDN = 0 := by omega
        exact iff_of_true hMin hinc0
      · have hst : FMulV3.specSign f a b = true := by
          cases h : FMulV3.specSign f a b <;> simp_all
        have hx1 : (Bool.xor d1.negative d2.negative) = true := by
          rw [hxor]
          exact hst
        rw [hx1] at hPred hMin
        rw [hx1]
        simp only [FAddV5IEEE.toIEEEMode, Model.IEEERoundingMode.roundsAwayFromZero,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, eq_self_iff_true,
          if_true, if_false]
        rw [hPred]
        have hpred : (FMulV5.specNormalQ f a b ≠ 2 ^ (f.mBits + 1) - 1 ∨
            FMulV5.specNormalR f a b = 0) ↔ FMulV5.specNormalR f a b = 0 := by
          simp [hQmax]
        rw [hpred]
        have hinc1 : FMulV5.specNormalIncrement f a b .RDN = 1 ↔
            0 < FMulV5.specNormalR f a b := by
          simpa [hst] using hRDN
        constructor
        · intro hR0
          by_contra hne
          have h1 : FMulV5.specNormalIncrement f a b .RDN = 1 := by omega
          have hpos := hinc1.mp h1
          omega
        · intro hinc0
          by_contra hRne
          have hpos : 0 < FMulV5.specNormalR f a b := by omega
          have h1 := hinc1.mpr hpos
          omega

private theorem underflowPredecessor_toReal_lt_underflowMidpoint
    (f : Format) (hf : f.Valid) :
    (Model.underflowPredecessor (toFloatFormat f hf)).toReal <
      (Model.underflowMidpoint (toFloatFormat f hf)).toReal := by
  rw [underflowPredecessor_toReal_eq f hf, underflowMidpoint_toReal_eq f hf]
  let c := (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent - 2)
  have hcpos : 0 < c := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hfac : (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent - 1) = c * 2 := by
    dsimp [c]
    rw [show (toFloatFormat f hf).minSubnormalExponent - 1 =
        ((toFloatFormat f hf).minSubnormalExponent - 2) + 1 by omega]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [hfac]
  have hcoeffNat : (2 ^ (f.mBits + 1) - 1) * 2 < 2 ^ (f.mBits + 2) - 1 := by
    have hpow : 2 ^ (f.mBits + 2) = 2 * 2 ^ (f.mBits + 1) := by
      rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (f.mBits + 1) := Nat.one_le_two_pow
    omega
  have hcoeff : (((2 ^ (f.mBits + 1) - 1 : Nat) : ℝ) * 2) <
      ((2 ^ (f.mBits + 2) - 1 : Nat) : ℝ) := by exact_mod_cast hcoeffNat
  calc
    (((2 ^ (f.mBits + 1) - 1 : Nat) : ℝ) * (c * 2))
        = ((((2 ^ (f.mBits + 1) - 1 : Nat) : ℝ) * 2) * c) := by ring
    _ < (((2 ^ (f.mBits + 2) - 1 : Nat) : ℝ) * c) :=
        mul_lt_mul_of_pos_right hcoeff hcpos

private theorem abs_product_toReal_lt_predecessor_of_K_lt (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hKlt : FMulV3.specK f a b < (f.eMin : Int) - 1) :
    |(⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| <
      (Model.underflowPredecessor (toFloatFormat f hf)).toReal := by
  let M := FMulV3.specM f a b
  let l := Nat.log2 M
  let E := FMulV3.specE f a b
  let base : ℝ := (2 : ℝ) ^ (E - 2 * (f.mBits : Int))
  have hMne : M ≠ 0 := specM_ne_zero_any f hf a b
  have hKdef : FMulV3.specK f a b = E + (l : Int) - 2 * (f.mBits : Int) := by
    dsimp [FMulV3.specK, E, l, M]
    ring
  have hbasepos : 0 < base := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have habs : |(⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| =
      (M : ℝ) * base := by
    simpa [M, base, E] using abs_product_toReal_eq f hf a b d1 d2 hd1 hd2 ha hb
  have hMltNat : M < 2 ^ (l + 1) := by
    dsimp [l]
    exact Nat.lt_log2_self
  have hMlt : (M : ℝ) < (2 : ℝ) ^ ((l + 1 : Nat) : Int) := by
    have hcast : (M : ℝ) < ((2 ^ (l + 1) : Nat) : ℝ) := by exact_mod_cast hMltNat
    have hpow : ((2 ^ (l + 1) : Nat) : ℝ) = (2 : ℝ) ^ ((l + 1 : Nat) : Int) := by
      rw [zpow_natCast, Nat.cast_pow]
      norm_num
    rwa [hpow] at hcast
  have hstep : (M : ℝ) * base < (2 : ℝ) ^ (FMulV3.specK f a b + 1) := by
    calc
      (M : ℝ) * base < (2 : ℝ) ^ ((l + 1 : Nat) : Int) * base :=
        mul_lt_mul_of_pos_right hMlt hbasepos
      _ = (2 : ℝ) ^ ((l + 1 : Nat) : Int) *
            (2 : ℝ) ^ (E - 2 * (f.mBits : Int)) := rfl
      _ = (2 : ℝ) ^ (((l + 1 : Nat) : Int) + (E - 2 * (f.mBits : Int))) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = (2 : ℝ) ^ (FMulV3.specK f a b + 1) := by
        congr 1
        omega
  have hKle : FMulV3.specK f a b + 1 ≤ (f.eMin : Int) - 1 := by omega
  have hpowle : (2 : ℝ) ^ (FMulV3.specK f a b + 1) ≤
      (2 : ℝ) ^ ((f.eMin : Int) - 1) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hKle
  have hpred : (2 : ℝ) ^ ((f.eMin : Int) - 1) <
      (Model.underflowPredecessor (toFloatFormat f hf)).toReal := by
    rw [underflowPredecessor_toReal_eq f hf]
    have hmin := FAddV5IEEE.minSubnormalExponent_toFloatFormat f hf
    have hcoeffNat : 2 ^ f.mBits < 2 ^ (f.mBits + 1) - 1 := by
      have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
        rw [Nat.pow_succ]
        ring
      have hm1 : 2 ≤ 2 ^ f.mBits := by
        have h := Nat.pow_le_pow_right (n := 2) (by decide) hf.2
        simpa using h
      omega
    have hcoeff : (2 : ℝ) ^ ((f.mBits : Int)) <
        ((2 ^ (f.mBits + 1) - 1 : Nat) : ℝ) := by
      have hcast : ((2 ^ f.mBits : Nat) : ℝ) <
          ((2 ^ (f.mBits + 1) - 1 : Nat) : ℝ) := by exact_mod_cast hcoeffNat
      rw [show ((2 ^ f.mBits : Nat) : ℝ) = (2 : ℝ) ^ ((f.mBits : Int)) by
        rw [zpow_natCast, Nat.cast_pow]
        norm_num] at hcast
      exact hcast
    have hpowne : (0 : ℝ) < (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent - 1) :=
      zpow_pos (by norm_num : (0 : ℝ) < 2) _
    have hstep2 : (2 : ℝ) ^ ((f.mBits : Int)) *
        (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent - 1) <
        ((2 ^ (f.mBits + 1) - 1 : Nat) : ℝ) *
          (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent - 1) :=
      mul_lt_mul_of_pos_right hcoeff hpowne
    have heq : (2 : ℝ) ^ ((f.mBits : Int)) *
        (2 : ℝ) ^ ((toFloatFormat f hf).minSubnormalExponent - 1) =
        (2 : ℝ) ^ ((f.eMin : Int) - 1) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      rw [hmin]
      ring
    rwa [heq] at hstep2
  rw [habs]
  exact lt_of_lt_of_le (lt_of_lt_of_le hstep hpowle) hpred.le

private theorem minNormal_le_abs_product_of_K_ge (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (hKge : (f.eMin : Int) ≤ FMulV3.specK f a b) :
    (Model.minNormalDyadic (toFloatFormat f hf)).toReal ≤
      |(⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| := by
  let M := FMulV3.specM f a b
  let l := Nat.log2 M
  let E := FMulV3.specE f a b
  let base : ℝ := (2 : ℝ) ^ (E - 2 * (f.mBits : Int))
  have hMne : M ≠ 0 := specM_ne_zero_any f hf a b
  have hKdef : FMulV3.specK f a b = E + (l : Int) - 2 * (f.mBits : Int) := by
    dsimp [FMulV3.specK, E, l, M]
    ring
  have hbasepos : 0 < base := zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have habs : |(⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| =
      (M : ℝ) * base := by
    simpa [M, base, E] using abs_product_toReal_eq f hf a b d1 d2 hd1 hd2 ha hb
  have hMgeNat : 2 ^ l ≤ M := Nat.log2_self_le hMne
  have hMge : (2 : ℝ) ^ ((l : Int)) ≤ (M : ℝ) := by
    have hcast : ((2 ^ l : Nat) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMgeNat
    have hpow : ((2 ^ l : Nat) : ℝ) = (2 : ℝ) ^ ((l : Int)) := by
      rw [zpow_natCast, Nat.cast_pow]
      norm_num
    rwa [hpow] at hcast
  have hstep : (2 : ℝ) ^ (FMulV3.specK f a b) ≤ (M : ℝ) * base := by
    calc
      (2 : ℝ) ^ (FMulV3.specK f a b)
          = (2 : ℝ) ^ ((l : Int)) * base := by
            dsimp [base]
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1
            omega
      _ ≤ (M : ℝ) * base := mul_le_mul_of_nonneg_right hMge hbasepos.le
  rw [minNormal_toReal_eq f hf, habs]
  exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hKge) hstep

private theorem tinyBoundaryThreshold_of_le_predecessor (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (rm : Fpu.RoundingMode)
    (hle : |(⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).toReal| ≤
      (Model.underflowPredecessor (toFloatFormat f hf)).toReal) :
    tinyBoundaryThreshold f hf a b d1 d2 rm := by
  have hMid := underflowPredecessor_toReal_lt_underflowMidpoint f hf
  have hMin := FAddV5IEEE.underflowPredecessor_toReal_lt_minNormal f hf
  cases rm with
  | RNE =>
      unfold tinyBoundaryThreshold
      dsimp only
      exact lt_of_le_of_lt hle hMid
  | RNA =>
      unfold tinyBoundaryThreshold
      dsimp only
      exact lt_of_le_of_lt hle hMid
  | RTZ =>
      unfold tinyBoundaryThreshold
      dsimp only
      exact lt_of_le_of_lt hle hMin
  | RUP =>
      unfold tinyBoundaryThreshold
      dsimp only
      simp only [FAddV5IEEE.toIEEEMode]
      by_cases hcond : (Model.IEEERoundingMode.up.roundsAwayFromZero
          (⟨Bool.xor d1.negative d2.negative,
            d1.significand * d2.significand,
            d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).negative) = true
      · simp [hcond]
        exact hle
      · have hcf : (Model.IEEERoundingMode.up.roundsAwayFromZero
            (⟨Bool.xor d1.negative d2.negative,
              d1.significand * d2.significand,
              d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).negative) = false := by
          cases h : Model.IEEERoundingMode.up.roundsAwayFromZero
              (⟨Bool.xor d1.negative d2.negative,
                d1.significand * d2.significand,
                d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).negative <;> simp_all
        simp [hcf]
        exact lt_of_le_of_lt hle hMin
  | RDN =>
      unfold tinyBoundaryThreshold
      dsimp only
      simp only [FAddV5IEEE.toIEEEMode]
      by_cases hcond : (Model.IEEERoundingMode.down.roundsAwayFromZero
          (⟨Bool.xor d1.negative d2.negative,
            d1.significand * d2.significand,
            d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).negative) = true
      · simp [hcond]
        exact hle
      · have hcf : (Model.IEEERoundingMode.down.roundsAwayFromZero
            (⟨Bool.xor d1.negative d2.negative,
              d1.significand * d2.significand,
              d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).negative) = false := by
          cases h : Model.IEEERoundingMode.down.roundsAwayFromZero
              (⟨Bool.xor d1.negative d2.negative,
                d1.significand * d2.significand,
                d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic).negative <;> simp_all
        simp [hcf]
        exact lt_of_le_of_lt hle hMin

private theorem dyadicIsTinyAfterRounding_true_of_threshold (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (rm : Fpu.RoundingMode)
    (rounded : Model (toFloatFormat f hf))
    (hth : tinyBoundaryThreshold f hf a b d1 d2 rm) :
    Model.dyadicIsTinyAfterRounding (toFloatFormat f hf) (FAddV5IEEE.toIEEEMode rm)
      (⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic) rounded = true := by
  let exact : FloatLib.Numerics.Dyadic :=
    ⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩
  change Model.dyadicIsTinyAfterRounding (toFloatFormat f hf)
    (FAddV5IEEE.toIEEEMode rm) exact rounded = true
  rw [Model.dyadicIsTinyAfterRounding_eq_true_iff]
  by_cases ht : Model.isTinyAfterRounding rounded = true
  · exact Or.inl ht
  · have htf : Model.isTinyAfterRounding rounded = false := by
      cases h : Model.isTinyAfterRounding rounded <;> simp_all
    right
    refine ⟨htf, ?_⟩
    have hmag : ({ exact with negative := false } : FloatLib.Numerics.Dyadic).toReal =
        |exact.toReal| := Model.Dyadic.toReal_magnitude exact
    rw [hmag]
    change tinyBoundaryThreshold f hf a b d1 d2 rm
    exact hth

private theorem dyadicIsTinyAfterRounding_false_of_not_threshold (f : Format)
    (hf : f.Valid) (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (rm : Fpu.RoundingMode)
    (rounded : Model (toFloatFormat f hf))
    (hNotTiny : Model.isTinyAfterRounding rounded = false)
    (hth : ¬ tinyBoundaryThreshold f hf a b d1 d2 rm) :
    Model.dyadicIsTinyAfterRounding (toFloatFormat f hf) (FAddV5IEEE.toIEEEMode rm)
      (⟨Bool.xor d1.negative d2.negative,
        d1.significand * d2.significand,
        d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic) rounded = false := by
  let exact : FloatLib.Numerics.Dyadic :=
    ⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩
  change Model.dyadicIsTinyAfterRounding (toFloatFormat f hf)
    (FAddV5IEEE.toIEEEMode rm) exact rounded = false
  apply Bool.eq_false_iff.mpr
  intro htrue
  rw [Model.dyadicIsTinyAfterRounding_eq_true_iff] at htrue
  rcases htrue with ht | ⟨_, hcomp⟩
  · rw [hNotTiny] at ht
    simp at ht
  · have hmag : ({ exact with negative := false } : FloatLib.Numerics.Dyadic).toReal =
        |exact.toReal| := Model.Dyadic.toReal_magnitude exact
    rw [hmag] at hcomp
    change tinyBoundaryThreshold f hf a b d1 d2 rm at hcomp
    exact hth hcomp

private theorem dyadicIsTinyAfterRounding_eq_specTinyAfterRound (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode)
    (hno : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    Model.dyadicIsTinyAfterRounding (toFloatFormat f hf) (FAddV5IEEE.toIEEEMode rm)
        (⟨Bool.xor d1.negative d2.negative,
          d1.significand * d2.significand,
          d1.exponent + d2.exponent⟩ : FloatLib.Numerics.Dyadic)
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm)) =
      FMulV5.specTinyAfterRound f a b rm := by
  let exact : FloatLib.Numerics.Dyadic :=
    ⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩
  let rounded : Model (toFloatFormat f hf) :=
    Model.mul (toModel f hf a) (toModel f hf b) (mode := FAddV5IEEE.toIEEEMode rm)
  change Model.dyadicIsTinyAfterRounding (toFloatFormat f hf)
    (FAddV5IEEE.toIEEEMode rm) exact rounded = FMulV5.specTinyAfterRound f a b rm
  by_cases hKlt : FMulV3.specK f a b < (f.eMin : Int) - 1
  · have hprec := abs_product_toReal_lt_predecessor_of_K_lt f hf a b d1 d2 hd1 hd2 ha hb hKlt
    have hThresh := tinyBoundaryThreshold_of_le_predecessor f hf a b d1 d2 rm hprec.le
    have hDtrue := dyadicIsTinyAfterRounding_true_of_threshold f hf a b d1 d2 rm rounded hThresh
    have hSpec : FMulV5.specTinyAfterRound f a b rm = true := by
      unfold FMulV5.specTinyAfterRound
      simp [hKlt]
    rw [hSpec, hDtrue]
  · by_cases hKgt : (f.eMin : Int) - 1 < FMulV3.specK f a b
    · have hnormal : f.eMin ≤ FMulV3.specK f a b := by omega
      have hSpec : FMulV5.specTinyAfterRound f a b rm = false := by
        unfold FMulV5.specTinyAfterRound
        simp [hKlt, hKgt]
      have hNotTiny : Model.isTinyAfterRounding rounded = false := by
        have hExpPos : 0 < FMulV3.specExpInt f a b rm := by
          unfold FMulV3.specExpInt
          rw [if_pos hnormal]
          have hbias : f.eMin + (f.bias : Int) = 1 := by unfold Format.eMin; ring
          have hcarr : 0 ≤ (if FMulV3.specQAfter f a b rm = 2 ^ (f.mBits + 1) then
              (1 : Int) else 0) := by split <;> omega
          omega
        have hnonneg := specExpInt_nonneg f hf a b rm
        have hExpNe : (FMulV3.specExpInt f a b rm).toNat ≠ 0 := by
          intro h0
          have hcast := Int.toNat_of_nonneg hnonneg
          rw [h0] at hcast
          norm_num at hcast
          omega
        have hExp := modelMul_finite_nonzero_expField f hf hpad a b d1 d2 hd1 hd2
          ha hb rm hno
        have hfin := modelMul_finite_nonzero_finite f hf hpad a b d1 d2 hd1 hd2
          ha hb rm hno
        apply isTinyAfterRounding_eq_false_of_expField_ne_zero
        · exact hfin
        · rw [hExp]
          exact hExpNe
      have hMin := minNormal_le_abs_product_of_K_ge f hf a b d1 d2 hd1 hd2 ha hb hnormal
      have hMidlt := FAddV5IEEE.underflowMidpoint_toReal_lt_minNormal f hf
      have hPredlt := FAddV5IEEE.underflowPredecessor_toReal_lt_minNormal f hf
      have hThreshFalse : ¬ tinyBoundaryThreshold f hf a b d1 d2 rm := by
        intro hth
        cases rm <;>
          simp [tinyBoundaryThreshold, FAddV5IEEE.toIEEEMode,
            Model.IEEERoundingMode.roundsAwayFromZero] at hth
        all_goals first
          | linarith [hMin, hMidlt, hPredlt]
          | (split_ifs at hth <;> linarith [hMin, hMidlt, hPredlt])
      have hDfalse := dyadicIsTinyAfterRounding_false_of_not_threshold f hf a b d1 d2 rm rounded
        hNotTiny hThreshFalse
      rw [hSpec, hDfalse]
    · have hKeq : FMulV3.specK f a b = (f.eMin : Int) - 1 := by omega
      have hSpecB := specTinyAfterRound_at_boundary f a b rm hKeq
      have hinc_le : FMulV5.specNormalIncrement f a b rm ≤ 1 := by
        unfold FMulV5.specNormalIncrement
        exact FAddV5IEEE.roundIncrement_le_one rm (FMulV3.specSign f a b)
          (FMulV5.specNormalQ f a b) (FMulV5.specNormalR f a b)
          (Nat.log2 (FMulV3.specM f a b) - f.mBits)
      by_cases hQmax : FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1
      · have hThreshIff := boundary_threshold_iff_inc_zero f hf a b d1 d2 hd1 hd2
          ha hb rm hKeq hQmax
        by_cases hinc0 : FMulV5.specNormalIncrement f a b rm = 0
        · have hRhs : (if FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1 then
              decide (FMulV5.specNormalIncrement f a b rm = 0) else true) = true := by
            rw [if_pos hQmax]
            exact decide_eq_true hinc0
          have hThresh := hThreshIff.mpr hinc0
          have hDtrue := dyadicIsTinyAfterRounding_true_of_threshold f hf a b d1 d2 rm rounded hThresh
          rw [hSpecB, hRhs, hDtrue]
        · have hinc1 : FMulV5.specNormalIncrement f a b rm = 1 := by omega
          have hRhs : (if FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1 then
              decide (FMulV5.specNormalIncrement f a b rm = 0) else true) = false := by
            rw [if_pos hQmax]
            exact decide_eq_false hinc0
          have hNotTiny := boundary_isTiny_false_of_inc f hf hpad a b d1 d2 hd1 hd2
            ha hb rm hno hKeq hQmax hinc1
          have hThreshFalse : ¬ tinyBoundaryThreshold f hf a b d1 d2 rm := by
            intro hth
            have hinc := hThreshIff.mp hth
            omega
          have hDfalse := dyadicIsTinyAfterRounding_false_of_not_threshold f hf a b d1 d2 rm
            rounded hNotTiny hThreshFalse
          rw [hSpecB, hRhs, hDfalse]
      · have hRhs : (if FMulV5.specNormalQ f a b = 2 ^ (f.mBits + 1) - 1 then
            decide (FMulV5.specNormalIncrement f a b rm = 0) else true) = true := by
          rw [if_neg hQmax]
        have hcomp := tiny_boundary_comparisons f hf a b d1 d2 hd1 hd2 ha hb hKeq
        dsimp only at hcomp
        have hThresh : tinyBoundaryThreshold f hf a b d1 d2 rm := by
          apply tinyBoundaryThreshold_of_le_predecessor f hf a b d1 d2 rm
          exact hcomp.2.1.mpr (Or.inl hQmax)
        have hDtrue := dyadicIsTinyAfterRounding_true_of_threshold f hf a b d1 d2 rm rounded hThresh
        rw [hSpecB, hRhs, hDtrue]

private theorem isNaN_FAddV4_inf (f : Format) (hf : f.Valid) (sign : Bool) :
    f.isNaN (FAddV4.inf f sign) = false := by
  unfold FAddV4.inf Format.isNaN
  rw [FAddV5IEEE.manField_pack_pad]
  simp

private theorem isNaN_FAddV4_maxFinite (f : Format) (hf : f.Valid) (sign : Bool) :
    f.isNaN (FAddV4.maxFinite f sign) = false := by
  unfold FAddV4.maxFinite Format.isNaN
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  have hlt : 2 ^ f.eBits - 2 < 2 ^ f.eBits := by omega
  rw [FAddV5IEEE.expField_pack_pad]
  have hexp : (BitVec.ofNat f.eBits (2 ^ f.eBits - 2)).toNat = 2 ^ f.eBits - 2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [hexp]
  have hne : 2 ^ f.eBits - 2 ≠ 2 ^ f.eBits - 1 := by omega
  simp [hne]

private theorem isNaN_FMulV4_spec_of_finite_nonzero (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    f.isNaN (FMulV4.spec f a b rm) = false := by
  rw [FMulV4.spec_eq_finiteSpec_of_finiteNonzero f a b ha hb rm]
  unfold FMulV4.finiteSpec
  by_cases hov : ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm
  · rw [if_pos hov, FAddV5IEEE.overflowResult_eq_if]
    split_ifs
    · exact isNaN_FAddV4_inf f hf (FMulV3.specSign f a b)
    · exact isNaN_FAddV4_maxFinite f hf (FMulV3.specSign f a b)
  · rw [if_neg hov]
    exact isNaN_FMulV3_spec f hf a b rm hov

private theorem resultAgrees_finite_nonzero (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    resultAgrees f (toFloatFormat f hf) (FMulV4.spec f a b rm)
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) := by
  have hnanOurs := isNaN_FMulV4_spec_of_finite_nonzero f hf a b ha hb rm
  have hmodelEq := modelMul_finite_nonzero_eq_toModel_FMulV4 f hf hpad a b d1 d2
    hd1 hd2 ha hb rm
  have hnanRef : Model.isNaN
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) = false := by
    rw [hmodelEq, FAddV5IEEE.isNaN_toModel]
    exact hnanOurs
  have hbits : (FMulV4.spec f a b rm).toNat =
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)).toNatBits := by
    rw [modelMul_finite_nonzero_toNat f hf hpad a b d1 d2 hd1 hd2 ha hb rm]
  exact Or.inr ⟨hnanOurs, hnanRef, hbits⟩

private theorem specTinyAfterRound_false_of_overflowCond (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hov : ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    FMulV5.specTinyAfterRound f a b rm = false := by
  have hKge : (f.eMin : Int) ≤ FMulV3.specK f a b := by
    by_contra h
    have hlt : FMulV3.specK f a b < f.eMin := by omega
    have hsub : FMulV3.specExpInt f a b rm =
        if FMulV3.specQAfter f a b rm = 2 ^ f.mBits then (1 : Int) else 0 := by
      unfold FMulV3.specExpInt
      rw [if_neg (by omega : ¬ f.eMin ≤ FMulV3.specK f a b)]
    have hle1 : FMulV3.specExpInt f a b rm ≤ 1 := by
      rw [hsub]
      split <;> omega
    have hbits : 2 ≤ f.eBits := hf.1
    have hpow4 : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
      simpa using h
    omega
  unfold FMulV5.specTinyAfterRound
  have hnot : ¬ FMulV3.specK f a b < (f.eMin : Int) - 1 := by omega
  have hgt : (f.eMin : Int) - 1 < FMulV3.specK f a b := by omega
  simp [hnot, hgt]

private theorem flags_finite_nonzero_after (f : Format) (hf : f.Valid)
    (hm : f.mBits < f.bias) (hpad : f.pad = 0)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    toIEEEStatus (FMulV5.specFlags f a b rm .after) =
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status := by
  let fl := toFloatFormat f hf
  let mode := FAddV5IEEE.toIEEEMode rm
  let exact : FloatLib.Numerics.Dyadic :=
    ⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩
  let rounded : Model fl :=
    Model.mul (toModel f hf a) (toModel f hf b) (mode := mode)
  have hstatus : (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := mode) (status := true)).status =
      Model.dyadicRoundingStatus fl mode exact rounded := by
    have h := Model.mul_status_of_toDyadic (x := toModel f hf a) (y := toModel f hf b)
      (dx := d1) (dy := d2) (mode := mode) hd1 hd2
    rw [h]
  change toIEEEStatus (FMulV5.specFlags f a b rm .after) =
    (Model.mul (toModel f hf a) (toModel f hf b)
      (mode := mode) (status := true)).status
  rw [hstatus]
  have hovEq := dyadicRoundingOverflows_eq_overflowCond f hf hm a b d1 d2 hd1 hd2 ha hb rm
  have hNaN : f.isSNaN a = false := by
    unfold Format.isSNaN
    have h := FAddV5IEEE.isFiniteNonzeroB_not_nan f a ha
    simp [h]
  have hNaN' : f.isSNaN b = false := by
    unfold Format.isSNaN
    have h := FAddV5IEEE.isFiniteNonzeroB_not_nan f b hb
    simp [h]
  have hzeroA : f.isZero a = false := FAddV5IEEE.isFiniteNonzeroB_not_zero f a ha
  have hzeroB : f.isZero b = false := FAddV5IEEE.isFiniteNonzeroB_not_zero f b hb
  have hinfA : f.isInf a = false := FAddV5IEEE.isFiniteNonzeroB_not_inf f a ha
  have hinfB : f.isInf b = false := FAddV5IEEE.isFiniteNonzeroB_not_inf f b hb
  by_cases hcond : ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm
  · have htiny := specTinyAfterRound_false_of_overflowCond f hf a b rm hcond
    simp [FMulV5.specFlags, toIEEEStatus, FAddV5IEEE.toIEEEStatus, Model.dyadicRoundingStatus,
      exact, rounded, fl, mode, hovEq, hcond, htiny, hNaN, hNaN', hzeroA, hzeroB,
      hinfA, hinfB, ha, hb]
  · have hfinite := modelMul_finite_nonzero_finite f hf hpad a b d1 d2 hd1 hd2
      ha hb rm hcond
    have hineq := finite_nonzero_inexact_eq f hf hpad a b d1 d2 hd1 hd2 ha hb rm hcond hfinite
    have htiny := dyadicIsTinyAfterRounding_eq_specTinyAfterRound f hf hpad a b d1 d2 hd1 hd2
      ha hb rm hcond
    simp [FMulV5.specFlags, toIEEEStatus, FAddV5IEEE.toIEEEStatus, Model.dyadicRoundingStatus,
      exact, rounded, fl, mode, hovEq, hcond, hfinite, hineq, htiny, hNaN, hNaN',
      hzeroA, hzeroB, hinfA, hinfB, ha, hb, Bool.and_comm]

private theorem specK_ge_of_overflowCond (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hov : ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    f.eMin ≤ FMulV3.specK f a b := by
  by_contra h
  have hlt : FMulV3.specK f a b < f.eMin := by omega
  have hsub : FMulV3.specExpInt f a b rm =
      if FMulV3.specQAfter f a b rm = 2 ^ f.mBits then (1 : Int) else 0 := by
    unfold FMulV3.specExpInt
    rw [if_neg (by omega : ¬ f.eMin ≤ FMulV3.specK f a b)]
  have hle1 : FMulV3.specExpInt f a b rm ≤ 1 := by
    rw [hsub]
    split <;> omega
  have hbits : 2 ≤ f.eBits := hf.1
  have hpow4 : 4 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hbits
    simpa using h
  omega

def expectedBeforeStatus (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    FloatLib.Numerics.IEEEStatus :=
  let ref := (Model.mul (toModel f hf a) (toModel f hf b)
    (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status;
  { invalid := ref.invalid
    divideByZero := ref.divideByZero
    overflow := ref.overflow
    underflow := decide (FMulV3.specK f a b < f.eMin) && ref.inexact
    inexact := ref.inexact }

private theorem flags_finite_nonzero_before (f : Format) (hf : f.Valid)
    (hm : f.mBits < f.bias) (hpad : f.pad = 0)
    (a b : BitVec f.width) (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (ha : f.isFiniteNonzeroB a = true) (hb : f.isFiniteNonzeroB b = true)
    (rm : Fpu.RoundingMode) :
    toIEEEStatus (FMulV5.specFlags f a b rm .before) =
      expectedBeforeStatus f hf a b rm := by
  let fl := toFloatFormat f hf
  let mode := FAddV5IEEE.toIEEEMode rm
  let exact : FloatLib.Numerics.Dyadic :=
    ⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩
  let rounded : Model fl :=
    Model.mul (toModel f hf a) (toModel f hf b) (mode := mode)
  have hstatus : (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := mode) (status := true)).status =
      Model.dyadicRoundingStatus fl mode exact rounded := by
    have h := Model.mul_status_of_toDyadic (x := toModel f hf a) (y := toModel f hf b)
      (dx := d1) (dy := d2) (mode := mode) hd1 hd2
    rw [h]
  change toIEEEStatus (FMulV5.specFlags f a b rm .before) =
    expectedBeforeStatus f hf a b rm
  unfold expectedBeforeStatus
  dsimp only
  rw [hstatus]
  have hovEq := dyadicRoundingOverflows_eq_overflowCond f hf hm a b d1 d2 hd1 hd2 ha hb rm
  have hNaN : f.isSNaN a = false := by
    unfold Format.isSNaN
    have h := FAddV5IEEE.isFiniteNonzeroB_not_nan f a ha
    simp [h]
  have hNaN' : f.isSNaN b = false := by
    unfold Format.isSNaN
    have h := FAddV5IEEE.isFiniteNonzeroB_not_nan f b hb
    simp [h]
  have hzeroA : f.isZero a = false := FAddV5IEEE.isFiniteNonzeroB_not_zero f a ha
  have hzeroB : f.isZero b = false := FAddV5IEEE.isFiniteNonzeroB_not_zero f b hb
  have hinfA : f.isInf a = false := FAddV5IEEE.isFiniteNonzeroB_not_inf f a ha
  have hinfB : f.isInf b = false := FAddV5IEEE.isFiniteNonzeroB_not_inf f b hb
  by_cases hcond : ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm
  · have hKge := specK_ge_of_overflowCond f hf a b rm hcond
    have hnotK : ¬ FMulV3.specK f a b < f.eMin := by omega
    have hKdec : decide (FMulV3.specK f a b < f.eMin) = false := decide_eq_false hnotK
    simp [expectedBeforeStatus, FMulV5.specFlags, toIEEEStatus,
      FAddV5IEEE.toIEEEStatus, Model.dyadicRoundingStatus, exact, rounded, fl, mode,
      hovEq, hcond, hKdec, hNaN, hNaN', hzeroA, hzeroB, hinfA, hinfB, ha, hb]
  · have hfinite := modelMul_finite_nonzero_finite f hf hpad a b d1 d2 hd1 hd2
      ha hb rm hcond
    have hineq := finite_nonzero_inexact_eq f hf hpad a b d1 d2 hd1 hd2 ha hb rm hcond hfinite
    simp [expectedBeforeStatus, FMulV5.specFlags, toIEEEStatus,
      FAddV5IEEE.toIEEEStatus, Model.dyadicRoundingStatus, exact, rounded, fl, mode,
      hovEq, hcond, hfinite, hineq, hNaN, hNaN', hzeroA, hzeroB, hinfA, hinfB, ha, hb,
      Bool.and_comm]

private theorem exists_toDyadic?_of_not_nan_inf (f : Format) (hf : f.Valid)
    (x : BitVec f.width)
    (hnan : f.isNaN x = false) (hinf : f.isInf x = false) :
    ∃ d, Model.toDyadic? (toModel f hf x) = some d := by
  by_cases hz : f.isZero x = true
  · refine ⟨⟨(f.signField x).getLsbD 0, 0, 0⟩, ?_⟩
    simpa using FAddV5IEEE.toDyadic?_of_isZero f hf x hz
  · have hb : f.isFiniteNonzeroB x = true := by
      unfold Format.isFiniteNonzeroB
      simp [hnan, hinf, hz]
    exact FAddV5IEEE.exists_toDyadic?_of_isFiniteNonzeroB f hf x hb

private theorem isNaN_FAddV4_zero (f : Format) (hf : f.Valid) (sign : Bool) :
    f.isNaN (FAddV4.zero f sign) = false := by
  unfold FAddV4.zero Format.isNaN
  rw [FAddV5IEEE.manField_pack_pad]
  simp

private theorem finite_zero_result_flags (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (hzero : d1.significand = 0 ∨ d2.significand = 0)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false)
    (rm : Fpu.RoundingMode) (tm : Fpu.TininessMode) :
    resultAgrees f (toFloatFormat f hf) (FMulV4.spec f a b rm)
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm)) ∧
      toIEEEStatus (FMulV5.specFlags f a b rm tm) =
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status := by
  let fl := toFloatFormat f hf
  let mode := FAddV5IEEE.toIEEEMode rm
  let exact : FloatLib.Numerics.Dyadic :=
    ⟨Bool.xor d1.negative d2.negative,
      d1.significand * d2.significand,
      d1.exponent + d2.exponent⟩
  have hzaOr : f.isZero a = true ∨ f.isZero b = true := by
    rcases hzero with h | h
    · left
      have hzM : Model.isZero (toModel f hf a) = true :=
        Model.isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero hd1 h
      rw [FAddV5IEEE.isZero_toModel] at hzM
      exact hzM
    · right
      have hzM : Model.isZero (toModel f hf b) = true :=
        Model.isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero hd2 h
      rw [FAddV5IEEE.isZero_toModel] at hzM
      exact hzM
  have hspec : FMulV4.spec f a b rm = FAddV4.zero f (FMulV3.specSign f a b) := by
    unfold FMulV4.spec FMulV4.selectSpec
    simp [han, hbn, hai, hbi, hzaOr]
  have hzbool : (d1.significand == 0 || d2.significand == 0) = true := by
    rcases hzero with h | h <;> simp [h]
  have hsign : FMulV3.specSign f a b = Bool.xor d1.negative d2.negative :=
    specSign_eq_dyadic f hf a b d1 d2 hd1 hd2
  have hmulval : Model.mul (toModel f hf a) (toModel f hf b) (mode := mode) =
      Model.zero fl (FMulV3.specSign f a b) := by
    rw [FloatLib.Floats.Formats.BinaryInterchange.KernelPath.mul_of_finite
      mode (toModel f hf a) (toModel f hf b) d1 d2 hd1 hd2]
    have hprod : d1.significand * d2.significand = 0 := by
      rcases hzero with h | h <;> simp [h]
    rw [hprod, FloatLib.Floats.Formats.BinaryInterchange.KernelPath.roundDyadic_zero]
    rw [hsign]
  have hnanOurs : f.isNaN (FMulV4.spec f a b rm) = false := by
    rw [hspec]
    exact isNaN_FAddV4_zero f hf _
  have hnanRef : Model.isNaN
      (Model.mul (toModel f hf a) (toModel f hf b) (mode := mode)) = false := by
    rw [hmulval]
    exact Model.isNaN_zero fl _
  have hbits : (FMulV4.spec f a b rm).toNat =
      (Model.mul (toModel f hf a) (toModel f hf b) (mode := mode)).toNatBits := by
    rw [hspec, hmulval]
    rw [FAddV5IEEE.FAddV4.zero_toNat_pad0 f hpad,
      FAddV5IEEE.modelZero_toNat f hf]
  refine ⟨Or.inr ⟨hnanOurs, hnanRef, hbits⟩, ?_⟩
  have hfinBool : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false := by
    rcases hzaOr with h | h
    · have hfa := FAddV5IEEE.isFiniteNonzeroB_eq_false_of_isZero f a h
      rw [hfa]
      rfl
    · have hfb := FAddV5IEEE.isFiniteNonzeroB_eq_false_of_isZero f b h
      rw [hfb]
      simp
  have hsna : f.isSNaN a = false := FAddV5IEEE.isSNaN_eq_false_of_isNaN f a han
  have hsnb : f.isSNaN b = false := FAddV5IEEE.isSNaN_eq_false_of_isNaN f b hbn
  have hflagsClear : toIEEEStatus (FMulV5.specFlags f a b rm tm) =
      FloatLib.Numerics.IEEEStatus.clear := by
    unfold FMulV5.specFlags toIEEEStatus FAddV5IEEE.toIEEEStatus
    simp [hfinBool, hsna, hsnb, hai, hbi, FloatLib.Numerics.IEEEStatus.clear]
  rw [hflagsClear]
  let rounded : Model fl :=
    Model.mul (toModel f hf a) (toModel f hf b) (mode := mode)
  have hstatus : (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := mode) (status := true)).status =
      Model.dyadicRoundingStatus fl mode exact rounded := by
    have h := Model.mul_status_of_toDyadic (x := toModel f hf a) (y := toModel f hf b)
      (dx := d1) (dy := d2) (mode := mode) hd1 hd2
    rw [h]
  rw [hstatus]
  have hsig0 : exact.significand = 0 := by
    dsimp [exact]
    rcases hzero with h | h <;> simp [h]
  have hrounded : rounded = Model.zero fl (FMulV3.specSign f a b) := hmulval
  have hfinite : Model.isFinite rounded = true := by
    rw [hrounded]
    exact Model.isFinite_eq_true_of_isZero_eq_true _ (Model.isZero_zero _ _)
  have hzeroReal : exact.toReal = 0 := (Model.Dyadic.toReal_eq_zero_iff exact).mpr hsig0
  have hover : Model.dyadicRoundingOverflows fl mode exact = false := by
    apply Model.dyadicRoundingOverflows_eq_false_of_abs_toReal_le_posMaxFinite
    rw [hzeroReal]
    simp only [abs_zero]
    exact Model.toReal_posMaxFinite_nonneg fl
  have hcmp : Model.cmpDyadic exact (Model.finiteDyadic rounded hfinite) = .eq := by
    apply Model.cmpDyadic_eq_eq_of_significand_eq_zero
    · exact hsig0
    · have hzeroM : Model.isZero rounded = true := by
        rw [hrounded]
        exact Model.isZero_zero _ _
      have hdec := Model.toDyadic?_eq_zero_of_isZero_eq_true rounded hzeroM
      have hfd := Model.finiteDyadic_eq_of_toDyadic hfinite hdec
      rw [hfd]
  exact (FAddV5IEEE.dyadicRoundingStatus_eq_clear fl mode exact rounded
    hfinite hover hcmp).symm

private theorem mulInvalid_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) :
    ((f.isSNaN a || f.isSNaN b) || (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) =
      (Model.isSignaling (toModel f hf a) || Model.isSignaling (toModel f hf b) ||
        (!(Model.isNaN (toModel f hf a) || Model.isNaN (toModel f hf b)) &&
          ((Model.isInfinite (toModel f hf a) && Model.isZero (toModel f hf b)) ||
            (Model.isInfinite (toModel f hf b) && Model.isZero (toModel f hf a))))) := by
  rw [FAddV5IEEE.isSignaling_toModel, FAddV5IEEE.isSignaling_toModel,
    FAddV5IEEE.isNaN_toModel, FAddV5IEEE.isNaN_toModel,
    FAddV5IEEE.isInfinite_toModel, FAddV5IEEE.isInfinite_toModel,
    FAddV5IEEE.isZero_toModel, FAddV5IEEE.isZero_toModel]
  have hguard :
      (!(f.isNaN a || f.isNaN b) &&
        ((f.isInf a && f.isZero b) || (f.isInf b && f.isZero a))) =
        ((f.isInf a && f.isZero b) || (f.isInf b && f.isZero a)) := by
    by_cases h1 : (f.isInf a && f.isZero b) = true
    · have hia : f.isInf a = true := by
        cases h : f.isInf a <;> simp [h] at h1 ⊢
      have hzb : f.isZero b = true := by
        cases h : f.isZero b <;> simp [h] at h1 ⊢
      have hna := FAddV5IEEE.isNaN_eq_false_of_isInf f hf a hia
      have hnb := FAddV5IEEE.isNaN_eq_false_of_isZero f hf b hzb
      simp [h1, hna, hnb]
    · by_cases h2 : (f.isInf b && f.isZero a) = true
      · have hib : f.isInf b = true := by
          cases h : f.isInf b <;> simp [h] at h2 ⊢
        have hza : f.isZero a = true := by
          cases h : f.isZero a <;> simp [h] at h2 ⊢
        have hna := FAddV5IEEE.isNaN_eq_false_of_isZero f hf a hza
        have hnb := FAddV5IEEE.isNaN_eq_false_of_isInf f hf b hib
        simp [h1, h2, hna, hnb]
      · simp [h1, h2]
  rw [hguard]
  simp only [Bool.and_comm, Bool.or_comm, Bool.or_assoc]

private theorem nonfinite_status_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) (tm : Fpu.TininessMode)
    (hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false)
    (hnone : Model.toDyadic? (toModel f hf a) = none ∨
      Model.toDyadic? (toModel f hf b) = none) :
    toIEEEStatus (FMulV5.specFlags f a b rm tm) =
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status := by
  unfold FMulV5.specFlags toIEEEStatus FAddV5IEEE.toIEEEStatus
  unfold Model.mul
  unfold Model.Internal.Status.mul
  have hinv := mulInvalid_eq f hf a b
  rcases hnone with hxa | hyb
  · simp only [hxa]
    unfold Model.outcomeWithInvalid
    rw [← hinv]
    simp only [hfin]
    cases hI : ((f.isSNaN a || f.isSNaN b) || (f.isZero a && f.isInf b) ||
        (f.isInf a && f.isZero b)) <;>
      simp [hI, FloatLib.Numerics.IEEEStatus.clear]
  · simp only [hyb]
    unfold Model.outcomeWithInvalid
    rw [← hinv]
    simp only [hfin]
    cases hI : ((f.isSNaN a || f.isSNaN b) || (f.isZero a && f.isInf b) ||
        (f.isInf a && f.isZero b)) <;>
      simp [hI, FloatLib.Numerics.IEEEStatus.clear]

private theorem resultAgrees_nan (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hna : f.isNaN a = true ∨ f.isNaN b = true) :
    resultAgrees f (toFloatFormat f hf) (FMulV4.spec f a b rm)
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) := by
  let x := toModel f hf a
  let y := toModel f hf b
  let mode := FAddV5IEEE.toIEEEMode rm
  have hspec : FMulV4.spec f a b rm = FAddV4.qNaN f := by
    unfold FMulV4.spec FMulV4.selectSpec
    simp [hna]
  have hnanOurs : f.isNaN (FMulV4.spec f a b rm) = true := by
    rw [hspec]
    exact FAddV5IEEE.FAddV4.qNaN_isNaN f hf hpad
  have hnanM : Model.isNaN x = true ∨ Model.isNaN y = true := by
    rcases hna with h | h
    · left
      rw [show x = toModel f hf a from rfl, FAddV5IEEE.isNaN_toModel]
      exact h
    · right
      rw [show y = toModel f hf b from rfl, FAddV5IEEE.isNaN_toModel]
      exact h
  have hnanRef : Model.isNaN (Model.mul x y (mode := mode)) = true :=
    Model.isNaN_mul_of_isNaN hnanM mode
  exact Or.inl ⟨hnanOurs, hnanRef⟩

private theorem modelMul_invalid_value (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hna : f.isNaN a = false) (hnb : f.isNaN b = false)
    (hbad : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = true) :
    Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm) = Model.invalidResult (toFloatFormat f hf) := by
  have hsel : Model.chooseNaN2 (toModel f hf a) (toModel f hf b) = none := by
    apply (Model.chooseNaN2_eq_none_iff _ _).2
    constructor
    · rw [FAddV5IEEE.isNaN_toModel]
      exact hna
    · rw [FAddV5IEEE.isNaN_toModel]
      exact hnb
  rcases (Bool.or_eq_true_iff.mp hbad) with h1 | h2
  · have hza : f.isZero a = true := (Bool.and_eq_true_iff.mp h1).1
    have hib : f.isInf b = true := (Bool.and_eq_true_iff.mp h1).2
    have hia : f.isInf a = false := FAddV5IEEE.isInf_eq_false_of_isZero f hf a hza
    have hnoneY : Model.toDyadic? (toModel f hf b) = none := by
      apply Model.toDyadic?_eq_none_of_isInfinite_eq_true
      rw [FAddV5IEEE.isInfinite_toModel]
      exact hib
    have hnonfinite : Model.isFinite (toModel f hf a) = false ∨
        Model.isFinite (toModel f hf b) = false := by
      right
      exact FAddV5IEEE.Model.isFinite_eq_false_of_isInfinite_of_isIEEE
        (toFloatFormat f hf) (FAddV5IEEE.isIEEE_toFloatFormat f hf) (by
          rw [FAddV5IEEE.isInfinite_toModel]
          exact hib)
    rw [FloatLib.Floats.Formats.BinaryInterchange.KernelPath.mul_of_nonFinite
      (FAddV5IEEE.toIEEEMode rm) (toModel f hf a) (toModel f hf b) hnonfinite]
    simp [Model.Spec.mul, hnoneY, hsel, FAddV5IEEE.isInfinite_toModel,
      FAddV5IEEE.isZero_toModel, hza, hib, hia]
  · have hia : f.isInf a = true := (Bool.and_eq_true_iff.mp h2).1
    have hzb : f.isZero b = true := (Bool.and_eq_true_iff.mp h2).2
    have hib : f.isInf b = false := FAddV5IEEE.isInf_eq_false_of_isZero f hf b hzb
    have hnoneX : Model.toDyadic? (toModel f hf a) = none := by
      apply Model.toDyadic?_eq_none_of_isInfinite_eq_true
      rw [FAddV5IEEE.isInfinite_toModel]
      exact hia
    have hnonfinite : Model.isFinite (toModel f hf a) = false ∨
        Model.isFinite (toModel f hf b) = false := by
      left
      exact FAddV5IEEE.Model.isFinite_eq_false_of_isInfinite_of_isIEEE
        (toFloatFormat f hf) (FAddV5IEEE.isIEEE_toFloatFormat f hf) (by
          rw [FAddV5IEEE.isInfinite_toModel]
          exact hia)
    rw [FloatLib.Floats.Formats.BinaryInterchange.KernelPath.mul_of_nonFinite
      (FAddV5IEEE.toIEEEMode rm) (toModel f hf a) (toModel f hf b) hnonfinite]
    simp [Model.Spec.mul, hnoneX, hsel, FAddV5IEEE.isInfinite_toModel,
      FAddV5IEEE.isZero_toModel, hia, hzb, hib]

private theorem modelMul_inf_value (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hna : f.isNaN a = false) (hnb : f.isNaN b = false)
    (hInf : f.isInf a = true ∨ f.isInf b = true)
    (hbad : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = false) :
    Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm) =
      Model.nativeOverflow (toFloatFormat f hf) (FMulV3.specSign f a b) := by
  have hsel : Model.chooseNaN2 (toModel f hf a) (toModel f hf b) = none := by
    apply (Model.chooseNaN2_eq_none_iff _ _).2
    constructor
    · rw [FAddV5IEEE.isNaN_toModel]
      exact hna
    · rw [FAddV5IEEE.isNaN_toModel]
      exact hnb
  have hsign : (Model.signBit (toModel f hf a) != Model.signBit (toModel f hf b)) =
      FMulV3.specSign f a b := by
    rw [FAddV5IEEE.signBit_toModel, FAddV5IEEE.signBit_toModel]
    rfl
  have hzeroA : f.isZero a = false := by
    cases hza : f.isZero a
    · rfl
    · exfalso
      rcases hInf with hia | hib
      · have hinfFalse := FAddV5IEEE.isInf_eq_false_of_isZero f hf a hza
        rw [hia] at hinfFalse
        simp at hinfFalse
      · have hbadT : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = true := by
          simp [hza, hib]
        rw [hbad] at hbadT
        simp at hbadT
  have hzeroB : f.isZero b = false := by
    cases hzb : f.isZero b
    · rfl
    · exfalso
      rcases hInf with hia | hib
      · have hbadT : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = true := by
          simp [hzb, hia]
        rw [hbad] at hbadT
        simp at hbadT
      · have hinfFalse := FAddV5IEEE.isInf_eq_false_of_isZero f hf b hzb
        rw [hib] at hinfFalse
        simp at hinfFalse
  rcases hInf with hia | hib
  · have hnoneX : Model.toDyadic? (toModel f hf a) = none := by
      apply Model.toDyadic?_eq_none_of_isInfinite_eq_true
      rw [FAddV5IEEE.isInfinite_toModel]
      exact hia
    have hnonfinite : Model.isFinite (toModel f hf a) = false ∨
        Model.isFinite (toModel f hf b) = false := by
      left
      exact FAddV5IEEE.Model.isFinite_eq_false_of_isInfinite_of_isIEEE
        (toFloatFormat f hf) (FAddV5IEEE.isIEEE_toFloatFormat f hf) (by
          rw [FAddV5IEEE.isInfinite_toModel]
          exact hia)
    rw [FloatLib.Floats.Formats.BinaryInterchange.KernelPath.mul_of_nonFinite
      (FAddV5IEEE.toIEEEMode rm) (toModel f hf a) (toModel f hf b) hnonfinite]
    simp [Model.Spec.mul, hnoneX, hsel, FAddV5IEEE.isInfinite_toModel,
      FAddV5IEEE.isZero_toModel, hia, hzeroB, hsign]
  · have hnoneY : Model.toDyadic? (toModel f hf b) = none := by
      apply Model.toDyadic?_eq_none_of_isInfinite_eq_true
      rw [FAddV5IEEE.isInfinite_toModel]
      exact hib
    have hnonfinite : Model.isFinite (toModel f hf a) = false ∨
        Model.isFinite (toModel f hf b) = false := by
      right
      exact FAddV5IEEE.Model.isFinite_eq_false_of_isInfinite_of_isIEEE
        (toFloatFormat f hf) (FAddV5IEEE.isIEEE_toFloatFormat f hf) (by
          rw [FAddV5IEEE.isInfinite_toModel]
          exact hib)
    rw [FloatLib.Floats.Formats.BinaryInterchange.KernelPath.mul_of_nonFinite
      (FAddV5IEEE.toIEEEMode rm) (toModel f hf a) (toModel f hf b) hnonfinite]
    by_cases hxa : f.isInf a = true
    · simp [Model.Spec.mul, hnoneY, hsel, FAddV5IEEE.isInfinite_toModel,
        FAddV5IEEE.isZero_toModel, hib, hzeroA, hzeroB, hxa, hsign]
    · simp [Model.Spec.mul, hnoneY, hsel, FAddV5IEEE.isInfinite_toModel,
        FAddV5IEEE.isZero_toModel, hib, hzeroA, hzeroB, hxa, hsign]

private theorem resultAgrees_special_noNaN (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hna : f.isNaN a = false) (hnb : f.isNaN b = false)
    (hInf : f.isInf a = true ∨ f.isInf b = true) :
    resultAgrees f (toFloatFormat f hf) (FMulV4.spec f a b rm)
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) := by
  let fl := toFloatFormat f hf
  by_cases hbad : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = true
  · have hspec : FMulV4.spec f a b rm = FAddV4.qNaN f := by
      unfold FMulV4.spec FMulV4.selectSpec
      simp [hna, hnb, hbad]
    have hnanOurs : f.isNaN (FMulV4.spec f a b rm) = true := by
      rw [hspec]
      exact FAddV5IEEE.FAddV4.qNaN_isNaN f hf hpad
    have hval := modelMul_invalid_value f hf a b rm hna hnb hbad
    have hnanRef : Model.isNaN
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm)) = true := by
      rw [hval]
      rw [Model.invalidResult_eq_canonicalNaN_of_isIEEE fl
        (FAddV5IEEE.isIEEE_toFloatFormat f hf)]
      exact Model.isNaN_canonicalNaN (FAddV5IEEE.encoding_toFloatFormat f hf)
    exact Or.inl ⟨hnanOurs, hnanRef⟩
  · have hbadF : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = false := by
      cases h : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) <;> simp_all
    have hspec : FMulV4.spec f a b rm = FAddV4.inf f (FMulV3.specSign f a b) := by
      unfold FMulV4.spec FMulV4.selectSpec
      simp [hna, hnb, hInf, hbad]
    have hnanOurs : f.isNaN (FMulV4.spec f a b rm) = false := by
      rw [hspec]
      exact isNaN_FAddV4_inf f hf _
    have hval := modelMul_inf_value f hf a b rm hna hnb hInf hbadF
    have hnanRef : Model.isNaN
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm)) = false := by
      rw [hval]
      exact Model.isNaN_eq_false_of_isInfinite_eq_true _ <|
        Model.isInfinite_nativeOverflow (FAddV5IEEE.encoding_toFloatFormat f hf) _
    have hbits : (FMulV4.spec f a b rm).toNat =
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm)).toNatBits := by
      rw [hspec, hval, FAddV5IEEE.inf_toNat_pad0 f hf hpad,
        FAddV5IEEE.nativeOverflow_toNat f hf]
    exact Or.inr ⟨hnanOurs, hnanRef, hbits⟩

private theorem stripPad_normMan (f : Format) (x : BitVec f.width) :
    FMulV3.normMan f (f.expField x) (f.manField x) =
      FMulV3.normMan (FAddV5IEEE.stripPadFormat f)
        ((FAddV5IEEE.stripPadFormat f).expField (FAddV5IEEE.stripPadWord f x))
        ((FAddV5IEEE.stripPadFormat f).manField (FAddV5IEEE.stripPadWord f x)) := by
  unfold FMulV3.normMan FMulV3.specIsSubnormal
  rw [FAddV5IEEE.stripPadWord_expField f x, FAddV5IEEE.stripPadWord_manField f x]
  simp [FAddV5IEEE.stripPadFormat, Format.eMin, Format.bias]

private theorem stripPad_normExp (f : Format) (x : BitVec f.width) :
    FMulV3.normExp f (f.expField x) (f.manField x) =
      FMulV3.normExp (FAddV5IEEE.stripPadFormat f)
        ((FAddV5IEEE.stripPadFormat f).expField (FAddV5IEEE.stripPadWord f x))
        ((FAddV5IEEE.stripPadFormat f).manField (FAddV5IEEE.stripPadWord f x)) := by
  unfold FMulV3.normExp FMulV3.specIsSubnormal
  rw [FAddV5IEEE.stripPadWord_expField f x, FAddV5IEEE.stripPadWord_manField f x]
  simp [FAddV5IEEE.stripPadFormat, Format.eMin, Format.bias]

private theorem stripPad_specM (f : Format) (a b : BitVec f.width) :
    FMulV3.specM f a b =
      FMulV3.specM (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) := by
  unfold FMulV3.specM
  rw [stripPad_normMan f a, stripPad_normMan f b]

private theorem stripPad_specE (f : Format) (a b : BitVec f.width) :
    FMulV3.specE f a b =
      FMulV3.specE (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) := by
  unfold FMulV3.specE
  rw [stripPad_normExp f a, stripPad_normExp f b]

private theorem stripPad_specK (f : Format) (a b : BitVec f.width) :
    FMulV3.specK f a b =
      FMulV3.specK (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) := by
  unfold FMulV3.specK
  rw [stripPad_specE f a b, stripPad_specM f a b]
  simp [FAddV5IEEE.stripPadFormat_mBits, FAddV5IEEE.stripPadFormat_eBits, Format.eMin, Format.bias]

private theorem stripPad_specS (f : Format) (a b : BitVec f.width) :
    FMulV3.specS f a b =
      FMulV3.specS (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) := by
  unfold FMulV3.specS
  rw [stripPad_specM f a b, stripPad_specE f a b, stripPad_specK f a b]
  simp [FAddV5IEEE.stripPadFormat_mBits, FAddV5IEEE.stripPadFormat_eBits, Format.eMin, Format.bias]

private theorem stripPad_specQ (f : Format) (a b : BitVec f.width) :
    FMulV3.specQ f a b =
      FMulV3.specQ (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) := by
  unfold FMulV3.specQ
  rw [stripPad_specM f a b, stripPad_specS f a b]

private theorem stripPad_specR (f : Format) (a b : BitVec f.width) :
    FMulV3.specR f a b =
      FMulV3.specR (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) := by
  unfold FMulV3.specR
  rw [stripPad_specM f a b, stripPad_specS f a b]

private theorem stripPad_specSign (f : Format) (a b : BitVec f.width) :
    FMulV3.specSign f a b =
      FMulV3.specSign (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) := by
  unfold FMulV3.specSign
  rw [FAddV5IEEE.stripPadWord_signField f a, FAddV5IEEE.stripPadWord_signField f b]

private theorem stripPad_specQAfter (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FMulV3.specQAfter f a b rm =
      FMulV3.specQAfter (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm := by
  unfold FMulV3.specQAfter
  rw [stripPad_specQ f a b, stripPad_specR f a b, stripPad_specSign f a b,
    stripPad_specS f a b]

private theorem stripPad_specExpInt (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FMulV3.specExpInt f a b rm =
      FMulV3.specExpInt (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm := by
  unfold FMulV3.specExpInt
  rw [stripPad_specQAfter f a b rm, stripPad_specK f a b]
  simp [FAddV5IEEE.stripPadFormat_mBits, FAddV5IEEE.stripPadFormat_eBits, FAddV5IEEE.stripPadFormat, Format.eMin, Format.bias]
  all_goals rfl

private theorem stripPad_specMant (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FMulV3.specMant f a b rm =
      FMulV3.specMant (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm := by
  unfold FMulV3.specMant
  rw [stripPad_specQAfter f a b rm, stripPad_specK f a b]
  simp [FAddV5IEEE.stripPadFormat_mBits, FAddV5IEEE.stripPadFormat_eBits, Format.eMin, Format.bias]
  all_goals rfl

private theorem stripPad_specNormalQ (f : Format) (a b : BitVec f.width) :
    FMulV5.specNormalQ f a b =
      FMulV5.specNormalQ (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) := by
  unfold FMulV5.specNormalQ
  rw [stripPad_specM f a b]
  simp [FAddV5IEEE.stripPadFormat_mBits, FAddV5IEEE.stripPadFormat_eBits, Format.eMin, Format.bias]

private theorem stripPad_specNormalR (f : Format) (a b : BitVec f.width) :
    FMulV5.specNormalR f a b =
      FMulV5.specNormalR (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) := by
  unfold FMulV5.specNormalR
  rw [stripPad_specM f a b]
  simp [FAddV5IEEE.stripPadFormat_mBits, FAddV5IEEE.stripPadFormat_eBits, Format.eMin, Format.bias]

private theorem stripPad_specNormalIncrement (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FMulV5.specNormalIncrement f a b rm =
      FMulV5.specNormalIncrement (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm := by
  unfold FMulV5.specNormalIncrement
  rw [stripPad_specSign f a b, stripPad_specNormalQ f a b, stripPad_specNormalR f a b,
    stripPad_specM f a b]
  simp [FAddV5IEEE.stripPadFormat_mBits, FAddV5IEEE.stripPadFormat_eBits, Format.eMin, Format.bias]

private theorem stripPad_specTinyAfterRound (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FMulV5.specTinyAfterRound f a b rm =
      FMulV5.specTinyAfterRound (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm := by
  unfold FMulV5.specTinyAfterRound
  rw [stripPad_specK f a b, stripPad_specNormalQ f a b, stripPad_specNormalIncrement f a b rm]
  simp [FAddV5IEEE.stripPadFormat_mBits, FAddV5IEEE.stripPadFormat_eBits, FAddV5IEEE.stripPadFormat, Format.eMin, Format.bias]
  all_goals rfl

private theorem stripPad_specExp (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FMulV3.specExp f a b rm =
      FMulV3.specExp (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm := by
  unfold FMulV3.specExp
  rw [stripPad_specExpInt f a b rm]

private theorem stripPad_FMulV3_spec_fields (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.signField (FMulV3.spec f a b rm) =
        (FAddV5IEEE.stripPadFormat f).signField
          (FMulV3.spec (FAddV5IEEE.stripPadFormat f)
            (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm) ∧
      f.expField (FMulV3.spec f a b rm) =
        (FAddV5IEEE.stripPadFormat f).expField
          (FMulV3.spec (FAddV5IEEE.stripPadFormat f)
            (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm) ∧
      f.manField (FMulV3.spec f a b rm) =
        (FAddV5IEEE.stripPadFormat f).manField
          (FMulV3.spec (FAddV5IEEE.stripPadFormat f)
            (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm) := by
  unfold FMulV3.spec
  refine ⟨?_, ?_, ?_⟩
  · rw [FAddV5IEEE.signField_pack_eq, FAddV5IEEE.signField_pack_eq, stripPad_specSign]
  · rw [FAddV5IEEE.expField_pack_eq, FAddV5IEEE.expField_pack_eq, stripPad_specExp]
    rfl
  · rw [FAddV5IEEE.manField_pack_eq, FAddV5IEEE.manField_pack_eq, stripPad_specMant]
    rfl

private theorem FMulV3_spec_repack (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.pack (f.signField (FMulV3.spec f a b rm))
      (f.expField (FMulV3.spec f a b rm))
      (f.manField (FMulV3.spec f a b rm)) = FMulV3.spec f a b rm := by
  unfold FMulV3.spec
  rw [FAddV5IEEE.signField_pack_eq, FAddV5IEEE.expField_pack_eq, FAddV5IEEE.manField_pack_eq]

private theorem stripPad_finiteSpec_fields (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.signField (FMulV4.finiteSpec f a b rm) =
        (FAddV5IEEE.stripPadFormat f).signField
          (FMulV4.finiteSpec (FAddV5IEEE.stripPadFormat f)
            (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm) ∧
      f.expField (FMulV4.finiteSpec f a b rm) =
        (FAddV5IEEE.stripPadFormat f).expField
          (FMulV4.finiteSpec (FAddV5IEEE.stripPadFormat f)
            (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm) ∧
      f.manField (FMulV4.finiteSpec f a b rm) =
        (FAddV5IEEE.stripPadFormat f).manField
          (FMulV4.finiteSpec (FAddV5IEEE.stripPadFormat f)
            (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm) := by
  unfold FMulV4.finiteSpec
  rw [stripPad_specExpInt f a b rm]
  simp only [FAddV5IEEE.stripPadFormat_eBits]
  by_cases hov : ((2 ^ f.eBits - 2 : Nat) : Int) <
      FMulV3.specExpInt (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm
  · simp only [hov, ite_true]
    rw [stripPad_specSign f a b]
    exact ⟨FAddV5IEEE.stripPad_overflowResult_signField f _ rm,
      FAddV5IEEE.stripPad_overflowResult_expField f _ rm,
      FAddV5IEEE.stripPad_overflowResult_manField f _ rm⟩
  · simp only [hov, ite_false]
    exact stripPad_FMulV3_spec_fields f a b rm

private theorem finiteSpec_repack (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.pack (f.signField (FMulV4.finiteSpec f a b rm))
      (f.expField (FMulV4.finiteSpec f a b rm))
      (f.manField (FMulV4.finiteSpec f a b rm)) = FMulV4.finiteSpec f a b rm := by
  unfold FMulV4.finiteSpec
  dsimp only
  by_cases hov : ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm
  · simp only [hov, ite_true]
    exact FAddV5IEEE.overflowResult_repack f _ rm
  · simp only [hov, ite_false]
    exact FMulV3_spec_repack f a b rm

private theorem FMulV4_spec_repack (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.pack (f.signField (FMulV4.spec f a b rm))
      (f.expField (FMulV4.spec f a b rm))
      (f.manField (FMulV4.spec f a b rm)) = FMulV4.spec f a b rm := by
  unfold FMulV4.spec FMulV4.selectSpec
  dsimp only
  by_cases h1 : (f.isNaN a || f.isNaN b) = true
  · simp only [h1, ite_true]
    exact FAddV5IEEE.qNaN_repack f
  · have h1f : (f.isNaN a || f.isNaN b) = false := by
      cases h : (f.isNaN a || f.isNaN b) <;> simp_all
    simp only [h1f]
    by_cases h2 : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = true
    · simp only [h2, ite_true]
      exact FAddV5IEEE.qNaN_repack f
    · have h2f : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = false := by
        cases h : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) <;> simp_all
      simp only [h2f]
      by_cases h3 : (f.isInf a || f.isInf b) = true
      · simp only [h3, ite_true]
        exact FAddV5IEEE.inf_repack f (FMulV3.specSign f a b)
      · have h3f : (f.isInf a || f.isInf b) = false := by
          cases h : (f.isInf a || f.isInf b) <;> simp_all
        simp only [h3f]
        by_cases h4 : (f.isZero a || f.isZero b) = true
        · simp only [h4, ite_true]
          exact FAddV5IEEE.zero_repack f (FMulV3.specSign f a b)
        · have h4f : (f.isZero a || f.isZero b) = false := by
            cases h : (f.isZero a || f.isZero b) <;> simp_all
          simp only [h4f]
          exact finiteSpec_repack f a b rm

private theorem stripPad_FMulV4Spec_fields (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    f.signField (FMulV4.spec f a b rm) =
        (FAddV5IEEE.stripPadFormat f).signField
          (FMulV4.spec (FAddV5IEEE.stripPadFormat f)
            (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm) ∧
      f.expField (FMulV4.spec f a b rm) =
        (FAddV5IEEE.stripPadFormat f).expField
          (FMulV4.spec (FAddV5IEEE.stripPadFormat f)
            (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm) ∧
      f.manField (FMulV4.spec f a b rm) =
        (FAddV5IEEE.stripPadFormat f).manField
          (FMulV4.spec (FAddV5IEEE.stripPadFormat f)
            (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm) := by
  unfold FMulV4.spec FMulV4.selectSpec
  dsimp only
  rw [← FAddV5IEEE.stripPad_isNaN f a, ← FAddV5IEEE.stripPad_isNaN f b,
    ← FAddV5IEEE.stripPad_isZero f a, ← FAddV5IEEE.stripPad_isZero f b,
    ← FAddV5IEEE.stripPad_isInf f a, ← FAddV5IEEE.stripPad_isInf f b,
    stripPad_specSign f a b]
  by_cases h1 : (f.isNaN a || f.isNaN b) = true
  · simp only [h1, ite_true]
    exact ⟨FAddV5IEEE.stripPad_qNaN_signField f, FAddV5IEEE.stripPad_qNaN_expField f,
      FAddV5IEEE.stripPad_qNaN_manField f⟩
  · have h1f : (f.isNaN a || f.isNaN b) = false := by
      cases h : (f.isNaN a || f.isNaN b) <;> simp_all
    simp only [h1f]
    by_cases h2 : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = true
    · simp only [h2, ite_true]
      exact ⟨FAddV5IEEE.stripPad_qNaN_signField f, FAddV5IEEE.stripPad_qNaN_expField f,
        FAddV5IEEE.stripPad_qNaN_manField f⟩
    · have h2f : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) = false := by
        cases h : ((f.isZero a && f.isInf b) || (f.isInf a && f.isZero b)) <;> simp_all
      simp only [h2f]
      by_cases h3 : (f.isInf a || f.isInf b) = true
      · simp only [h3, ite_true]
        exact ⟨FAddV5IEEE.stripPad_inf_signField f _, FAddV5IEEE.stripPad_inf_expField f _,
          FAddV5IEEE.stripPad_inf_manField f _⟩
      · have h3f : (f.isInf a || f.isInf b) = false := by
          cases h : (f.isInf a || f.isInf b) <;> simp_all
        simp only [h3f]
        by_cases h4 : (f.isZero a || f.isZero b) = true
        · simp only [h4, ite_true]
          exact ⟨FAddV5IEEE.stripPad_zero_signField f _,
            FAddV5IEEE.stripPad_zero_expField f _, FAddV5IEEE.stripPad_zero_manField f _⟩
        · have h4f : (f.isZero a || f.isZero b) = false := by
            cases h : (f.isZero a || f.isZero b) <;> simp_all
          simp only [h4f]
          exact stripPad_finiteSpec_fields f a b rm

private theorem stripPad_specResult_word (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) :
    FMulV4.spec (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm =
      FAddV5IEEE.stripPadWord f (FMulV4.spec f a b rm) := by
  let x := FMulV4.spec f a b rm
  let x0 := FMulV4.spec (FAddV5IEEE.stripPadFormat f)
    (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm
  have hx0 : x0 = (FAddV5IEEE.stripPadFormat f).pack
      ((FAddV5IEEE.stripPadFormat f).signField x0)
      ((FAddV5IEEE.stripPadFormat f).expField x0)
      ((FAddV5IEEE.stripPadFormat f).manField x0) :=
    (FMulV4_spec_repack (FAddV5IEEE.stripPadFormat f)
      (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm).symm
  have hfields := stripPad_FMulV4Spec_fields f a b rm
  have hS : f.signField x = (FAddV5IEEE.stripPadFormat f).signField x0 := hfields.1
  have hE : f.expField x = (FAddV5IEEE.stripPadFormat f).expField x0 := hfields.2.1
  have hM : f.manField x = (FAddV5IEEE.stripPadFormat f).manField x0 := hfields.2.2
  calc
    x0 = (FAddV5IEEE.stripPadFormat f).pack
        ((FAddV5IEEE.stripPadFormat f).signField x0)
        ((FAddV5IEEE.stripPadFormat f).expField x0)
        ((FAddV5IEEE.stripPadFormat f).manField x0) := hx0
    _ = (FAddV5IEEE.stripPadFormat f).pack
        (f.signField x) (f.expField x) (f.manField x) := by
      rw [← hS, ← hE, ← hM]
    _ = FAddV5IEEE.stripPadWord f x := rfl

private theorem stripPad_specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) :
    FMulV5.specFlags f a b rm tm =
      FMulV5.specFlags (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm tm := by
  unfold FMulV5.specFlags
  rw [FAddV5IEEE.stripPad_isFiniteNonzeroB f a, FAddV5IEEE.stripPad_isFiniteNonzeroB f b,
    FAddV5IEEE.stripPad_isSNaN f a, FAddV5IEEE.stripPad_isSNaN f b,
    FAddV5IEEE.stripPad_isZero f a, FAddV5IEEE.stripPad_isZero f b,
    FAddV5IEEE.stripPad_isInf f a, FAddV5IEEE.stripPad_isInf f b,
    stripPad_specExpInt f a b rm, stripPad_specR f a b, stripPad_specK f a b,
    stripPad_specTinyAfterRound f a b rm]
  simp [FAddV5IEEE.stripPadFormat_eBits, FAddV5IEEE.stripPadFormat_mBits,
    Format.eMin, Format.bias]
  exact ⟨rfl, rfl, rfl⟩

private theorem expectedBeforeStatus_eq_ref_of_inexact_underflow_false
    (f : Format) (hf : f.Valid) (a b : BitVec f.width)
    (rm : Fpu.RoundingMode)
    (hinex : (Model.mul (toModel f hf a) (toModel f hf b)
      (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status.inexact = false)
    (hund : (Model.mul (toModel f hf a) (toModel f hf b)
      (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status.underflow = false) :
    expectedBeforeStatus f hf a b rm =
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status := by
  unfold expectedBeforeStatus
  dsimp only
  rw [hinex]
  simp only [Bool.and_false]
  cases hst : (Model.mul (toModel f hf a) (toModel f hf b)
    (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status with
  | mk invalid divideByZero overflow underflow inexact =>
      simp [hst] at hinex hund
      simp [hinex, hund]

private theorem expectedBeforeStatus_eq_ref_of_nonfinite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode)
    (hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false)
    (hnone : Model.toDyadic? (toModel f hf a) = none ∨
      Model.toDyadic? (toModel f hf b) = none) :
    expectedBeforeStatus f hf a b rm =
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status := by
  have hAfter := nonfinite_status_eq f hf a b rm .after hfin hnone
  have hInexSpec : (toIEEEStatus (FMulV5.specFlags f a b rm .after)).inexact = false := by
    unfold FMulV5.specFlags toIEEEStatus FAddV5IEEE.toIEEEStatus
    simp [hfin]
  have hUnderSpec : (toIEEEStatus (FMulV5.specFlags f a b rm .after)).underflow = false := by
    unfold FMulV5.specFlags toIEEEStatus FAddV5IEEE.toIEEEStatus
    simp [hfin]
  have hinex : (Model.mul (toModel f hf a) (toModel f hf b)
      (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status.inexact = false := by
    rw [← hAfter]
    exact hInexSpec
  have hund : (Model.mul (toModel f hf a) (toModel f hf b)
      (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status.underflow = false := by
    rw [← hAfter]
    exact hUnderSpec
  exact expectedBeforeStatus_eq_ref_of_inexact_underflow_false f hf a b rm hinex hund

private theorem expectedBeforeStatus_eq_ref_of_finite_zero (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width)
    (d1 d2 : FloatLib.Numerics.Dyadic)
    (hd1 : Model.toDyadic? (toModel f hf a) = some d1)
    (hd2 : Model.toDyadic? (toModel f hf b) = some d2)
    (hzero : d1.significand = 0 ∨ d2.significand = 0)
    (han : f.isNaN a = false) (hbn : f.isNaN b = false)
    (hai : f.isInf a = false) (hbi : f.isInf b = false)
    (rm : Fpu.RoundingMode) :
    expectedBeforeStatus f hf a b rm =
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status := by
  have hzaOr : f.isZero a = true ∨ f.isZero b = true := by
    rcases hzero with h | h
    · left
      have hzM : Model.isZero (toModel f hf a) = true :=
        Model.isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero hd1 h
      rw [FAddV5IEEE.isZero_toModel] at hzM
      exact hzM
    · right
      have hzM : Model.isZero (toModel f hf b) = true :=
        Model.isZero_eq_true_of_toDyadic?_some_of_mant_eq_zero hd2 h
      rw [FAddV5IEEE.isZero_toModel] at hzM
      exact hzM
  have hfinBool : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false := by
    rcases hzaOr with h | h
    · have hfa := FAddV5IEEE.isFiniteNonzeroB_eq_false_of_isZero f a h
      rw [hfa]
      rfl
    · have hfb := FAddV5IEEE.isFiniteNonzeroB_eq_false_of_isZero f b h
      rw [hfb]
      simp
  have hAfter := (finite_zero_result_flags f hf hpad a b d1 d2 hd1 hd2 hzero
    han hbn hai hbi rm .after).2
  have hInexSpec : (toIEEEStatus (FMulV5.specFlags f a b rm .after)).inexact = false := by
    unfold FMulV5.specFlags toIEEEStatus FAddV5IEEE.toIEEEStatus
    simp [hfinBool]
  have hUnderSpec : (toIEEEStatus (FMulV5.specFlags f a b rm .after)).underflow = false := by
    unfold FMulV5.specFlags toIEEEStatus FAddV5IEEE.toIEEEStatus
    simp [hfinBool]
  have hinex : (Model.mul (toModel f hf a) (toModel f hf b)
      (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status.inexact = false := by
    rw [← hAfter]
    exact hInexSpec
  have hund : (Model.mul (toModel f hf a) (toModel f hf b)
      (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status.underflow = false := by
    rw [← hAfter]
    exact hUnderSpec
  exact expectedBeforeStatus_eq_ref_of_inexact_underflow_false f hf a b rm hinex hund

private theorem resultAgrees_all_pad0 (f : Format) (hf : f.Valid)
    (hpad : f.pad = 0) (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    resultAgrees f (toFloatFormat f hf) (FMulV4.spec f a b rm)
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) := by
  by_cases hnan : f.isNaN a = true ∨ f.isNaN b = true
  · exact resultAgrees_nan f hf hpad a b rm hnan
  · have hna : f.isNaN a = false := by cases h : f.isNaN a <;> simp_all
    have hnb : f.isNaN b = false := by cases h : f.isNaN b <;> simp_all
    by_cases hinf : f.isInf a = true ∨ f.isInf b = true
    · exact resultAgrees_special_noNaN f hf hpad a b rm hna hnb hinf
    · have hia : f.isInf a = false := by cases h : f.isInf a <;> simp_all
      have hib : f.isInf b = false := by cases h : f.isInf b <;> simp_all
      by_cases hzero : f.isZero a = true ∨ f.isZero b = true
      · rcases hzero with hza | hzb
        · obtain ⟨d1, hd1, hsig1⟩ : ∃ d, Model.toDyadic? (toModel f hf a) = some d ∧
              d.significand = 0 := by
            refine ⟨⟨(f.signField a).getLsbD 0, 0, 0⟩, ?_, rfl⟩
            simpa using FAddV5IEEE.toDyadic?_of_isZero f hf a hza
          obtain ⟨d2, hd2⟩ := exists_toDyadic?_of_not_nan_inf f hf b hnb hib
          exact (finite_zero_result_flags f hf hpad a b d1 d2 hd1 hd2
            (Or.inl hsig1) hna hnb hia hib rm .after).1
        · obtain ⟨d2, hd2, hsig2⟩ : ∃ d, Model.toDyadic? (toModel f hf b) = some d ∧
              d.significand = 0 := by
            refine ⟨⟨(f.signField b).getLsbD 0, 0, 0⟩, ?_, rfl⟩
            simpa using FAddV5IEEE.toDyadic?_of_isZero f hf b hzb
          obtain ⟨d1, hd1⟩ := exists_toDyadic?_of_not_nan_inf f hf a hna hia
          exact (finite_zero_result_flags f hf hpad a b d1 d2 hd1 hd2
            (Or.inr hsig2) hna hnb hia hib rm .after).1
      · have hza : f.isZero a = false := by cases h : f.isZero a <;> simp_all
        have hzb : f.isZero b = false := by cases h : f.isZero b <;> simp_all
        have hbA : f.isFiniteNonzeroB a = true := by
          unfold Format.isFiniteNonzeroB
          simp [hna, hia, hza]
        have hbB : f.isFiniteNonzeroB b = true := by
          unfold Format.isFiniteNonzeroB
          simp [hnb, hib, hzb]
        obtain ⟨d1, hd1⟩ := FAddV5IEEE.exists_toDyadic?_of_isFiniteNonzeroB f hf a hbA
        obtain ⟨d2, hd2⟩ := FAddV5IEEE.exists_toDyadic?_of_isFiniteNonzeroB f hf b hbB
        exact resultAgrees_finite_nonzero f hf hpad a b d1 d2 hd1 hd2 hbA hbB rm

private theorem fin_false_and_none_of_special (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (h : f.isNaN a = true ∨ f.isNaN b = true ∨
      f.isInf a = true ∨ f.isInf b = true) :
    (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false ∧
      (Model.toDyadic? (toModel f hf a) = none ∨
        Model.toDyadic? (toModel f hf b) = none) := by
  rcases h with h | h | h | h
  · have hfa := FAddV5IEEE.isFiniteNonzeroB_eq_false_of_isNaN f a h
    refine ⟨?_, Or.inl ?_⟩
    · rw [hfa]
      rfl
    · apply Model.toDyadic?_eq_none_of_isNaN
      rw [FAddV5IEEE.isNaN_toModel]
      exact h
  · have hfb := FAddV5IEEE.isFiniteNonzeroB_eq_false_of_isNaN f b h
    refine ⟨?_, Or.inr ?_⟩
    · rw [hfb]
      simp
    · apply Model.toDyadic?_eq_none_of_isNaN
      rw [FAddV5IEEE.isNaN_toModel]
      exact h
  · have hfa := FAddV5IEEE.isFiniteNonzeroB_eq_false_of_isInf f a h
    refine ⟨?_, Or.inl ?_⟩
    · rw [hfa]
      rfl
    · apply Model.toDyadic?_eq_none_of_isInfinite_eq_true
      rw [FAddV5IEEE.isInfinite_toModel]
      exact h
  · have hfb := FAddV5IEEE.isFiniteNonzeroB_eq_false_of_isInf f b h
    refine ⟨?_, Or.inr ?_⟩
    · rw [hfb]
      simp
    · apply Model.toDyadic?_eq_none_of_isInfinite_eq_true
      rw [FAddV5IEEE.isInfinite_toModel]
      exact h

private theorem flags_after_all_pad0 (f : Format) (hf : f.Valid)
    (hm : f.mBits < f.bias) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    toIEEEStatus (FMulV5.specFlags f a b rm .after) =
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status := by
  by_cases hspecial : f.isNaN a = true ∨ f.isNaN b = true ∨
      f.isInf a = true ∨ f.isInf b = true
  · obtain ⟨hfin, hnone⟩ := fin_false_and_none_of_special f hf a b hspecial
    exact nonfinite_status_eq f hf a b rm .after hfin hnone
  · have hna : f.isNaN a = false := by cases h : f.isNaN a <;> simp_all
    have hnb : f.isNaN b = false := by cases h : f.isNaN b <;> simp_all
    have hia : f.isInf a = false := by cases h : f.isInf a <;> simp_all
    have hib : f.isInf b = false := by cases h : f.isInf b <;> simp_all
    by_cases hzero : f.isZero a = true ∨ f.isZero b = true
    · rcases hzero with hza | hzb
      · obtain ⟨d1, hd1, hsig1⟩ : ∃ d, Model.toDyadic? (toModel f hf a) = some d ∧
            d.significand = 0 := by
          refine ⟨⟨(f.signField a).getLsbD 0, 0, 0⟩, ?_, rfl⟩
          simpa using FAddV5IEEE.toDyadic?_of_isZero f hf a hza
        obtain ⟨d2, hd2⟩ := exists_toDyadic?_of_not_nan_inf f hf b hnb hib
        exact (finite_zero_result_flags f hf hpad a b d1 d2 hd1 hd2
          (Or.inl hsig1) hna hnb hia hib rm .after).2
      · obtain ⟨d2, hd2, hsig2⟩ : ∃ d, Model.toDyadic? (toModel f hf b) = some d ∧
            d.significand = 0 := by
          refine ⟨⟨(f.signField b).getLsbD 0, 0, 0⟩, ?_, rfl⟩
          simpa using FAddV5IEEE.toDyadic?_of_isZero f hf b hzb
        obtain ⟨d1, hd1⟩ := exists_toDyadic?_of_not_nan_inf f hf a hna hia
        exact (finite_zero_result_flags f hf hpad a b d1 d2 hd1 hd2
          (Or.inr hsig2) hna hnb hia hib rm .after).2
    · have hza : f.isZero a = false := by cases h : f.isZero a <;> simp_all
      have hzb : f.isZero b = false := by cases h : f.isZero b <;> simp_all
      have hbA : f.isFiniteNonzeroB a = true := by
        unfold Format.isFiniteNonzeroB
        simp [hna, hia, hza]
      have hbB : f.isFiniteNonzeroB b = true := by
        unfold Format.isFiniteNonzeroB
        simp [hnb, hib, hzb]
      obtain ⟨d1, hd1⟩ := FAddV5IEEE.exists_toDyadic?_of_isFiniteNonzeroB f hf a hbA
      obtain ⟨d2, hd2⟩ := FAddV5IEEE.exists_toDyadic?_of_isFiniteNonzeroB f hf b hbB
      exact flags_finite_nonzero_after f hf hm hpad a b d1 d2 hd1 hd2 hbA hbB rm

private theorem flags_before_all_pad0 (f : Format) (hf : f.Valid)
    (hm : f.mBits < f.bias) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    toIEEEStatus (FMulV5.specFlags f a b rm .before) =
      expectedBeforeStatus f hf a b rm := by
  by_cases hspecial : f.isNaN a = true ∨ f.isNaN b = true ∨
      f.isInf a = true ∨ f.isInf b = true
  · obtain ⟨hfin, hnone⟩ := fin_false_and_none_of_special f hf a b hspecial
    have hBefore := nonfinite_status_eq f hf a b rm .before hfin hnone
    have hexp := expectedBeforeStatus_eq_ref_of_nonfinite f hf a b rm hfin hnone
    rw [hexp]
    exact hBefore
  · have hna : f.isNaN a = false := by cases h : f.isNaN a <;> simp_all
    have hnb : f.isNaN b = false := by cases h : f.isNaN b <;> simp_all
    have hia : f.isInf a = false := by cases h : f.isInf a <;> simp_all
    have hib : f.isInf b = false := by cases h : f.isInf b <;> simp_all
    by_cases hzero : f.isZero a = true ∨ f.isZero b = true
    · rcases hzero with hza | hzb
      · obtain ⟨d1, hd1, hsig1⟩ : ∃ d, Model.toDyadic? (toModel f hf a) = some d ∧
            d.significand = 0 := by
          refine ⟨⟨(f.signField a).getLsbD 0, 0, 0⟩, ?_, rfl⟩
          simpa using FAddV5IEEE.toDyadic?_of_isZero f hf a hza
        obtain ⟨d2, hd2⟩ := exists_toDyadic?_of_not_nan_inf f hf b hnb hib
        have hBefore := (finite_zero_result_flags f hf hpad a b d1 d2 hd1 hd2
          (Or.inl hsig1) hna hnb hia hib rm .before).2
        have hexp := expectedBeforeStatus_eq_ref_of_finite_zero f hf hpad a b d1 d2
          hd1 hd2 (Or.inl hsig1) hna hnb hia hib rm
        rw [hexp]
        exact hBefore
      · obtain ⟨d2, hd2, hsig2⟩ : ∃ d, Model.toDyadic? (toModel f hf b) = some d ∧
            d.significand = 0 := by
          refine ⟨⟨(f.signField b).getLsbD 0, 0, 0⟩, ?_, rfl⟩
          simpa using FAddV5IEEE.toDyadic?_of_isZero f hf b hzb
        obtain ⟨d1, hd1⟩ := exists_toDyadic?_of_not_nan_inf f hf a hna hia
        have hBefore := (finite_zero_result_flags f hf hpad a b d1 d2 hd1 hd2
          (Or.inr hsig2) hna hnb hia hib rm .before).2
        have hexp := expectedBeforeStatus_eq_ref_of_finite_zero f hf hpad a b d1 d2
          hd1 hd2 (Or.inr hsig2) hna hnb hia hib rm
        rw [hexp]
        exact hBefore
    · have hza : f.isZero a = false := by cases h : f.isZero a <;> simp_all
      have hzb : f.isZero b = false := by cases h : f.isZero b <;> simp_all
      have hbA : f.isFiniteNonzeroB a = true := by
        unfold Format.isFiniteNonzeroB
        simp [hna, hia, hza]
      have hbB : f.isFiniteNonzeroB b = true := by
        unfold Format.isFiniteNonzeroB
        simp [hnb, hib, hzb]
      obtain ⟨d1, hd1⟩ := FAddV5IEEE.exists_toDyadic?_of_isFiniteNonzeroB f hf a hbA
      obtain ⟨d2, hd2⟩ := FAddV5IEEE.exists_toDyadic?_of_isFiniteNonzeroB f hf b hbB
      exact flags_finite_nonzero_before f hf hm hpad a b d1 d2 hd1 hd2 hbA hbB rm

private theorem final_pad0 (f : Format) (hf : f.Valid)
    (hm : f.mBits < f.bias) (hpad : f.pad = 0)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) (tm : Fpu.TininessMode) :
    resultAgrees f (toFloatFormat f hf) (FMulV4.spec f a b rm)
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm)) ∧
      toIEEEStatus (FMulV5.specFlags f a b rm tm) =
        match tm with
        | .after =>
            (Model.mul (toModel f hf a) (toModel f hf b)
              (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status
        | .before => expectedBeforeStatus f hf a b rm := by
  refine ⟨resultAgrees_all_pad0 f hf hpad a b rm, ?_⟩
  cases tm with
  | after =>
      exact flags_after_all_pad0 f hf hm hpad a b rm
  | before =>
      exact flags_before_all_pad0 f hf hm hpad a b rm

private theorem stripPad_expectedBeforeStatus (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    expectedBeforeStatus (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadFormat_valid f hf)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm =
      expectedBeforeStatus f hf a b rm := by
  unfold expectedBeforeStatus
  dsimp only
  simp [toModel, FAddV5IEEE.toModel_stripPadWord, stripPad_specK, FAddV5IEEE.stripPadFormat,
    Format.eMin, Format.bias]
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem final_pad (f : Format) (hf : f.Valid) (hm : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) (tm : Fpu.TininessMode) :
    resultAgreesPad f (toFloatFormat f hf) (FMulV4.spec f a b rm)
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm)) ∧
      toIEEEStatus (FMulV5.specFlags f a b rm tm) =
        match tm with
        | .after =>
            (Model.mul (toModel f hf a) (toModel f hf b)
              (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status
        | .before => expectedBeforeStatus f hf a b rm := by
  have hm0 : (FAddV5IEEE.stripPadFormat f).mBits <
      (FAddV5IEEE.stripPadFormat f).bias := by
    simpa [FAddV5IEEE.stripPadFormat, Format.bias] using hm
  have h0 := final_pad0 (FAddV5IEEE.stripPadFormat f)
    (FAddV5IEEE.stripPadFormat_valid f hf) hm0 (by rfl)
    (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm tm
  obtain ⟨h0res, h0flags⟩ := h0
  rw [stripPad_specResult_word f a b rm] at h0res
  have h0resF : resultAgrees (FAddV5IEEE.stripPadFormat f) (toFloatFormat f hf)
      (FAddV5IEEE.stripPadWord f (FMulV4.spec f a b rm))
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) := by
    simpa [toModel, FAddV5IEEE.toModel_stripPadWord f hf a,
      FAddV5IEEE.toModel_stripPadWord f hf b,
      FAddV5IEEE.toFloatFormat_stripPadFormat f hf] using h0res
  have hpad_res := FAddV5IEEE.resultAgreesPad_of_resultAgrees_stripPadWord f hf
    (FMulV4.spec f a b rm)
    (Model.mul (toModel f hf a) (toModel f hf b)
      (mode := FAddV5IEEE.toIEEEMode rm))
    (FMulV4_spec_repack f a b rm) h0resF
  refine ⟨hpad_res, ?_⟩
  cases tm with
  | after =>
      rw [stripPad_specFlags f a b rm .after]
      have h0a := final_pad0 (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadFormat_valid f hf) hm0 (by rfl)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm .after
      simpa [toModel, FAddV5IEEE.toModel_stripPadWord f hf a,
        FAddV5IEEE.toModel_stripPadWord f hf b,
        FAddV5IEEE.toFloatFormat_stripPadFormat f hf] using h0a.2
  | before =>
      rw [stripPad_specFlags f a b rm .before]
      have h0b := final_pad0 (FAddV5IEEE.stripPadFormat f)
        (FAddV5IEEE.stripPadFormat_valid f hf) hm0 (by rfl)
        (FAddV5IEEE.stripPadWord f a) (FAddV5IEEE.stripPadWord f b) rm .before
      rw [← stripPad_expectedBeforeStatus f hf a b rm]
      exact h0b.2

theorem final_pad_value (f : Format) (hf : f.Valid) (hm : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) (tm : Fpu.TininessMode) :
    resultAgreesPad f (toFloatFormat f hf) (FMulV4.spec f a b rm)
      (Model.mul (toModel f hf a) (toModel f hf b)
        (mode := FAddV5IEEE.toIEEEMode rm)) :=
  (final_pad f hf hm a b rm tm).1

theorem final_pad_plain (f : Format) (hf : f.Valid) (hm : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    resultAgreesPad f (toFloatFormat f hf) (FMulV4.spec f a b rm)
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm)) ∧
      toIEEEStatus (FMulV5.specFlags f a b rm .after) =
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm) (status := true)).status := by
  have h := final_pad f hf hm a b rm .after
  exact ⟨h.1, by simpa using h.2⟩

theorem final_pad_plain_before (f : Format) (hf : f.Valid) (hm : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : Fpu.RoundingMode) :
    resultAgreesPad f (toFloatFormat f hf) (FMulV4.spec f a b rm)
        (Model.mul (toModel f hf a) (toModel f hf b)
          (mode := FAddV5IEEE.toIEEEMode rm)) ∧
      toIEEEStatus (FMulV5.specFlags f a b rm .before) =
        expectedBeforeStatus f hf a b rm := by
  have h := final_pad f hf hm a b rm .before
  exact ⟨h.1, by simpa using h.2⟩
