import Fpu.FAddV1
import Fpu.FAddV1Spec
import Fpu.BasicLemmas

/-!
# Correctness of FAddV1

The main theorem is a universal statement over all positive normal input
encodings and all supported formats.  It is not a bounded-model-checking
query: the inputs are symbolic bit vectors.

The proof is factored into a core theorem about two already-sorted operands
and a final theorem that handles the ordering of the input exponent fields.
-/

namespace Fpu

private theorem mul_add_swap (X Y K P : Nat) :
    X * (K * P) + Y * K = (X * P + Y) * K := by
  rw [Nat.add_mul]
  ac_rfl

/-- Core correctness for the normalization/rounding part of FAddV1.

The operands are given by their exponent and mantissa fields, with
`ey.toNat ≤ ex.toNat` (Y is the smaller or equal exponent).  `V` is the exact
sum in units of the smallest subnormal quantum. -/
theorem FAddV1_core (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat)
    (hno : Nat.log2 (FAddV1.exactSumXY f ex ey mx my) - f.mBits + 1
      ≤ 2 ^ f.eBits - 2) :
    FAddV1.resExpOf f ex
        ((FAddV1.align f ex ey mx my).getLsbD (f.mBits + 1)) =
      BitVec.ofNat f.eBits
        (Nat.log2 (FAddV1.exactSumXY f ex ey mx my) - f.mBits + 1) ∧
    FAddV1.resManOf f (FAddV1.align f ex ey mx my) =
      BitVec.ofNat f.mBits
        ((FAddV1.exactSumXY f ex ey mx my)
          / 2 ^ (Nat.log2 (FAddV1.exactSumXY f ex ey mx my) - f.mBits)
          - 2 ^ f.mBits) := by
  let s := FAddV1.align f ex ey mx my
  let V := FAddV1.exactSumXY f ex ey mx my
  let X := 2 ^ f.mBits + mx.toNat
  let Y := 2 ^ f.mBits + my.toNat
  let d := ex.toNat - ey.toNat
  let S := s.toNat
  let R := Y % 2 ^ d
  change FAddV1.resExpOf f ex (s.getLsbD (f.mBits + 1)) =
      BitVec.ofNat f.eBits (Nat.log2 V - f.mBits + 1) ∧
    FAddV1.resManOf f s =
      BitVec.ofNat f.mBits (V / 2 ^ (Nat.log2 V - f.mBits) - 2 ^ f.mBits)
  have hm1 : 1 ≤ f.mBits := hf.2
  have hS : S = X + Y / 2 ^ d := by
    have halign : FAddV1.align f ex ey mx my =
        BitVec.zeroExtend (f.mBits + 2) (f.manWithOne mx)
          + BitVec.zeroExtend (f.mBits + 2)
              ((f.manWithOne my) >>> (f.expActual ex - f.expActual ey)) := rfl
    dsimp [S, s]
    rw [halign, sum_toNat f hf mx my (f.expActual ex - f.expActual ey)]
    rw [expActual_sub_toNat f hf ex ey hx1 hx2 hy1 hy2 hge]
  have hXlo : 2 ^ f.mBits ≤ X := by
    dsimp [X]; exact Nat.le_add_right _ _
  have hYlo : 2 ^ f.mBits ≤ Y := by
    dsimp [Y]; exact Nat.le_add_right _ _
  have hXhi : X < 2 ^ (f.mBits + 1) := by
    dsimp [X]
    have h := mx.isLt
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hYhi : Y < 2 ^ (f.mBits + 1) := by
    dsimp [Y]
    have h := my.isLt
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hSlo : 2 ^ f.mBits ≤ S := by
    rw [hS]
    have hz : 0 ≤ Y / 2 ^ d := Nat.zero_le _
    omega
  have hShi : S < 2 ^ (f.mBits + 2) := by
    rw [hS]
    have hdiv : Y / 2 ^ d ≤ Y := Nat.div_le_self _ _
    have hp : 2 ^ (f.mBits + 2) = 2 ^ (f.mBits + 1) * 2 := by
      rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
    omega
  have hcarry : s.getLsbD (f.mBits + 1) = true ↔
      2 ^ (f.mBits + 1) ≤ S := by
    have hh : s.toNat < 2 ^ ((f.mBits + 1) + 1) := by
      have h : 2 ^ ((f.mBits + 1) + 1) = 2 ^ (f.mBits + 2) := by
        rw [show (f.mBits + 1) + 1 = f.mBits + 2 by omega]
      rw [h]
      exact hShi
    have h := getLsbD_eq_true_iff_two_pow_le s (f.mBits + 1) hh
    simpa [S] using h

  -- Decompose the exact sum in terms of the aligned-vs-unaligned parts.
  have hYdecomp : Y = 2 ^ d * (Y / 2 ^ d) + R := by
    dsimp [R]
    exact (Nat.div_add_mod Y (2 ^ d)).symm
  have hex : ex.toNat = ey.toNat + d := by
    dsimp [d]
    omega
  have hpow : 2 ^ (ex.toNat - 1) =
      2 ^ (ey.toNat - 1) * 2 ^ d := by
    rw [hex]
    have hsub : ey.toNat + d - 1 = (ey.toNat - 1) + d := by omega
    rw [hsub, Nat.pow_add]
  have hVexpr : V = X * 2 ^ (ex.toNat - 1) + Y * 2 ^ (ey.toNat - 1) := by
    dsimp [V, FAddV1.exactSumXY, X, Y]
  have hV1 : V = (X * 2 ^ d + Y) * 2 ^ (ey.toNat - 1) := by
    rw [hVexpr, hpow]
    exact mul_add_swap X Y (2 ^ (ey.toNat - 1)) (2 ^ d)
  have hXY : X * 2 ^ d + Y = S * 2 ^ d + R := by
    rw [hYdecomp, hS, Nat.mul_comm (2 ^ d) (Y / 2 ^ d)]
    rw [← Nat.add_assoc, ← Nat.add_mul]
  have hVeq : V = S * 2 ^ (ex.toNat - 1)
      + R * 2 ^ (ey.toNat - 1) := by
    calc
      V = (X * 2 ^ d + Y) * 2 ^ (ey.toNat - 1) := hV1
      _ = (S * 2 ^ d + R) * 2 ^ (ey.toNat - 1) := by rw [hXY]
      _ = S * 2 ^ (ex.toNat - 1) + R * 2 ^ (ey.toNat - 1) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ d) (2 ^ (ey.toNat - 1)),
          ← hpow]
  have hRmod : R < 2 ^ d := by
    dsimp [R]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hRlt : R * 2 ^ (ey.toNat - 1) < 2 ^ (ex.toNat - 1) := by
    have hpos : 0 < 2 ^ (ey.toNat - 1) := Nat.two_pow_pos _
    have h := Nat.mul_lt_mul_of_pos_right hRmod hpos
    rw [Nat.mul_comm (2 ^ d) (2 ^ (ey.toNat - 1)), ← hpow] at h
    exact h
  have hVdiv : V / 2 ^ (ex.toNat - 1) = S := by
    rw [hVeq]
    exact div_scaled S (R * 2 ^ (ey.toNat - 1)) (ex.toNat - 1) hRlt
  have hVdiv2 : V / 2 ^ ex.toNat = S / 2 := by
    have h := div_scaled_two S (R * 2 ^ (ey.toNat - 1)) (ex.toNat - 1) hRlt
    have hsub : (ex.toNat - 1) + 1 = ex.toNat := by omega
    rw [hsub, ← hVeq] at h
    exact h
  have hresMan := resMan_extract_toNat f hf s S (by rfl) hSlo hShi

  by_cases hc : s.getLsbD (f.mBits + 1) = true
  · -- carry: S is in [2^(mBits+1), 2^(mBits+2))
    have hSlo2 : 2 ^ (f.mBits + 1) ≤ S := hcarry.mp hc
    have hShi2 : S < 2 ^ ((f.mBits + 1) + 1) := by
      have h : (f.mBits + 1) + 1 = f.mBits + 2 := by omega
      rw [h]
      exact hShi
    have hlog : Nat.log2 V = (f.mBits + 1) + (ex.toNat - 1) := by
      have h := log2_scaled S (R * 2 ^ (ey.toNat - 1)) (ex.toNat - 1)
        (f.mBits + 1) hSlo2 hShi2 hRlt
      rw [hVeq]
      exact h
    have hKsub : Nat.log2 V - f.mBits = ex.toNat := by
      rw [hlog]; omega
    have hKplus : Nat.log2 V - f.mBits + 1 = ex.toNat + 1 := by
      rw [hKsub]
    have hnoExt : ex.toNat + 1 ≤ 2 ^ f.eBits - 2 := by
      rw [← hKplus]
      exact hno
    have hExpToNat : (FAddV1.resExpOf f ex true).toNat = ex.toNat + 1 := by
      have h := resExp_toNat f hf ex true hx1 hx2 (by simpa using hnoExt)
      simpa [FAddV1.resExpOf, FAddV1.expAdjOf] using h
    have hExpEq : FAddV1.resExpOf f ex true =
        BitVec.ofNat f.eBits (Nat.log2 V - f.mBits + 1) := by
      apply BitVec.toNat_inj.mp
      rw [hExpToNat, hKplus, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hManToNat : (FAddV1.resManOf f s).toNat = S / 2 - 2 ^ f.mBits := by
      simpa [FAddV1.resManOf, hc] using hresMan
    have hManEq : FAddV1.resManOf f s =
        BitVec.ofNat f.mBits (V / 2 ^ (Nat.log2 V - f.mBits) - 2 ^ f.mBits) := by
      apply BitVec.toNat_inj.mp
      rw [hManToNat, hKsub, hVdiv2, BitVec.toNat_ofNat]
      have hlt : S / 2 - 2 ^ f.mBits < 2 ^ f.mBits := by
        have hp : 2 ^ (f.mBits + 2) = 2 ^ (f.mBits + 1) * 2 := by
          rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
        omega
      rw [Nat.mod_eq_of_lt hlt]
    rw [hc]
    exact ⟨hExpEq, hManEq⟩
  · -- no carry: S is in [2^mBits, 2^(mBits+1))
    have hcf : s.getLsbD (f.mBits + 1) = false := by
      cases h : s.getLsbD (f.mBits + 1) with
      | false => rfl
      | true => exact absurd h hc
    have hSlt : S < 2 ^ (f.mBits + 1) := by
      have hnot : ¬ 2 ^ (f.mBits + 1) ≤ S := by
        intro hge
        exact hc (hcarry.mpr hge)
      omega
    have hlog : Nat.log2 V = f.mBits + (ex.toNat - 1) := by
      have h := log2_scaled S (R * 2 ^ (ey.toNat - 1)) (ex.toNat - 1)
        f.mBits hSlo hSlt hRlt
      rw [hVeq]
      exact h
    have hKsub : Nat.log2 V - f.mBits = ex.toNat - 1 := by
      rw [hlog]; omega
    have hKplus : Nat.log2 V - f.mBits + 1 = ex.toNat := by
      rw [hKsub]; omega
    have hExpToNat : (FAddV1.resExpOf f ex false).toNat = ex.toNat := by
      have h := resExp_toNat f hf ex false hx1 hx2 (by simpa using hx2)
      simpa [FAddV1.resExpOf, FAddV1.expAdjOf] using h
    have hExpEq : FAddV1.resExpOf f ex false =
        BitVec.ofNat f.eBits (Nat.log2 V - f.mBits + 1) := by
      apply BitVec.toNat_inj.mp
      rw [hExpToNat, hKplus, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hManToNat : (FAddV1.resManOf f s).toNat = S - 2 ^ f.mBits := by
      have h := hresMan
      rw [hcf] at h
      simp only [Bool.false_eq_true, ite_false] at h
      have hman : FAddV1.resManOf f s = s.extractLsb' 0 f.mBits := by
        dsimp [FAddV1.resManOf]
        rw [ite_eq_right]
        rw [hcf]
        simp
      rw [hman]
      simpa using h
    have hManEq : FAddV1.resManOf f s =
        BitVec.ofNat f.mBits (V / 2 ^ (Nat.log2 V - f.mBits) - 2 ^ f.mBits) := by
      apply BitVec.toNat_inj.mp
      rw [hManToNat, hKsub, hVdiv, BitVec.toNat_ofNat]
      have hlt : S - 2 ^ f.mBits < 2 ^ f.mBits := by omega
      rw [Nat.mod_eq_of_lt hlt]
    rw [hcf]
    exact ⟨hExpEq, hManEq⟩


/-- The aligned sum in natural-number form. -/
theorem FAddV1.align_toNat (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) :
    (FAddV1.align f ex ey mx my).toNat =
      (2 ^ f.mBits + mx.toNat)
        + (2 ^ f.mBits + my.toNat) / 2 ^ (ex.toNat - ey.toNat) := by
  have halign : FAddV1.align f ex ey mx my =
      BitVec.zeroExtend (f.mBits + 2) (f.manWithOne mx)
        + BitVec.zeroExtend (f.mBits + 2)
            ((f.manWithOne my) >>> (f.expActual ex - f.expActual ey)) := rfl
  rw [halign, sum_toNat f hf mx my (f.expActual ex - f.expActual ey)]
  rw [expActual_sub_toNat f hf ex ey hx1 hx2 hy1 hy2 hge]

/-- Exact-sum decomposition used by the rounding proofs: the rejected part of
Y is `R * 2^(ey-1)` with `R = Y % 2^(ex-ey)`. -/
theorem FAddV1.exactSumXY_decomp (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) :
    FAddV1.exactSumXY f ex ey mx my =
      (FAddV1.align f ex ey mx my).toNat * 2 ^ (ex.toNat - 1)
        + ((2 ^ f.mBits + my.toNat) % 2 ^ (ex.toNat - ey.toNat))
          * 2 ^ (ey.toNat - 1) := by
  let s := FAddV1.align f ex ey mx my
  let V := FAddV1.exactSumXY f ex ey mx my
  let X := 2 ^ f.mBits + mx.toNat
  let Y := 2 ^ f.mBits + my.toNat
  let d := ex.toNat - ey.toNat
  let R := Y % 2 ^ d
  have hS : s.toNat = X + Y / 2 ^ d :=
    FAddV1.align_toNat f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hYdecomp : Y = 2 ^ d * (Y / 2 ^ d) + R := by
    dsimp [R]
    exact (Nat.div_add_mod Y (2 ^ d)).symm
  have hex : ex.toNat = ey.toNat + d := by
    dsimp [d]
    omega
  have hpow : 2 ^ (ex.toNat - 1) = 2 ^ (ey.toNat - 1) * 2 ^ d := by
    rw [hex]
    have hsub : ey.toNat + d - 1 = (ey.toNat - 1) + d := by omega
    rw [hsub, Nat.pow_add]
  have hVexpr : V = X * 2 ^ (ex.toNat - 1) + Y * 2 ^ (ey.toNat - 1) := by
    dsimp [V, FAddV1.exactSumXY, X, Y]
  have hV1 : V = (X * 2 ^ d + Y) * 2 ^ (ey.toNat - 1) := by
    rw [hVexpr, hpow]
    exact mul_add_swap X Y (2 ^ (ey.toNat - 1)) (2 ^ d)
  have hXY : X * 2 ^ d + Y = s.toNat * 2 ^ d + R := by
    rw [hYdecomp, hS, Nat.mul_comm (2 ^ d) (Y / 2 ^ d)]
    rw [← Nat.add_assoc, ← Nat.add_mul]
  calc
    V = (X * 2 ^ d + Y) * 2 ^ (ey.toNat - 1) := hV1
    _ = (s.toNat * 2 ^ d + R) * 2 ^ (ey.toNat - 1) := by rw [hXY]
    _ = s.toNat * 2 ^ (ex.toNat - 1) + R * 2 ^ (ey.toNat - 1) := by
      rw [Nat.add_mul, Nat.mul_assoc,
        Nat.mul_comm (2 ^ d) (2 ^ (ey.toNat - 1)), ← hpow]

/-- FAddV1 computes the correctly rounded (toward zero) exact sum of two
positive normal operands, provided the rounded result does not overflow.

`exactSum` is in units of the smallest subnormal quantum.  The last hypothesis
says the result exponent field fits in the normal range; equivalently, the
exact sum is below the overflow threshold.  This is exactly the domain in
which FAddV1 is documented to be correct. -/
theorem FAddV1_correct (f : Format) (hf : f.Valid) :
    ∀ (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
      f.isPosNormal a →
      f.isPosNormal b →
      (let v := FAddV1.exactSum f a b
       Nat.log2 v - f.mBits + 1 ≤ 2 ^ f.eBits - 2) →
      FAddV1 f a b rm tm = (FAddV1.spec f a b, Flags.zero) := by
  intro a b rm tm ha hb hno
  let expA := f.expField a
  let expB := f.expField b
  let manA := f.manField a
  let manB := f.manField b
  have hA1 : 1 ≤ expA.toNat := ha.2.1
  have hA2 : expA.toNat ≤ 2 ^ f.eBits - 2 := ha.2.2
  have hB1 : 1 ≤ expB.toNat := hb.2.1
  have hB2 : expB.toNat ≤ 2 ^ f.eBits - 2 := hb.2.2
  by_cases hlt : expA < expB
  · -- B has the larger exponent and becomes X.
    have hge : expA.toNat ≤ expB.toNat := Nat.le_of_lt (BitVec.lt_def.mp hlt)
    have hnoSwap : Nat.log2 (FAddV1.exactSumXY f expB expA manB manA)
        - f.mBits + 1 ≤ 2 ^ f.eBits - 2 := by
      have hno0 : Nat.log2 (FAddV1.exactSumXY f expA expB manA manB)
          - f.mBits + 1 ≤ 2 ^ f.eBits - 2 := by
        simpa [FAddV1.exactSum, expA, expB, manA, manB] using hno
      simpa [exactSumXY_swap f expA expB manA manB] using hno0
    have hcore := FAddV1_core f hf expB expA manB manA hB1 hB2 hA1 hA2 hge hnoSwap
    have hmodel : FAddV1 f a b rm tm =
        (f.pack (BitVec.ofNat 1 0)
          (FAddV1.resExpOf f expB
            ((FAddV1.align f expB expA manB manA).getLsbD (f.mBits + 1)))
          (FAddV1.resManOf f (FAddV1.align f expB expA manB manA)), Flags.zero) := by
      simp [FAddV1, hlt, expA, expB, manA, manB]
    rw [hmodel, hcore.1, hcore.2]
    simp [FAddV1.spec, FAddV1.exactSum, expA, expB, manA, manB,
      exactSumXY_swap f expA expB manA manB]
  · -- A has the larger or equal exponent and becomes X.
    have hnot : ¬ expA.toNat < expB.toNat := by
      intro h
      exact hlt (BitVec.lt_def.mpr h)
    have hge : expB.toNat ≤ expA.toNat := by omega
    have hnoSame : Nat.log2 (FAddV1.exactSumXY f expA expB manA manB)
        - f.mBits + 1 ≤ 2 ^ f.eBits - 2 := by
      simpa [FAddV1.exactSum, expA, expB, manA, manB] using hno
    have hcore := FAddV1_core f hf expA expB manA manB hA1 hA2 hB1 hB2 hge hnoSame
    have hmodel : FAddV1 f a b rm tm =
        (f.pack (BitVec.ofNat 1 0)
          (FAddV1.resExpOf f expA
            ((FAddV1.align f expA expB manA manB).getLsbD (f.mBits + 1)))
          (FAddV1.resManOf f (FAddV1.align f expA expB manA manB)), Flags.zero) := by
      simp [FAddV1, hlt, expA, expB, manA, manB]
    rw [hmodel, hcore.1, hcore.2]
    simp [FAddV1.spec, FAddV1.exactSum, expA, expB, manA, manB]

end Fpu
