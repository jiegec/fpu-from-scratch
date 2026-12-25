import Fpu.FDiv.Impl.FDivV6
import Fpu.FDiv.Spec.FDivV6Spec
import Fpu.FDiv.Proof.FDivV5Proof
import Fpu.FDiv.Proof.FDivV4Proof
import Fpu.FDiv.Proof.FDivV3Proof
import Fpu.BasicLemmas
import Lean.Elab.Tactic.Omega

/-!
# Correctness of FDivV6

The main new argument is that non-restoring division produces the same
ordinary quotient word and remainder-nonzero flag as restoring division.
The remaining step-3/4/5/6 datapath and flags are shared with FDivV5.
-/

namespace Fpu

/-- Signed value of `n` capacity-`n` encoded digits: `x - (~x)`. -/
def FDivV6.nrSig (n x : Nat) : Int :=
  2 * (x : Int) - ((2 : Int) ^ n - 1)

/-- One non-restoring step keeps the signed remainder in `[-B, B)` and
satisfies `2*r = d*B + r'`. -/
theorem FDivV6.nrStep_spec (B : Nat) (_hB : 0 < B) (r : Int)
    (hlo : -((B : Nat) : Int) ≤ r) (hhi : r < (B : Int)) :
    -((B : Nat) : Int) ≤ (FDivV6.nrStep B r).1
      ∧ (FDivV6.nrStep B r).1 < (B : Int)
      ∧ 2 * r = (if (FDivV6.nrStep B r).2 then (1 : Int) else -1)
          * (B : Int) + (FDivV6.nrStep B r).1 := by
  unfold FDivV6.nrStep
  by_cases h : 0 ≤ r
  · simp [h]
    constructor <;> omega
  · have hlt : r < 0 := by omega
    simp [h]
    constructor <;> omega

/-- Iterating a step leaves the remainder in `[-B, B)`. -/
theorem FDivV6.nrLoop_range (B : Nat) (hB : 0 < B) :
    ∀ (n : Nat) (r : Int) (x0 : Nat),
      -((B : Nat) : Int) ≤ r → r < (B : Int) →
      -((B : Nat) : Int) ≤ (FDivV6.nrLoop B n r x0).1
        ∧ (FDivV6.nrLoop B n r x0).1 < (B : Int) := by
  intro n
  induction n with
  | zero =>
      intro r x0 hlo hhi
      simp [FDivV6.nrLoop, hlo, hhi]
  | succ n ih =>
      intro r x0 hlo hhi
      let s := FDivV6.nrStep B r
      have hs := FDivV6.nrStep_spec B hB r hlo hhi
      have hlo1 : -((B : Nat) : Int) ≤ s.1 := hs.1
      have hhi1 : s.1 < (B : Int) := hs.2.1
      change -((B : Nat) : Int) ≤
          (FDivV6.nrLoop B n s.1
            (2 * x0 + if s.2 then 1 else 0)).1
        ∧ (FDivV6.nrLoop B n s.1
            (2 * x0 + if s.2 then 1 else 0)).1 < (B : Int)
      exact ih s.1 (2 * x0 + if s.2 then 1 else 0) hlo1 hhi1

/-- Unfolding the loop for a zero accumulator. -/
theorem FDivV6.nrLoop_succ_zero (B : Nat) (n : Nat) (r : Int) :
    FDivV6.nrLoop B (n + 1) r 0 =
      FDivV6.nrLoop B n (FDivV6.nrStep B r).1
        (if (FDivV6.nrStep B r).2 then 1 else 0) := by
  rw [show FDivV6.nrLoop B (n + 1) r 0 =
      FDivV6.nrLoop B n (FDivV6.nrStep B r).1
        (2 * 0 + (if (FDivV6.nrStep B r).2 then 1 else 0)) from rfl]
  simp

/-- Appending `n` digits to an existing accumulator scales it by `2^n`. -/
theorem FDivV6.nrLoop_accum (B : Nat) :
    ∀ (n : Nat) (r : Int) (x0 : Nat),
      (FDivV6.nrLoop B n r x0).1 = (FDivV6.nrLoop B n r 0).1
      ∧ (FDivV6.nrLoop B n r x0).2 =
        x0 * 2 ^ n + (FDivV6.nrLoop B n r 0).2 := by
  intro n
  induction n with
  | zero =>
      intro r x0
      simp [FDivV6.nrLoop]
  | succ n ih =>
      intro r x0
      have h1 := ih (FDivV6.nrStep B r).1
        (2 * x0 + if (FDivV6.nrStep B r).2 then 1 else 0)
      have h0 := ih (FDivV6.nrStep B r).1
        (if (FDivV6.nrStep B r).2 then 1 else 0)
      rw [show FDivV6.nrLoop B (n + 1) r x0 =
          FDivV6.nrLoop B n (FDivV6.nrStep B r).1
            (2 * x0 + if (FDivV6.nrStep B r).2 then 1 else 0) from rfl]
      rw [FDivV6.nrLoop_succ_zero]
      constructor
      · rw [h1.1, h0.1]
      · rw [h1.2, h0.2]
        rw [Nat.pow_succ, Nat.add_mul]
        ac_rfl

/-- Appending a leading digit transforms the signed-digit value. -/
theorem FDivV6.nrSig_prefix (n : Nat) (b x : Nat) (hb : b = 0 ∨ b = 1) :
    FDivV6.nrSig (n + 1) (b * 2 ^ n + x) =
      (if b = 1 then (1 : Int) else -1) * ((2 ^ n : Nat) : Int)
        + FDivV6.nrSig n x := by
  have hp : (2 : Int) ^ (n + 1) = 2 * (2 : Int) ^ n := by
    rw [Int.pow_succ, Int.mul_comm]
  rcases hb with rfl | rfl
  · simp [FDivV6.nrSig]
    rw [hp]
    omega
  · simp [FDivV6.nrSig]
    rw [hp]
    omega

/-- The signed-digit value and final remainder relation for the non-restoring
loop. -/
theorem FDivV6.nrLoop_spec (B : Nat) (hB : 0 < B) :
    ∀ (n : Nat) (r : Int),
      -((B : Nat) : Int) ≤ r → r < (B : Int) →
      let out := FDivV6.nrLoop B n r 0
      ((2 ^ n : Nat) : Int) * r
          = FDivV6.nrSig n out.2 * (B : Int) + out.1
        ∧ out.2 < 2 ^ n := by
  intro n
  induction n with
  | zero =>
      intro r hlo hhi
      simp [FDivV6.nrLoop, FDivV6.nrSig]
  | succ n ih =>
      intro r hlo hhi
      let s := FDivV6.nrStep B r
      let b := if s.2 then 1 else 0
      have hstep := FDivV6.nrStep_spec B hB r hlo hhi
      have hlo1 : -((B : Nat) : Int) ≤ s.1 := hstep.1
      have hhi1 : s.1 < (B : Int) := hstep.2.1
      have hrel : 2 * r = (if s.2 then (1 : Int) else -1) * (B : Int)
          + s.1 := hstep.2.2
      have hdb : (if s.2 then (1 : Int) else -1)
          = (if b = 1 then (1 : Int) else -1) := by
        by_cases hb : s.2 = true <;> simp [b, hb]
      have hb01 : b = 0 ∨ b = 1 := by
        by_cases hb : s.2 = true <;> simp [b, hb]
      have hacc := FDivV6.nrLoop_accum B n s.1 b
      have hbnd := FDivV6.nrLoop_range B hB n s.1 b hlo1 hhi1
      have ihb := ih s.1 hlo1 hhi1
      -- rewrite the recursive loop with the accumulated prefix
      have hOut : FDivV6.nrLoop B (n + 1) r 0 =
          ((FDivV6.nrLoop B n (FDivV6.nrStep B r).1 0).1,
            b * 2 ^ n + (FDivV6.nrLoop B n (FDivV6.nrStep B r).1 0).2) := by
        rw [FDivV6.nrLoop_succ_zero]
        exact Prod.ext hacc.1 hacc.2
      let out := FDivV6.nrLoop B n s.1 0
      have hboundOut : out.2 < 2 ^ n := ihb.2
      constructor
      · -- value relation
        rw [show (FDivV6.nrLoop B (n + 1) r 0).2 =
            b * 2 ^ n + out.2 from by rw [hOut]]
        rw [show (FDivV6.nrLoop B (n + 1) r 0).1 =
            out.1 from by rw [hOut]]
        have hsig := FDivV6.nrSig_prefix n b out.2 hb01
        have hcast : ((2 ^ (n + 1) : Nat) : Int) =
            2 * ((2 ^ n : Nat) : Int) := by
          rw [Nat.pow_succ, Int.natCast_mul, Int.mul_comm]
          simp
        rw [hcast]
        have hih : ((2 ^ n : Nat) : Int) * s.1 =
            FDivV6.nrSig n out.2 * (B : Int) + out.1 := ihb.1
        calc
          (2 * ((2 ^ n : Nat) : Int)) * r
              = ((2 ^ n : Nat) : Int) * (2 * r) := by ac_rfl
          _ = ((2 ^ n : Nat) : Int)
                * ((if s.2 then (1 : Int) else -1) * (B : Int) + s.1) := by
                rw [hrel]
          _ = (if s.2 then (1 : Int) else -1)
                * (((2 ^ n : Nat) : Int) * (B : Int))
              + ((2 ^ n : Nat) : Int) * s.1 := by
                rw [Int.mul_add]
                ac_rfl
          _ = (if b = 1 then (1 : Int) else -1)
                * (((2 ^ n : Nat) : Int) * (B : Int))
              + (FDivV6.nrSig n out.2 * (B : Int) + out.1) := by
                rw [hdb, hih]
          _ = (FDivV6.nrSig (n + 1) (b * 2 ^ n + out.2)) * (B : Int)
                + out.1 := by
                rw [hsig]
                rw [Int.add_mul]
                ac_rfl
      · -- digit accumulator bound
        rw [show (FDivV6.nrLoop B (n + 1) r 0).2 =
            b * 2 ^ n + out.2 from by rw [hOut]]
        rcases hb01 with hb | hb <;> simp [hb] <;> omega

/-- If `N = Q*B + R` and `R < B`, then `N/B = Q` and `N%B = R`. -/
theorem FDivV6.div_mod_of_eq (N Q B R : Nat) (hR : R < B)
    (h : N = Q * B + R) : N / B = Q ∧ N % B = R := by
  constructor
  · apply Nat.div_eq_of_lt_le
    · omega
    · rw [h, Nat.add_mul, Nat.one_mul]
      omega
  · rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR]

/-- The signed-digit value of a loop result equals the cast of `qSigned`. -/
theorem FDivV6.nrSig_eq_qSigned (N x : Nat)
    (hx : 2 ^ N ≤ 2 * x + 1) :
    ((2 * x + 1 - 2 ^ N : Nat) : Int) = FDivV6.nrSig N x := by
  have hcast : ((2 ^ N : Nat) : Int) = (2 : Int) ^ N := by
    rw [Int.natCast_pow]
    simp
  have hsub : ((2 * x + 1 - 2 ^ N : Nat) : Int) =
      ((2 * x + 1 : Nat) : Int) - ((2 ^ N : Nat) : Int) := by
    rw [Int.ofNat_sub hx]
  rw [hsub, hcast]
  unfold FDivV6.nrSig
  have hxcast : ((2 * x + 1 : Nat) : Int) = 2 * (x : Int) + 1 := by
    simp [Int.natCast_add, Int.natCast_mul]
  rw [hxcast]
  omega

/-- The initial remainder is nonnegative and below `B`. -/
theorem FDivV6.initialRem_bounds (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    0 ≤ FDivV6.initialRem f a b
      ∧ FDivV6.initialRem f a b < (FDivV3.manActual f b : Int) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2 : 2 ^ f.mBits * 2 ≤ B * 2 := Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by simpa [hp] using hA.2
    omega
  by_cases hBA : B ≤ A
  · have hBA' : FDivV3.manActual f b ≤ FDivV3.manActual f a := by
      simpa [A, B] using hBA
    have hq : FDivV6.q0 f a b = 1 := by
      unfold FDivV6.q0
      simp [hBA']
    unfold FDivV6.initialRem
    rw [hq]
    simp
    constructor <;> omega
  · have hAB : A < B := by omega
    have hAB' : ¬ FDivV3.manActual f b ≤ FDivV3.manActual f a := by
      simpa [A, B] using hBA
    have hq : FDivV6.q0 f a b = 0 := by
      unfold FDivV6.q0
      simp [hAB']
    unfold FDivV6.initialRem
    rw [hq]
    simp
    exact hAB



/-- The first encoded fractional digit is `+1`, so the accumulator has its
leading bit set. -/
theorem FDivV6.digitX_ge (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    2 ^ (FDivV6.digitCount f - 1) ≤ FDivV6.digitX f a b := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let N := FDivV6.digitCount f
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hr := FDivV6.initialRem_bounds f hf a b ha hb
  have hN : 1 ≤ N := by
    dsimp [N, FDivV6.digitCount]
    omega
  have hNsplit : N = (N - 1) + 1 := by omega
  let r1 := FDivV6.initialRem f a b
  have hbit : (FDivV6.nrStep B r1).2 = true := by
    unfold FDivV6.nrStep
    have : 0 ≤ r1 := hr.1
    simp [this]
  have hstep : FDivV6.nrLoop B N r1 0 =
      FDivV6.nrLoop B (N - 1) (FDivV6.nrStep B r1).1 1 := by
    rw [show N = (N - 1) + 1 from hNsplit, FDivV6.nrLoop_succ_zero]
    simp [hbit]
  have hacc := FDivV6.nrLoop_accum B (N - 1)
    (FDivV6.nrStep B r1).1 1
  have hx : FDivV6.digitX f a b =
      1 * 2 ^ (N - 1) + (FDivV6.nrLoop B (N - 1)
        (FDivV6.nrStep B r1).1 0).2 := by
    unfold FDivV6.digitX FDivV6.nrResult
    rw [hstep]
    exact hacc.2
  change 2 ^ (N - 1) ≤ FDivV6.digitX f a b
  rw [hx]
  omega

/-- Non-restoring division produces the ordinary quotient word and the same
nonzero-remainder status as restoring division. -/
theorem FDivV6.step2_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.wordNat f a b = FDivV3.quotient f a b
      ∧ FDivV6.remainderNonZero f a b =
        decide (FDivV3.manActual f a * 2 ^ (f.mBits + 2)
          % FDivV3.manActual f b ≠ 0) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let N := FDivV6.digitCount f
  let x := FDivV6.digitX f a b
  let r := FDivV6.finalRem f a b
  let q0 := FDivV6.q0 f a b
  let S := q0 * 2 ^ N + FDivV6.qSigned f a b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hN : N = f.mBits + 2 := rfl
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2 : 2 ^ f.mBits * 2 ≤ B * 2 := Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by simpa [hp] using hA.2
    omega
  have hr := FDivV6.initialRem_bounds f hf a b ha hb
  have hrlo : -((B : Nat) : Int) ≤ FDivV6.initialRem f a b := by omega
  have hspec := FDivV6.nrLoop_spec B hBpos N
    (FDivV6.initialRem f a b) hrlo hr.2
  -- reveal the loop result
  have hval := hspec.1
  have hxbound := hspec.2
  change ((2 ^ N : Nat) : Int) * (FDivV6.initialRem f a b)
      = FDivV6.nrSig N x * (B : Int) + r at hval
  -- x has its leading bit set, hence qSigned is positive
  have hxge : 2 ^ (N - 1) ≤ FDivV6.digitX f a b := by
    simpa [N] using FDivV6.digitX_ge f hf a b ha hb
  have hpowN : 2 ^ N = 2 * 2 ^ (N - 1) := by
    have hNge : 1 ≤ N := by
      dsimp [N, FDivV6.digitCount]
      omega
    calc
      2 ^ N = 2 ^ ((N - 1) + 1) := by
        congr 1
      _ = 2 ^ (N - 1) * 2 := Nat.pow_succ 2 (N - 1)
      _ = 2 * 2 ^ (N - 1) := Nat.mul_comm _ _
  have hxlow : 2 ^ N ≤ 2 * x + 1 := by
    change 2 ^ N ≤ 2 * FDivV6.digitX f a b + 1
    omega
  have hqsignedCast : (FDivV6.qSigned f a b : Int) = FDivV6.nrSig N x :=
    FDivV6.nrSig_eq_qSigned N x hxlow
  have hqSigned_pos : 1 ≤ FDivV6.qSigned f a b := by
    unfold FDivV6.qSigned
    change 1 ≤ 2 * FDivV6.digitX f a b + 1 - 2 ^ N
    have hstrong : 2 ^ N + 1 ≤ 2 * FDivV6.digitX f a b + 1 := by omega
    omega
  have hrdef : FDivV6.finalRem f a b = r := rfl
  have hrange : -((B : Nat) : Int) ≤ r ∧ r < (B : Int) := by
    have hloop := FDivV6.nrLoop_range B hBpos N
      (FDivV6.initialRem f a b) 0 hrlo hr.2
    simpa [r, FDivV6.finalRem, FDivV6.nrResult] using hloop
  have hq0_cases : q0 = 0 ∨ q0 = 1 := by
    unfold q0 FDivV6.q0
    by_cases h : FDivV3.manActual f b ≤ FDivV3.manActual f a <;> simp [h]
  -- invariant in terms of A, q0, S and the final remainder
  have hS_cast : (S : Int) = (q0 : Int) * ((2 ^ N : Nat) : Int)
      + FDivV6.nrSig N x := by
    dsimp [S]
    rw [hqsignedCast]
  have hleft : ((A * 2 ^ N : Nat) : Int) =
      ((2 ^ N : Nat) : Int) * (A : Int) := by
    rw [Int.natCast_mul]
    ac_rfl
  have hint : ((A * 2 ^ N : Nat) : Int) = (S : Int) * (B : Int) + r := by
    rw [hleft, hS_cast]
    rcases hq0_cases with hq0 | hq0
    · -- q0 = 0
      have hr1 : FDivV6.initialRem f a b = (A : Int) := by
        unfold FDivV6.initialRem
        rw [show FDivV6.q0 f a b = 0 from hq0]
        simp [A]
      rw [hr1] at hval
      simp [hq0] at *
      exact hval
    · -- q0 = 1
      have hr1 : FDivV6.initialRem f a b = (A : Int) - (B : Int) := by
        unfold FDivV6.initialRem
        rw [show FDivV6.q0 f a b = 1 from hq0]
        simp [A, B]
      rw [hr1] at hval
      rw [Int.mul_sub] at hval
      simp [hq0] at *
      rw [Int.add_mul]
      omega
  -- final division cases
  have hwordRem : FDivV6.wordNat f a b = FDivV3.quotient f a b
      ∧ FDivV6.remainderNonZero f a b =
        decide (A * 2 ^ N % B ≠ 0) := by
    by_cases hneg : r < 0
    · -- negative final remainder: borrow
      have hrge : -((B : Nat) : Int) ≤ r := hrange.1
      let R := (r + (B : Int)).toNat
      have hRcast : (R : Int) = r + (B : Int) :=
        Int.toNat_of_nonneg (by omega)
      have hRlt : R < B := by
        have : (R : Int) < (B : Int) := by rw [hRcast]; omega
        exact_mod_cast this
      have hborrow : FDivV6.borrow f a b = 1 := by
        unfold FDivV6.borrow
        rw [hrdef]
        simp [hneg]
      have hSpos : 1 ≤ S := by
        dsimp [S]
        omega
      have hword : FDivV6.wordNat f a b = S - 1 := by
        unfold FDivV6.wordNat
        dsimp [S]
        rw [hborrow]
        have hqs : 1 ≤ FDivV6.qSigned f a b := hqSigned_pos
        rw [← Nat.add_sub_assoc hqs]
      have hEqInt : ((A * 2 ^ N : Nat) : Int)
          = ((S - 1) * B + R : Nat) := by
        have hSone : ((S - 1 : Nat) : Int) = (S : Int) - 1 := by
          rw [Int.ofNat_sub hSpos]
          simp
        have hR : (R : Int) = r + (B : Int) := hRcast
        have hSB : (((S - 1) * B + R : Nat) : Int)
            = ((S - 1 : Nat) : Int) * (B : Int) + (R : Int) := by
          rw [Int.natCast_add, Int.natCast_mul]
        rw [hSB, hSone, hR]
        rw [Int.sub_mul]
        omega
      have hEqNat : A * 2 ^ N = (S - 1) * B + R := by
        exact_mod_cast hEqInt
      have hdiv := FDivV6.div_mod_of_eq (A * 2 ^ N) (S - 1) B R hRlt hEqNat
      have hrem_nz : FDivV6.remainderNonZero f a b = decide (R ≠ 0) := by
        unfold FDivV6.remainderNonZero
        change (decide (r ≠ 0) && decide (r ≠ -((B : Nat) : Int)))
            = decide (R ≠ 0)
        have hr0 : r ≠ 0 := by omega
        have hdecz : decide (r ≠ 0) = true := decide_eq_true hr0
        by_cases hR0 : R = 0
        · have heqnegB : r = -((B : Nat) : Int) := by
            have : (R : Int) = 0 := by simp [hR0]
            rw [hRcast] at this
            omega
          have hdecn : decide (r ≠ -((B : Nat) : Int)) = false := by
            simp [heqnegB]
          have hdec0 : decide (R ≠ 0) = false := by simp [hR0]
          simp [hdecz, hdecn, hdec0]
        · have hrneB : r ≠ -((B : Nat) : Int) := by
            intro heq
            apply hR0
            have : (R : Int) = 0 := by rw [hRcast, heq]; omega
            exact Int.ofNat.inj (by simpa using this)
          have hdecn : decide (r ≠ -((B : Nat) : Int)) = true :=
            decide_eq_true hrneB
          have hdec0 : decide (R ≠ 0) = true := decide_eq_true hR0
          simp [hdecz, hdecn, hdec0]
      constructor
      · rw [hword]
        rw [show FDivV3.quotient f a b = A * 2 ^ N / B from by
          have hqeq := FDivV3.quotient_eq f hf a b ha hb
          simpa [A, B, N, FDivV6.digitCount] using hqeq]
        exact hdiv.1.symm
      · rw [hrem_nz]
        have hmod : A * 2 ^ N % B = R := hdiv.2
        rw [hmod]
    · -- nonnegative final remainder: no borrow
      have hr0 : 0 ≤ r := by omega
      let R := r.toNat
      have hRcast : (R : Int) = r := Int.toNat_of_nonneg hr0
      have hRlt : R < B := by
        have : (R : Int) < (B : Int) := by rw [hRcast]; exact hrange.2
        exact_mod_cast this
      have hborrow : FDivV6.borrow f a b = 0 := by
        unfold FDivV6.borrow
        rw [hrdef]
        simp [hneg]
      have hword : FDivV6.wordNat f a b = S := by
        unfold FDivV6.wordNat
        dsimp [S]
        rw [hborrow]
        simp
        rfl
      have hEqInt : ((A * 2 ^ N : Nat) : Int)
          = (S * B + R : Nat) := by
        have hR : (R : Int) = r := hRcast
        have hSB : ((S * B + R : Nat) : Int)
            = (S : Int) * (B : Int) + (R : Int) := by
          rw [Int.natCast_add, Int.natCast_mul]
        rw [hSB, hR]
        exact hint
      have hEqNat : A * 2 ^ N = S * B + R := by
        exact_mod_cast hEqInt
      have hdiv := FDivV6.div_mod_of_eq (A * 2 ^ N) S B R hRlt hEqNat
      have hrem_nz : FDivV6.remainderNonZero f a b = decide (R ≠ 0) := by
        unfold FDivV6.remainderNonZero
        change (decide (r ≠ 0) && decide (r ≠ -((B : Nat) : Int)))
            = decide (R ≠ 0)
        have hrneB : r ≠ -((B : Nat) : Int) := by omega
        have hdecneg : decide (r ≠ -((B : Nat) : Int)) = true :=
          decide_eq_true hrneB
        by_cases hR0 : R = 0
        · have hr_zero : r = 0 := by
            have : (R : Int) = 0 := by simp [hR0]
            rw [hRcast] at this
            exact this
          have hdecz : decide (r ≠ 0) = false := by simp [hr_zero]
          have hdec0 : decide (R ≠ 0) = false := by simp [hR0]
          simp [hdecz, hdecneg, hdec0]
        · have hRne : r ≠ 0 := by
            intro heq
            apply hR0
            have : (R : Int) = 0 := by rw [hRcast, heq]
            exact Int.ofNat.inj (by simpa using this)
          have hdecz : decide (r ≠ 0) = true := decide_eq_true hRne
          have hdec0 : decide (R ≠ 0) = true := decide_eq_true hR0
          simp [hdecz, hdecneg, hdec0]
      constructor
      · rw [hword]
        rw [show FDivV3.quotient f a b = A * 2 ^ N / B from by
          have hqeq := FDivV3.quotient_eq f hf a b ha hb
          simpa [A, B, N, FDivV6.digitCount] using hqeq]
        exact hdiv.1.symm
      · rw [hrem_nz]
        have hmod : A * 2 ^ N % B = R := hdiv.2
        rw [hmod]
  rw [hwordRem.1, hwordRem.2]
  rw [show A = FDivV3.manActual f a from rfl, show B = FDivV3.manActual f b from rfl]
  rw [show N = f.mBits + 2 from rfl]
  exact ⟨rfl, rfl⟩


/-- The V6 quotient word equals the restoring quotient word. -/
theorem FDivV6.word_eq_quotient (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.word f a b =
      BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b) := by
  unfold FDivV6.word
  rw [(FDivV6.step2_eq f hf a b ha hb).1]

/-- The high quotient bit agrees with the restoring implementation. -/
theorem FDivV6.msb_eq_leq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.msb f a b =
      decide (FDivV3.manActual f b ≤ FDivV3.manActual f a) := by
  unfold FDivV6.msb
  rw [FDivV6.word_eq_quotient f hf a b ha hb]
  exact FDivV3.msb_eq f hf a b ha hb

/-- The V6 step-3 mantissa extraction agrees with the restoring
implementation. -/
theorem FDivV6.step3Man_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.step3Man f a b = FDivV3.step3Man f a b := by
  unfold FDivV6.step3Man FDivV3.step3Man
  rw [FDivV6.word_eq_quotient f hf a b ha hb]

/-- The V6 normalized round bit agrees with the restoring implementation. -/
theorem FDivV6.oldRoundBit_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.oldRoundBit f a b = FDivV3.oldRoundBit f a b := by
  unfold FDivV6.oldRoundBit FDivV3.oldRoundBit
  rw [FDivV6.word_eq_quotient f hf a b ha hb]

/-- The V6 normalized sticky bit agrees with the restoring implementation. -/
theorem FDivV6.oldStickyBit_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.oldStickyBit f a b = FDivV3.oldStickyBit f a b := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2 : 2 ^ f.mBits * 2 ≤ B * 2 := Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by simpa [hp] using hA.2
    omega
  have hword_nat : (FDivV6.word f a b).toNat = FDivV3.quotient f a b := by
    rw [FDivV6.word_eq_quotient f hf a b ha hb, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (FDivV3.quotient_bounds f hf a b ha hb).2
  have hremNZ : FDivV6.remainderNonZero f a b =
      decide (A * 2 ^ (f.mBits + 2) % B ≠ 0) := by
    simpa [A, B] using (FDivV6.step2_eq f hf a b ha hb).2
  have hmsb_leq : FDivV6.msb f a b =
      decide (FDivV3.manActual f b ≤ FDivV3.manActual f a) :=
    FDivV6.msb_eq_leq f hf a b ha hb
  have hv3 := FDivV3.oldStickyBit_eq f hf a b ha hb
  by_cases hBA : B ≤ A
  · -- q0 = 1: the last quotient bit and the final remainder combine.
    have hBA' : FDivV3.manActual f b ≤ FDivV3.manActual f a := by
      simpa [A, B] using hBA
    have hmsb_true : FDivV6.msb f a b = true := by
      rw [hmsb_leq]
      exact decide_eq_true hBA'
    have hspecRem : FDivV3.specRem f a b = A * 2 ^ f.mBits % B := by
      unfold FDivV3.specRem
      dsimp [A, B]
      rw [ite_eq_left hBA']
    let N := A * 2 ^ (f.mBits + 1)
    have hNB : N % B = 2 * FDivV3.specRem f a b % B := by
      dsimp [N]
      rw [show A * 2 ^ (f.mBits + 1) = 2 * (A * 2 ^ f.mBits) by
        rw [Nat.pow_succ]
        ac_rfl]
      rw [hspecRem, ← Nat.mul_mod_mod 2 (A * 2 ^ f.mBits) B]
    have hNlt : N % B < B := Nat.mod_lt _ hBpos
    have hremNZ' : FDivV6.remainderNonZero f a b =
        decide ((2 * (N % B)) % B ≠ 0) := by
      rw [hremNZ]
      have hpow : A * 2 ^ (f.mBits + 2) = 2 * N := by
        dsimp [N]
        rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ]
        ac_rfl
      rw [hpow, ← Nat.mul_mod_mod 2 N B]
    have hbit : (FDivV6.word f a b).getLsbD 0 =
        decide (B ≤ 2 * (N % B)) := by
      rw [FDivV2.getLsbD_zero_decide, hword_nat]
      have hQeq : FDivV3.quotient f a b = 2 * N / B := by
        rw [FDivV3.quotient_eq f hf a b ha hb]
        dsimp [A, B, N]
        congr 1
        rw [Nat.pow_succ]
        ac_rfl
      rw [hQeq]
      have h2 := FDivV2.two_mul_div_mod_two N B hBpos
      rw [h2]
      by_cases hle : B ≤ 2 * (N % B) <;> simp [hle]
    unfold FDivV6.oldStickyBit
    rw [ite_eq_left hmsb_true, hbit, hremNZ']
    have hnonzero := FDivV2.bool_nonzero B (N % B) hBpos hNlt
    rw [hnonzero, hv3, hNB]
  · -- q0 = 0: only the final remainder matters.
    have hBA' : ¬ FDivV3.manActual f b ≤ FDivV3.manActual f a := by
      simpa [A, B] using hBA
    have hmsb_false : FDivV6.msb f a b = false := by
      rw [hmsb_leq]
      exact decide_eq_false hBA'
    have hspecRem : FDivV3.specRem f a b = A * 2 ^ (f.mBits + 1) % B := by
      unfold FDivV3.specRem
      dsimp [A, B]
      rw [ite_eq_right hBA']
    have hmsb_not : ¬ (FDivV6.msb f a b = true) := by
      rw [hmsb_false]
      simp
    unfold FDivV6.oldStickyBit
    rw [ite_eq_right hmsb_not, hremNZ, hv3, hspecRem]
    have hpow : A * 2 ^ (f.mBits + 2) = 2 * (A * 2 ^ (f.mBits + 1)) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hpow, ← Nat.mul_mod_mod 2 (A * 2 ^ (f.mBits + 1)) B]


/-- V6 exponent normalization agrees with the restoring implementation. -/
theorem FDivV6.expAdj_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.expAdj f a b = FDivV3.expAdj f a b := by
  unfold FDivV6.expAdj FDivV3.expAdj
  rw [FDivV6.msb_eq_leq f hf a b ha hb, FDivV3.msb_eq f hf a b ha hb]

/-- V6 normalized significand agrees with the restoring implementation. -/
theorem FDivV6.normalizedQ_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.normalizedQ f a b = FDivV3.normalizedQ f a b := by
  unfold FDivV6.normalizedQ FDivV3.normalizedQ
  rw [FDivV6.step3Man_eq_v3 f hf a b ha hb]

/-- V6 subnormal-output decision agrees with V3. -/
theorem FDivV6.outputSubnormal_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.outputSubnormal f a b = FDivV3.outputSubnormal f a b := by
  unfold FDivV6.outputSubnormal FDivV3.outputSubnormal
  rw [FDivV6.expAdj_eq_v3 f hf a b ha hb]

/-- V6 subnormal right shift agrees with V3. -/
theorem FDivV6.rightShift_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.rightShift f a b = FDivV3.rightShift f a b := by
  unfold FDivV6.rightShift FDivV3.rightShift
  rw [FDivV6.outputSubnormal_eq_v3 f hf a b ha hb,
    FDivV6.expAdj_eq_v3 f hf a b ha hb]

/-- V6 mantissa alignment agrees with V3. -/
theorem FDivV6.resManAfterShift_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.resManAfterShift f a b = FDivV3.resManAfterShift f a b := by
  unfold FDivV6.resManAfterShift FDivV3.resManAfterShift
  rw [FDivV6.outputSubnormal_eq_v3 f hf a b ha hb,
    FDivV6.normalizedQ_eq_v3 f hf a b ha hb,
    FDivV6.rightShift_eq_v3 f hf a b ha hb,
    FDivV6.step3Man_eq_v3 f hf a b ha hb]

/-- V6 round bit after alignment agrees with V3. -/
theorem FDivV6.roundBitAfterShift_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.roundBitAfterShift f a b = FDivV3.roundBitAfterShift f a b := by
  unfold FDivV6.roundBitAfterShift FDivV3.roundBitAfterShift
  rw [FDivV6.outputSubnormal_eq_v3 f hf a b ha hb,
    FDivV6.normalizedQ_eq_v3 f hf a b ha hb,
    FDivV6.rightShift_eq_v3 f hf a b ha hb,
    FDivV6.oldRoundBit_eq_v3 f hf a b ha hb]

/-- V6 sticky bit after alignment agrees with V3. -/
theorem FDivV6.stickyBitAfterShift_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.stickyBitAfterShift f a b = FDivV3.stickyBitAfterShift f a b := by
  unfold FDivV6.stickyBitAfterShift FDivV3.stickyBitAfterShift
  rw [FDivV6.outputSubnormal_eq_v3 f hf a b ha hb,
    FDivV6.oldStickyBit_eq_v3 f hf a b ha hb,
    FDivV6.oldRoundBit_eq_v3 f hf a b ha hb,
    FDivV6.normalizedQ_eq_v3 f hf a b ha hb,
    FDivV6.rightShift_eq_v3 f hf a b ha hb]

/-- V6 adjusted exponent after alignment agrees with V3. -/
theorem FDivV6.expDivAdjAfterShift_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivV6.expDivAdjAfterShift f a b = FDivV3.expDivAdjAfterShift f a b := by
  unfold FDivV6.expDivAdjAfterShift FDivV3.expDivAdjAfterShift
  rw [FDivV6.outputSubnormal_eq_v3 f hf a b ha hb,
    FDivV6.expAdj_eq_v3 f hf a b ha hb]

/-- V6 rounding increment agrees with V3. -/
theorem FDivV6.incrementOf_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV6.incrementOf f a b rm = FDivV3.incrementOf f a b rm := by
  unfold FDivV6.incrementOf FDivV3.incrementOf
  rw [FDivV6.roundBitAfterShift_eq_v3 f hf a b ha hb,
    FDivV6.stickyBitAfterShift_eq_v3 f hf a b ha hb,
    FDivV6.resManAfterShift_eq_v3 f hf a b ha hb]

/-- V6 rounding carry agrees with V3. -/
theorem FDivV6.carryAfterPlusOf_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV6.carryAfterPlusOf f a b rm = FDivV3.carryAfterPlusOf f a b rm := by
  unfold FDivV6.carryAfterPlusOf FDivV3.carryAfterPlusOf
  rw [FDivV6.resManAfterShift_eq_v3 f hf a b ha hb,
    FDivV6.incrementOf_eq_v3 f hf a b ha hb]

/-- V6 final mantissa agrees with V3. -/
theorem FDivV6.resManFinalOf_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV6.resManFinalOf f a b rm = FDivV3.resManFinalOf f a b rm := by
  unfold FDivV6.resManFinalOf FDivV3.resManFinalOf
  rw [FDivV6.carryAfterPlusOf_eq_v3 f hf a b ha hb,
    FDivV6.resManAfterShift_eq_v3 f hf a b ha hb,
    FDivV6.incrementOf_eq_v3 f hf a b ha hb]

/-- V6 final adjusted exponent agrees with V3. -/
theorem FDivV6.expDivAdjAfterPlus_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV6.expDivAdjAfterPlus f a b rm = FDivV3.expDivAdjAfterPlus f a b rm := by
  unfold FDivV6.expDivAdjAfterPlus FDivV3.expDivAdjAfterPlus
  rw [FDivV6.expDivAdjAfterShift_eq_v3 f hf a b ha hb,
    FDivV6.carryAfterPlusOf_eq_v3 f hf a b ha hb]

/-- V6 result exponent field agrees with V3. -/
theorem FDivV6.resExpOf_eq_v3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV6.resExpOf f a b rm = FDivV3.resExpOf f a b rm := by
  unfold FDivV6.resExpOf FDivV3.resExpOf
  rw [FDivV6.expDivAdjAfterPlus_eq_v3 f hf a b ha hb]

/-- V6 overflow detection agrees with V4. -/
theorem FDivV6.overflowOf_eq_v4 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV6.overflowOf f a b rm = FDivV4.overflowOf f a b rm := by
  unfold FDivV6.overflowOf FDivV4.overflowOf
  rw [FDivV6.expDivAdjAfterPlus_eq_v3 f hf a b ha hb]

/-- V6 after-rounding tininess agrees with V5. -/
theorem FDivV6.tinyAfterRound_eq_v5 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV6.tinyAfterRound f a b rm = FDivV5.tinyAfterRound f a b rm := by
  unfold FDivV6.tinyAfterRound FDivV5.tinyAfterRound
  rw [FDivV6.expAdj_eq_v3 f hf a b ha hb,
    FDivV6.step3Man_eq_v3 f hf a b ha hb,
    FDivV6.oldRoundBit_eq_v3 f hf a b ha hb,
    FDivV6.oldStickyBit_eq_v3 f hf a b ha hb]

/-- The V6 finite result equals the V4 finite result. -/
theorem FDivV6.finiteResult_eq_v4 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) :
    FDivV6.finiteResult f a b rm = FDivV4.finiteResult f a b rm := by
  unfold FDivV6.finiteResult FDivV4.finiteResult FDivV4.resSignOf
  rw [FDivV6.overflowOf_eq_v4 f hf a b ha hb,
    FDivV6.resExpOf_eq_v3 f hf a b ha hb,
    FDivV6.resManFinalOf_eq_v3 f hf a b ha hb]

/-- V6 flags equal V5 flags on finite nonzero inputs. -/
theorem FDivV6.flags_eq_v5 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FDivV6.flags f a b rm tm = FDivV5.flags f a b rm tm := by
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · have hfinA : f.isFiniteNonzeroB a = true := (Bool.and_eq_true_iff.mp hfin).1
    have hfinB : f.isFiniteNonzeroB b = true := (Bool.and_eq_true_iff.mp hfin).2
    have ha : f.isFiniteNonzero a :=
      (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
    have hb : f.isFiniteNonzero b :=
      (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
    have hover := FDivV6.overflowOf_eq_v4 f hf a b ha hb rm
    have hrb := FDivV6.roundBitAfterShift_eq_v3 f hf a b ha hb
    have hsb := FDivV6.stickyBitAfterShift_eq_v3 f hf a b ha hb
    have htinyB := FDivV6.outputSubnormal_eq_v3 f hf a b ha hb
    have htinyA := FDivV6.tinyAfterRound_eq_v5 f hf a b ha hb rm
    unfold FDivV6.flags FDivV5.flags
    simp only [hfin, Bool.true_and]
    cases tm with
    | before => simp [hover, hrb, hsb, htinyB]
    | after => simp [hover, hrb, hsb, htinyA]
  · have hfinFalse : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfin
    unfold FDivV6.flags FDivV5.flags
    simp [hfinFalse]

/-- The V6 model equals the V5 model on all inputs. -/
theorem FDivV6.eq_v5 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FDivV6 f a b rm tm = FDivV5 f a b rm tm := by
  unfold FDivV6 FDivV5 FDivV4
  have hsel :
      FDivV4.select f a b rm (FDivV6.finiteResult f a b rm)
        = FDivV4.select f a b rm (FDivV4.finiteResult f a b rm) := by
    by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
    · have hfinA : f.isFiniteNonzeroB a = true := (Bool.and_eq_true_iff.mp hfin).1
      have hfinB : f.isFiniteNonzeroB b = true := (Bool.and_eq_true_iff.mp hfin).2
      have ha : f.isFiniteNonzero a :=
        (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
      have hb : f.isFiniteNonzero b :=
        (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
      rw [FDivV6.finiteResult_eq_v4 f hf a b ha hb rm]
    · have hfinFalse : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
        Bool.eq_false_iff.mpr hfin
      -- for non-finite inputs the selector ignores its fallback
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
                  -- all classifications are false, contradicting hfinFalse
                  have hfin' : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true := by
                    simp [Format.isFiniteNonzeroB, hzaf, hiaf, hnaf, hzbf, hibf, hnbf]
                  rw [hfin'] at hfinFalse
                  cases hfinFalse
  have hflags := FDivV6.flags_eq_v5 f hf a b rm tm
  rw [hsel, hflags]

/-- FDivV6 produces the V5 specification on all inputs. -/
theorem FDivV6_correct : FDivV6_correct_statement := by
  unfold FDivV6_correct_statement
  intro f hf a b rm tm
  rw [FDivV6.eq_v5 f hf a b rm tm]
  exact FDivV5_correct f hf a b rm tm

end Fpu
