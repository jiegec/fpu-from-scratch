import Fpu.FDiv.Spec.FDivMultiCycleV3Spec
import Fpu.FDiv.Proof.FDivV7Proof
import Fpu.FDiv.Proof.FDivMultiCycleProof
import Fpu.FDiv.Proof.FDivMultiCycleV1Proof

/-!
FDivMultiCycleV3 executes one radix-4 SRT digit step per cycle using the
P-D threshold table and carry-save arithmetic.  The proof verifies the
threshold table and radix-4 digit legality, shows that the hardware loop and
extended quotient agree with the radix-4 recurrence and FDivV6, and concludes
protocol and implementation correctness.
-/

namespace Fpu

namespace FDivMultiCycleV3

/-- Protocol correctness for V3. -/
theorem protocol (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    let m := start f a b rm tm
    let out := FDivMultiCycle.iterateN f (iterCycles f - 1)
      (iterCycles f) m
    FDivMultiCycle.ready f (FDivMultiCycle.reset f) = true
      ∧ FDivMultiCycle.ready f m = false
      ∧ m.state = .iterate
      ∧ m.iter = 0
      ∧ m.result = some (compute f a b rm tm)
      ∧ out.state = .output
      ∧ FDivMultiCycle.valid f out = true
      ∧ FDivMultiCycle.response f out = some (compute f a b rm tm)
      ∧ (let m' := FDivMultiCycle.leaveOutput f out;
          m'.state = .input ∧ FDivMultiCycle.ready f m' = true
            ∧ FDivMultiCycle.valid f m' = false
            ∧ FDivMultiCycle.response f m' = none) := by
  apply FDivMultiCycle.correct_after_cycles f (iterCycles f) (iterCycles f - 1)
    (compute f a b rm tm)
  · unfold iterCycles totalDigits
    have hm : 1 ≤ f.mBits := hf.2
    omega
  · rfl

end FDivMultiCycleV3

namespace FDivMultiCycleV3

set_option linter.unusedSimpArgs false

theorem srt4_pd_legal_of_interval (f : Format) (_hf : f.Valid)
    (B : Nat) (h : Int) (r : Int)
    (hB2 : 2 * FDivV7.u f ≤ B)
    (hB4 : B < 4 * FDivV7.u f)
    (hrlo : -((B : Nat) : Int) ≤ r) (hrhi : r < (B : Int))
    (hlo : h * ((FDivV7.u f : Nat) : Int) ≤ 4 * r)
    (hhi : 4 * r < (h + 2) * ((FDivV7.u f : Nat) : Int)) :
    (-((B : Nat) : Int) ≤ 4 * r - srt4PdDigit f B h * (B : Int) ∧
      4 * r - srt4PdDigit f B h * (B : Int) < (B : Int)) := by
  have hB2I : 2 * ((FDivV7.u f : Nat) : Int) ≤ (B : Int) := by exact_mod_cast hB2
  have hB4I : (B : Int) < 4 * ((FDivV7.u f : Nat) : Int) := by exact_mod_cast hB4
  have hWnonneg : (0 : Int) ≤ ((FDivV7.u f : Nat) : Int) := by exact_mod_cast Nat.zero_le (FDivV7.u f)
  have hhi' : 4 * r < h * ((FDivV7.u f : Nat) : Int) + 2 * ((FDivV7.u f : Nat) : Int) := by
    have := hhi
    rw [Int.add_mul] at this
    exact this
  by_cases hreg0 : 2 * B < 5 * FDivV7.u f
  · have hR : srt4Region f B = 0 := by simp [srt4Region, hreg0]
    have hth3 : srt4Th3 f B = 5 := by simp [srt4Th3, hR]
    have hth2 : srt4Th2 f B = 3 := by simp [srt4Th2, hR]
    have hth1 : srt4Th1 f B = 1 := by simp [srt4Th1]
    have hth0 : srt4Th0 f B = -2 := by simp [srt4Th0]
    have hthN1 : srt4ThNeg1 f B = -4 := by simp [srt4ThNeg1, hR]
    have hthN2 : srt4ThNeg2 f B = -6 := by simp [srt4ThNeg2, hR]
    have hreg0I : 2 * (B : Int) < 5 * ((FDivV7.u f : Nat) : Int) := by exact_mod_cast hreg0
    by_cases hc0 : (5 : Int) ≤ h
    · have hd : srt4PdDigit f B h = 3 := by
        unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0]
      rw [hd]
      have hL : (5 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc0 hWnonneg
      omega
    ·
      by_cases hc1 : (3 : Int) ≤ h
      · have hd : srt4PdDigit f B h = 2 := by
          unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1]
        rw [hd]
        have hL : (3 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc1 hWnonneg
        have hUle : h ≤ (4 : Int) := by omega
        have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (4 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
        omega
      ·
        by_cases hc2 : (1 : Int) ≤ h
        · have hd : srt4PdDigit f B h = 1 := by
            unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2]
          rw [hd]
          have hL : (1 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc2 hWnonneg
          have hUle : h ≤ (2 : Int) := by omega
          have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (2 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
          omega
        ·
          by_cases hc3 : (-2 : Int) ≤ h
          · have hd : srt4PdDigit f B h = 0 := by
              unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3]
            rw [hd]
            have hL : (-2 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc3 hWnonneg
            have hUle : h ≤ (0 : Int) := by omega
            have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (0 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
            omega
          ·
            by_cases hc4 : (-4 : Int) ≤ h
            · have hd : srt4PdDigit f B h = -1 := by
                unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3, hc4]
              rw [hd]
              have hL : (-4 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc4 hWnonneg
              have hUle : h ≤ (-3 : Int) := by omega
              have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (-3 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
              omega
            ·
              by_cases hc5 : (-6 : Int) ≤ h
              · have hd : srt4PdDigit f B h = -2 := by
                  unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3, hc4, hc5]
                rw [hd]
                have hL : (-6 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc5 hWnonneg
                have hUle : h ≤ (-5 : Int) := by omega
                have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (-5 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
                omega
              ·
                have hd : srt4PdDigit f B h = -3 := by
                  unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3, hc4, hc5]
                rw [hd]
                have hUle : h ≤ (-7 : Int) := by omega
                have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (-7 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
                omega
  · by_cases hreg1 : B < 3 * FDivV7.u f
    · have hR : srt4Region f B = 1 := by simp [srt4Region, hreg0, hreg1]
      have hth3 : srt4Th3 f B = 6 := by simp [srt4Th3, hR]
      have hth2 : srt4Th2 f B = 4 := by simp [srt4Th2, hR]
      have hth1 : srt4Th1 f B = 1 := by simp [srt4Th1]
      have hth0 : srt4Th0 f B = -2 := by simp [srt4Th0]
      have hthN1 : srt4ThNeg1 f B = -5 := by simp [srt4ThNeg1, hR]
      have hthN2 : srt4ThNeg2 f B = -7 := by simp [srt4ThNeg2, hR]
      have hreg0I : 5 * ((FDivV7.u f : Nat) : Int) ≤ 2 * (B : Int) := by
        have hn : 5 * FDivV7.u f ≤ 2 * B := by omega
        exact_mod_cast hn
      have hreg1I : (B : Int) < 3 * ((FDivV7.u f : Nat) : Int) := by exact_mod_cast hreg1
      by_cases hc0 : (6 : Int) ≤ h
      · have hd : srt4PdDigit f B h = 3 := by
          unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0]
        rw [hd]
        have hL : (6 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc0 hWnonneg
        omega
      ·
        by_cases hc1 : (4 : Int) ≤ h
        · have hd : srt4PdDigit f B h = 2 := by
            unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1]
          rw [hd]
          have hL : (4 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc1 hWnonneg
          have hUle : h ≤ (5 : Int) := by omega
          have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (5 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
          omega
        ·
          by_cases hc2 : (1 : Int) ≤ h
          · have hd : srt4PdDigit f B h = 1 := by
              unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2]
            rw [hd]
            have hL : (1 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc2 hWnonneg
            have hUle : h ≤ (3 : Int) := by omega
            have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (3 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
            omega
          ·
            by_cases hc3 : (-2 : Int) ≤ h
            · have hd : srt4PdDigit f B h = 0 := by
                unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3]
              rw [hd]
              have hL : (-2 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc3 hWnonneg
              have hUle : h ≤ (0 : Int) := by omega
              have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (0 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
              omega
            ·
              by_cases hc4 : (-5 : Int) ≤ h
              · have hd : srt4PdDigit f B h = -1 := by
                  unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3, hc4]
                rw [hd]
                have hL : (-5 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc4 hWnonneg
                have hUle : h ≤ (-3 : Int) := by omega
                have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (-3 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
                omega
              ·
                by_cases hc5 : (-7 : Int) ≤ h
                · have hd : srt4PdDigit f B h = -2 := by
                    unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3, hc4, hc5]
                  rw [hd]
                  have hL : (-7 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc5 hWnonneg
                  have hUle : h ≤ (-6 : Int) := by omega
                  have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (-6 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
                  omega
                ·
                  have hd : srt4PdDigit f B h = -3 := by
                    unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3, hc4, hc5]
                  rw [hd]
                  have hUle : h ≤ (-8 : Int) := by omega
                  have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (-8 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
                  omega
    · have hR : srt4Region f B = 2 := by simp [srt4Region, hreg0, hreg1]
      have hth3 : srt4Th3 f B = 8 := by simp [srt4Th3, hR]
      have hth2 : srt4Th2 f B = 5 := by simp [srt4Th2, hR]
      have hth1 : srt4Th1 f B = 1 := by simp [srt4Th1]
      have hth0 : srt4Th0 f B = -2 := by simp [srt4Th0]
      have hthN1 : srt4ThNeg1 f B = -6 := by simp [srt4ThNeg1, hR]
      have hthN2 : srt4ThNeg2 f B = -9 := by simp [srt4ThNeg2, hR]
      have hreg0I : 5 * ((FDivV7.u f : Nat) : Int) ≤ 2 * (B : Int) := by
        have hn : 5 * FDivV7.u f ≤ 2 * B := by omega
        exact_mod_cast hn
      have hreg1I : 3 * ((FDivV7.u f : Nat) : Int) ≤ (B : Int) := by
        have hn : 3 * FDivV7.u f ≤ B := by omega
        exact_mod_cast hn
      by_cases hc0 : (8 : Int) ≤ h
      · have hd : srt4PdDigit f B h = 3 := by
          unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0]
        rw [hd]
        have hL : (8 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc0 hWnonneg
        omega
      ·
        by_cases hc1 : (5 : Int) ≤ h
        · have hd : srt4PdDigit f B h = 2 := by
            unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1]
          rw [hd]
          have hL : (5 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc1 hWnonneg
          have hUle : h ≤ (7 : Int) := by omega
          have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (7 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
          omega
        ·
          by_cases hc2 : (1 : Int) ≤ h
          · have hd : srt4PdDigit f B h = 1 := by
              unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2]
            rw [hd]
            have hL : (1 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc2 hWnonneg
            have hUle : h ≤ (4 : Int) := by omega
            have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (4 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
            omega
          ·
            by_cases hc3 : (-2 : Int) ≤ h
            · have hd : srt4PdDigit f B h = 0 := by
                unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3]
              rw [hd]
              have hL : (-2 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc3 hWnonneg
              have hUle : h ≤ (0 : Int) := by omega
              have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (0 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
              omega
            ·
              by_cases hc4 : (-6 : Int) ≤ h
              · have hd : srt4PdDigit f B h = -1 := by
                  unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3, hc4]
                rw [hd]
                have hL : (-6 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc4 hWnonneg
                have hUle : h ≤ (-3 : Int) := by omega
                have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (-3 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
                omega
              ·
                by_cases hc5 : (-9 : Int) ≤ h
                · have hd : srt4PdDigit f B h = -2 := by
                    unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3, hc4, hc5]
                  rw [hd]
                  have hL : (-9 : Int) * ((FDivV7.u f : Nat) : Int) ≤ h * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hc5 hWnonneg
                  have hUle : h ≤ (-7 : Int) := by omega
                  have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (-7 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
                  omega
                ·
                  have hd : srt4PdDigit f B h = -3 := by
                    unfold srt4PdDigit; simp [hth3, hth2, hth1, hth0, hthN1, hthN2, hc0, hc1, hc2, hc3, hc4, hc5]
                  rw [hd]
                  have hUle : h ≤ (-10 : Int) := by omega
                  have hU : h * ((FDivV7.u f : Nat) : Int) ≤ (-10 : Int) * ((FDivV7.u f : Nat) : Int) := Int.mul_le_mul_of_nonneg_right hUle hWnonneg
                  omega

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem srt4Estimate_interval (f : Format) (hf : f.Valid)
    (B sum carry : Nat) (r k : Int)
    (hsum : sum < 2 ^ FDivV7.csaWidth f)
    (hcarry : carry < 2 ^ (FDivV7.csaWidth f - 1))
    (hrep : (sum : Int) + 2 * (carry : Int)
      = r + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int))
    (hrlo : -((B : Nat) : Int) ≤ r) (hrhi : r < (B : Int))
    (hB4 : B < 4 * FDivV7.u f) :
    let U := FDivV7.u f
    let h := srt4Estimate f sum carry
    h * (U : Int) ≤ 4 * r ∧ 4 * r < (h + 2) * (U : Int) := by
  intro U h
  have hm : 1 ≤ f.mBits := hf.2
  have hUposNat : 0 < U := by dsimp [U, FDivV7.u]; exact Nat.two_pow_pos _
  have hUpos : (0 : Int) < (U : Int) := by exact_mod_cast hUposNat
  have hM : (2 ^ FDivV7.csaWidth f : Nat) = 16 * U := by
    dsimp [U]; exact FDivV7.csaWidth_pow f hf
  have hcarryPow : 2 ^ (FDivV7.csaWidth f - 1) = 8 * U := by
    have h1 := FDivV7.two_pow_csaWidth f
    have h2 := hM
    omega
  let A := 4 * sum / U
  let C := 8 * carry / U
  have hA_lt : A < 64 := by
    dsimp [A]
    rw [Nat.div_lt_iff_lt_mul hUposNat]
    have : 4 * sum < 64 * U := by
      have := hsum; rw [hM] at this; omega
    omega
  have hC_lt : C < 64 := by
    dsimp [C]
    rw [Nat.div_lt_iff_lt_mul hUposNat]
    have : 8 * carry < 64 * U := by
      have := hcarry; rw [hcarryPow] at this; omega
    omega
  have hAlo : A * U ≤ 4 * sum := by
    have h := Nat.div_add_mod (4 * sum) U
    dsimp [A]
    rw [Nat.mul_comm (4 * sum / U) U]
    omega
  have hAhi : 4 * sum < (A + 1) * U := by
    have h := Nat.div_add_mod (4 * sum) U
    have hmod : 4 * sum % U < U := Nat.mod_lt _ hUposNat
    dsimp [A]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (4 * sum / U) U]
    omega
  have hClo : C * U ≤ 8 * carry := by
    have h := Nat.div_add_mod (8 * carry) U
    dsimp [C]
    rw [Nat.mul_comm (8 * carry / U) U]
    omega
  have hChi : 8 * carry < (C + 1) * U := by
    have h := Nat.div_add_mod (8 * carry) U
    have hmod : 8 * carry % U < U := Nat.mod_lt _ hUposNat
    dsimp [C]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (8 * carry / U) U]
    omega
  have hlowNat : (A + C) * U ≤ 4 * sum + 8 * carry := by
    rw [Nat.add_mul]; omega
  have hAhi' : 4 * sum < A * U + U := by
    simpa [Nat.add_mul, Nat.one_mul] using hAhi
  have hChi' : 8 * carry < C * U + U := by
    simpa [Nat.add_mul, Nat.one_mul] using hChi
  have hhiNat : 4 * sum + 8 * carry < (A + C + 2) * U := by
    have hEq : (A * U + U) + (C * U + U) = (A + C + 2) * U := by
      rw [show (A + C + 2) * U = (A + C) * U + 2 * U by rw [Nat.add_mul]]
      rw [Nat.add_mul, Nat.two_mul]
      omega
    calc
      4 * sum + 8 * carry < (A * U + U) + (C * U + U) := by omega
      _ = (A + C + 2) * U := hEq
  let Q : Int := (A : Int) + (C : Int) - 64 * k
  have hrep4 : ((4 * sum + 8 * carry : Nat) : Int)
      = 4 * r + 64 * (k * (U : Int)) := by
    have h4 := congrArg (fun x : Int => 4 * x) hrep
    have hcast : ((4 * sum + 8 * carry : Nat) : Int)
        = 4 * ((sum : Int) + 2 * (carry : Int)) := by
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
      norm_cast
      omega
    rw [hcast, h4, hM, Int.natCast_mul]
    have h16 : ((16 : Nat) : Int) = 16 := rfl
    rw [h16]
    have hk16 : k * (16 * (U : Int)) = 16 * (k * (U : Int)) := by ac_rfl
    rw [hk16]
    rw [Int.mul_add]
    congr 1
    rw [show (4 : Int) * (16 * (k * (U : Int))) = 64 * (k * (U : Int)) by
      rw [← Int.mul_assoc 4 16 (k * (U : Int))]
      change (64 : Int) * (k * (U : Int)) = 64 * (k * (U : Int))
      rfl]
  have hQmul : Q * (U : Int)
      = ((A : Int) + (C : Int)) * (U : Int) - 64 * (k * (U : Int)) := by
    dsimp [Q]
    rw [Int.sub_mul]
    ac_rfl
  have hQlow : Q * (U : Int) ≤ 4 * r := by
    have hcast : ((A + C) * U : Nat) ≤ ((4 * sum + 8 * carry : Nat) : Int) := by
      exact_mod_cast hlowNat
    have hlhs : (((A + C) * U : Nat) : Int)
        = ((A : Int) + (C : Int)) * (U : Int) := by
      rw [Int.natCast_mul, Int.natCast_add]
    rw [hlhs, hrep4] at hcast
    omega
  have hQhi : 4 * r < (Q + 2) * (U : Int) := by
    have hcast : ((4 * sum + 8 * carry : Nat) : Int)
        < ((A + C + 2) * U : Nat) := by
      exact_mod_cast hhiNat
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    have hlhs : (((A + C + 2) * U : Nat) : Int)
        = ((A : Int) + (C : Int) + 2) * (U : Int) := by
      rw [Int.natCast_mul, Int.natCast_add, Int.natCast_add, h2]
    rw [hrep4, hlhs] at hcast
    have hQ2 : ((A : Int) + (C : Int) + 2) * (U : Int)
        = Q * (U : Int) + 2 * (U : Int) + 64 * (k * (U : Int)) := by
      dsimp [Q]
      rw [Int.sub_mul]
      rw [Int.add_mul]
      rw [Int.add_mul]
      rw [Int.mul_assoc 64 k (U : Int)]
      omega
    rw [hQ2] at hcast
    rw [Int.add_mul]
    omega
  have hQhiExp : 4 * r < Q * (U : Int) + 2 * (U : Int) := by
    simpa [Int.add_mul] using hQhi
  have hQle : Q ≤ 15 := by
    have hlt : Q * (U : Int) < 16 * (U : Int) := by
      have hB4I : (B : Int) < 4 * (U : Int) := by exact_mod_cast hB4
      omega
    have := Int.lt_of_mul_lt_mul_right (a := (U : Int)) hlt (by omega : (0 : Int) ≤ (U : Int))
    omega
  have hQge : -17 ≤ Q := by
    have hlt : (-18 : Int) * (U : Int) < Q * (U : Int) := by
      have hB4I : (B : Int) < 4 * (U : Int) := by exact_mod_cast hB4
      omega
    have := Int.lt_of_mul_lt_mul_right (a := (U : Int)) hlt (by omega : (0 : Int) ≤ (U : Int))
    omega
  have hAC : ((A + C : Nat) : Int) = Q + 64 * k := by
    dsimp [Q]
    omega
  have hbmod : Int.bmod ((A + C : Nat) : Int) 64 = Q := by
    rw [hAC]
    rw [show Q + 64 * k = Q + k * (64 : Int) by ac_rfl]
    change (Q + k * ((64 : Nat) : Int)).bmod 64 = Q
    rw [Int.add_mul_bmod_self_right]
    apply Int.bmod_eq_of_le
    · omega
    · omega
  have hh : srt4Estimate f sum carry = Q := by
    dsimp [srt4Estimate, A, C]
    exact hbmod
  have hh' : h = Q := hh
  rw [hh']
  exact ⟨hQlow, hQhi⟩

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem two_pow_csaWidth_eight (f : Format) :
    2 ^ FDivV7.csaWidth f = 8 * 2 ^ (FDivV7.csaWidth f - 3) := by
  let W := FDivV7.csaWidth f
  change 2 ^ W = 8 * 2 ^ (W - 3)
  have hW : 3 ≤ W := by dsimp [W, FDivV7.csaWidth]; omega
  have h := Nat.pow_succ 2 (W - 3)
  have h1 : (W - 3).succ = W - 2 := by omega
  rw [h1] at h
  have h2 := Nat.pow_succ 2 (W - 2)
  have h2' : (W - 2).succ = W - 1 := by omega
  rw [h2'] at h2
  have h3 := Nat.pow_succ 2 (W - 1)
  have h3' : (W - 1).succ = W := by omega
  rw [h3'] at h3
  calc
    2 ^ W = 2 ^ (W - 1) * 2 := by rw [← h3]
    _ = (2 ^ (W - 2) * 2) * 2 := by rw [← h2]
    _ = (2 ^ (W - 3) * 2) * 2 * 2 := by rw [← h]
    _ = 8 * 2 ^ (W - 3) := by omega

theorem srt4SumShift_eq (f : Format) (S : Nat) :
    4 * S = 4 * (S % 2 ^ (FDivV7.csaWidth f - 2))
      + (S / 2 ^ (FDivV7.csaWidth f - 2)) * 2 ^ FDivV7.csaWidth f := by
  let W := FDivV7.csaWidth f
  have hW : 2 ≤ W := by dsimp [W, FDivV7.csaWidth]; omega
  have hpow : 2 ^ W = 4 * 2 ^ (W - 2) := by
    have h := Nat.pow_succ 2 (W - 2)
    have h1 : (W - 2).succ = W - 1 := by omega
    rw [h1] at h
    have h2 := Nat.pow_succ 2 (W - 1)
    have h2' : (W - 1).succ = W := by omega
    rw [h2'] at h2
    calc
      2 ^ W = 2 ^ (W - 1) * 2 := by rw [← h2]
      _ = (2 ^ (W - 2) * 2) * 2 := by rw [← h]
      _ = 4 * 2 ^ (W - 2) := by omega
  have h := Nat.div_add_mod S (2 ^ (W - 2))
  rw [show 2 ^ FDivV7.csaWidth f = 2 ^ W from rfl, hpow]
  calc
    4 * S = 4 * (2 ^ (W - 2) * (S / 2 ^ (W - 2)) + S % 2 ^ (W - 2)) := by rw [h]
    _ = 4 * (S % 2 ^ (W - 2))
        + (S / 2 ^ (W - 2)) * (4 * 2 ^ (W - 2)) := by
      rw [Nat.mul_add]; ac_rfl

theorem srt4CarryShift_eq (f : Format) (C : Nat) :
    8 * C = 8 * (C % 2 ^ (FDivV7.csaWidth f - 3))
      + (C / 2 ^ (FDivV7.csaWidth f - 3)) * 2 ^ FDivV7.csaWidth f := by
  let W := FDivV7.csaWidth f
  have hW : 3 ≤ W := by dsimp [W, FDivV7.csaWidth]; omega
  have h := Nat.div_add_mod C (2 ^ (W - 3))
  rw [show 2 ^ FDivV7.csaWidth f = 2 ^ W from rfl, two_pow_csaWidth_eight f]
  calc
    8 * C = 8 * (2 ^ (W - 3) * (C / 2 ^ (W - 3)) + C % 2 ^ (W - 3)) := by rw [h]
    _ = 8 * (C % 2 ^ (W - 3))
        + (C / 2 ^ (W - 3)) * (8 * 2 ^ (W - 3)) := by
      rw [Nat.mul_add]; ac_rfl

end FDivMultiCycleV3

namespace FDivMultiCycleV3

set_option linter.unusedSimpArgs false

theorem srt4Update_bounds (f : Format) (_hf : f.Valid) (B S C : Nat) (d : Int)
    (hB3 : 3 * B < 2 ^ FDivV7.csaWidth f)
    (_hS : S < 2 ^ FDivV7.csaWidth f)
    (_hC : C < 2 ^ (FDivV7.csaWidth f - 1))
    (_hd : -3 ≤ d ∧ d ≤ 3) :
    (srt4Update f B S C d).1 < 2 ^ FDivV7.csaWidth f ∧
      (srt4Update f B S C d).2 < 2 ^ (FDivV7.csaWidth f - 1) := by
  let W := FDivV7.csaWidth f
  let M := 2 ^ W
  have hB3M : 3 * B < M := by simpa [M, W] using hB3
  let s := 4 * (S % 2 ^ (W - 2))
  let c := 8 * (C % 2 ^ (W - 3))
  let aNat := if d = 3 then s + 1 else if d = 2 then s + 1
    else if d = 1 then s + 1 else s
  let bNat := if d = 3 then M - 1 - 3 * B else if d = 2 then M - 1 - 2 * B
    else if d = 1 then M - 1 - B else if d = 0 then 0
    else if d = -1 then B else if d = -2 then 2 * B else 3 * B
  let S' := FDivV7.csaSum aNat c bNat
  let Cfull := FDivV7.csaCarry aNat c bNat
  let C' := Cfull % 2 ^ (W - 1)
  have hMpos : 0 < M := by dsimp [M]; exact Nat.two_pow_pos _
  have hs_le : s + 4 ≤ M := by
    dsimp [s, M, W]
    have hmod : S % 2 ^ (FDivV7.csaWidth f - 2)
        < 2 ^ (FDivV7.csaWidth f - 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [FDivV7.two_pow_csaWidth_four f]
    omega
  have hc_le : c + 8 ≤ M := by
    dsimp [c, M, W]
    have hmod : C % 2 ^ (FDivV7.csaWidth f - 3)
        < 2 ^ (FDivV7.csaWidth f - 3) := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [two_pow_csaWidth_eight f]
    omega
  have ha_le : aNat ≤ s + 1 := by
    dsimp [aNat]
    by_cases h3 : d = 3
    · simp [h3]
    · by_cases h2 : d = 2
      · simp [h3, h2]
      · by_cases h1 : d = 1
        · simp [h3, h2, h1]
        · simp [h3, h2, h1]
  have hb_lt : bNat < M := by
    dsimp [bNat]
    by_cases h3 : d = 3
    · simp [h3]; omega
    · by_cases h2 : d = 2
      · simp [h3, h2]; omega
      · by_cases h1 : d = 1
        · simp [h3, h2, h1]; omega
        · by_cases h0 : d = 0
          · simp [h3, h2, h1, h0]; omega
          · by_cases hN1 : d = -1
            · simp [h3, h2, h1, h0, hN1]; omega
            · by_cases hN2 : d = -2
              · simp [h3, h2, h1, h0, hN1, hN2]; omega
              · simp [h3, h2, h1, h0, hN1, hN2]; omega
  have ha_lt : aNat < M := by omega
  have hc_lt : c < M := by omega
  have hS'lt : S' < M := by
    dsimp [S']
    exact FDivV7.csaSum_lt aNat c bNat W ha_lt hc_lt hb_lt
  have hC'lt : C' < 2 ^ (W - 1) := by
    dsimp [C']
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hout : srt4Update f B S C d = (S', C') := by
    dsimp [srt4Update, S', C', aNat, bNat, s, c, W, M]
  rw [hout]
  exact ⟨hS'lt, hC'lt⟩

end FDivMultiCycleV3

namespace FDivMultiCycleV3

set_option linter.unusedSimpArgs false

theorem srt4Update_offset (f : Format) (_hf : f.Valid) (B S _C : Nat) (d : Int)
    (hB3 : 3 * B < 2 ^ FDivV7.csaWidth f)
    (hd : -3 ≤ d ∧ d ≤ 3) :
    let W := FDivV7.csaWidth f
    let M := 2 ^ W
    let s := 4 * (S % 2 ^ (W - 2))
    let a := if d = 3 then s + 1 else if d = 2 then s + 1
      else if d = 1 then s + 1 else s
    let b := if d = 3 then M - 1 - 3 * B else if d = 2 then M - 1 - 2 * B
      else if d = 1 then M - 1 - B
      else if d = 0 then 0
      else if d = -1 then B
      else if d = -2 then 2 * B
      else 3 * B
    let qbit : Nat := if d = 3 then 1 else if d = 2 then 1
      else if d = 1 then 1 else 0
    (a : Int) + (b : Int) = (s : Int) - d * (B : Int) + (qbit : Int) * (M : Int) := by
  intro W M s a b qbit
  have hMpos : 0 < M := by dsimp [M]; exact Nat.two_pow_pos _
  have hB3M : 3 * B < M := by simpa [M, W] using hB3
  have hcast3 : ((M - 1 - 3 * B : Nat) : Int) = (M : Int) - 1 - 3 * (B : Int) := by
    have hle : 3 * B ≤ M - 1 := by omega
    rw [Int.ofNat_sub hle]
    have hM : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by
      have hMpos1 : 1 ≤ M := by omega
      rw [Int.ofNat_sub hMpos1]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [h1]
    rw [hM, Int.natCast_mul]
    omega
  have hcast2 : ((M - 1 - 2 * B : Nat) : Int) = (M : Int) - 1 - 2 * (B : Int) := by
    have hle : 2 * B ≤ M - 1 := by omega
    rw [Int.ofNat_sub hle]
    have hM : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by
      have hMpos1 : 1 ≤ M := by omega
      rw [Int.ofNat_sub hMpos1]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [h1]
    rw [hM, Int.natCast_mul]
    omega
  have hcast1 : ((M - 1 - B : Nat) : Int) = (M : Int) - 1 - (B : Int) := by
    have hle : B ≤ M - 1 := by omega
    rw [Int.ofNat_sub hle]
    have hM : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by
      have hMpos1 : 1 ≤ M := by omega
      rw [Int.ofNat_sub hMpos1]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [h1]
    rw [hM]
  by_cases h3 : d = 3
  · simp [a, b, qbit, h3, hcast3]
    omega
  · by_cases h2 : d = 2
    · simp [a, b, qbit, h3, h2, hcast2]
      omega
    · by_cases h1 : d = 1
      · simp [a, b, qbit, h3, h2, h1, hcast1]
        omega
      · by_cases h0 : d = 0
        · simp [a, b, qbit, h3, h2, h1, h0]
        · by_cases hN1 : d = -1
          · simp [a, b, qbit, h3, h2, h1, h0, hN1]
          · by_cases hN2 : d = -2
            · have hdm2 : d = -2 := hN2
              simp [a, b, qbit, hdm2]
              omega
            · have hdm3 : d = -3 := by omega
              simp [a, b, qbit, hdm3]
              omega

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem srt4Update_rep (f : Format) (hf : f.Valid) (B S C : Nat) (d : Int)
    (hB3 : 3 * B < 2 ^ FDivV7.csaWidth f)
    (hd : -3 ≤ d ∧ d ≤ 3)
    (r k : Int)
    (hrep : (S : Int) + 2 * (C : Int)
      = r + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) :
    ∃ k' : Int, ((srt4Update f B S C d).1 : Int)
      + 2 * ((srt4Update f B S C d).2 : Int)
      = (4 * r - d * (B : Int))
        + k' * ((2 ^ FDivV7.csaWidth f : Nat) : Int) := by
  let W := FDivV7.csaWidth f
  let M := 2 ^ W
  let s := 4 * (S % 2 ^ (W - 2))
  let c := 8 * (C % 2 ^ (W - 3))
  let tS := S / 2 ^ (W - 2)
  let tC := C / 2 ^ (W - 3)
  let a := if d = 3 then s + 1 else if d = 2 then s + 1
    else if d = 1 then s + 1 else s
  let b := if d = 3 then M - 1 - 3 * B else if d = 2 then M - 1 - 2 * B
    else if d = 1 then M - 1 - B else if d = 0 then 0
    else if d = -1 then B else if d = -2 then 2 * B else 3 * B
  let qbit := if d = 3 then 1 else if d = 2 then 1
    else if d = 1 then 1 else 0
  let S' := FDivV7.csaSum a c b
  let Cfull := FDivV7.csaCarry a c b
  let C' := Cfull % 2 ^ (W - 1)
  let tF := Cfull / 2 ^ (W - 1)
  have hW1 : 1 ≤ W := by dsimp [W, FDivV7.csaWidth]; have := hf.2; omega
  have hSm : (4 * S : Int) = (s : Int) + (tS : Int) * (M : Int) := by
    have h := srt4SumShift_eq f S
    simpa [W, M, s, tS] using congrArg (fun x : Nat => (x : Int)) h
  have hCm : (8 * C : Int) = (c : Int) + (tC : Int) * (M : Int) := by
    have h := srt4CarryShift_eq f C
    simpa [W, M, c, tC] using congrArg (fun x : Nat => (x : Int)) h
  have hoff : (a : Int) + (b : Int)
      = (s : Int) - d * (B : Int) + (qbit : Int) * (M : Int) := by
    have h := srt4Update_offset f hf B S C d hB3 hd
    simpa [W, M, s, a, b, qbit] using h
  have hrep4 : 4 * (S : Int) + 8 * (C : Int)
      = 4 * r + 4 * (k * (M : Int)) := by
    have h4 := congrArg (fun x : Int => 4 * x) hrep
    have hL : 4 * (S : Int) + 8 * (C : Int) = 4 * ((S : Int) + 2 * (C : Int)) := by omega
    rw [hL, h4, Int.mul_add]
  have hbase : (a : Int) + (c : Int) + (b : Int)
      = 4 * r - d * (B : Int) + 4 * (k * (M : Int))
        + (qbit : Int) * (M : Int) - (tS : Int) * (M : Int)
        - (tC : Int) * (M : Int) := by
    omega
  have htr := FDivV7.csa_trunc a c b W hW1
  have htrI : (S' : Int) + 2 * (C' : Int) + (tF : Int) * (M : Int)
      = (a : Int) + (c : Int) + (b : Int) := by
    have := congrArg (fun x : Nat => (x : Int)) htr
    simpa [S', C', Cfull, tF, M, W, Int.natCast_add, Int.natCast_mul] using this
  have hout : srt4Update f B S C d = (S', C') := by
    dsimp [srt4Update, S', C', a, b, s, c, W, M]
  refine ⟨4 * k + (qbit : Int) - (tS : Int) - (tC : Int) - (tF : Int), ?_⟩
  rw [hout]
  have hnew : (S' : Int) + 2 * (C' : Int)
      = (a : Int) + (c : Int) + (b : Int) - (tF : Int) * (M : Int) := by omega
  rw [hnew, hbase]
  have hkexp : (4 * k + (qbit : Int) - (tS : Int) - (tC : Int) - (tF : Int)) * (M : Int)
      = 4 * (k * (M : Int)) + (qbit : Int) * (M : Int) - (tS : Int) * (M : Int)
        - (tC : Int) * (M : Int) - (tF : Int) * (M : Int) := by
    simp only [Int.add_mul, Int.sub_mul]
    ac_rfl
  rw [hkexp]
  omega

end FDivMultiCycleV3

namespace FDivMultiCycleV3

set_option linter.unusedSimpArgs false

theorem srt4Bits_value (d : Int) (hd : -3 ≤ d ∧ d ≤ 3) :
    let pb := srt4PosBits d
    let nb := srt4NegBits d
    2 * (((pb.1 : Nat) : Int) - ((nb.1 : Nat) : Int))
      + (((pb.2 : Nat) : Int) - ((nb.2 : Nat) : Int)) = d := by
  intro pb nb
  dsimp [pb, nb]
  by_cases h3 : d = 3
  · simp [srt4PosBits, srt4NegBits, h3]
  · by_cases h2 : d = 2
    · simp [srt4PosBits, srt4NegBits, h3, h2]
    · by_cases h1 : d = 1
      · simp [srt4PosBits, srt4NegBits, h3, h2, h1]
      · by_cases h0 : d = 0
        · simp [srt4PosBits, srt4NegBits, h3, h2, h1, h0]
        · by_cases hN1 : d = -1
          · simp [srt4PosBits, srt4NegBits, h3, h2, h1, h0, hN1]
          · by_cases hN2 : d = -2
            · simp [srt4PosBits, srt4NegBits, h3, h2, h1, h0, hN1, hN2]
            · have hdm3 : d = -3 := by omega
              simp [srt4PosBits, srt4NegBits, hdm3]

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem srt4PdDigit_mem (f : Format) (B : Nat) (h : Int) :
    -3 ≤ srt4PdDigit f B h ∧ srt4PdDigit f B h ≤ 3 := by
  unfold srt4PdDigit
  by_cases h3 : srt4Th3 f B ≤ h
  · simp [h3]
  · by_cases h2 : srt4Th2 f B ≤ h
    · simp [h3, h2]
    · by_cases h1 : srt4Th1 f B ≤ h
      · simp [h3, h2, h1]
      · by_cases h0 : srt4Th0 f B ≤ h
        · simp [h3, h2, h1, h0]
        · by_cases hN1 : srt4ThNeg1 f B ≤ h
          · simp [h3, h2, h1, h0, hN1]
          · by_cases hN2 : srt4ThNeg2 f B ≤ h
            · simp [h3, h2, h1, h0, hN1, hN2]
            · simp [h3, h2, h1, h0, hN1, hN2]

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem srt4HwStep_spec (f : Format) (hf : f.Valid)
    (B S C pos neg : Nat) (r k : Int)
    (hB2 : 2 * FDivV7.u f ≤ B)
    (hB4 : B < 4 * FDivV7.u f)
    (hB3 : 3 * B < 2 ^ FDivV7.csaWidth f)
    (hS : S < 2 ^ FDivV7.csaWidth f)
    (hC : C < 2 ^ (FDivV7.csaWidth f - 1))
    (hrep : (S : Int) + 2 * (C : Int)
      = r + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int))
    (hrlo : -((B : Nat) : Int) ≤ r) (hrhi : r < (B : Int)) :
    let d := srt4PdDigit f B (srt4Estimate f S C)
    let out := srt4HwStep f B S C pos neg
    out.1 < 2 ^ FDivV7.csaWidth f ∧
      out.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
      -((B : Nat) : Int) ≤ 4 * r - d * (B : Int) ∧
      4 * r - d * (B : Int) < (B : Int) ∧
      (∃ k' : Int, (out.1 : Int) + 2 * (out.2.1 : Int)
        = (4 * r - d * (B : Int))
          + k' * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) ∧
      ((out.2.2.1 : Int) - (out.2.2.2 : Int))
        = 4 * ((pos : Int) - (neg : Int)) + d := by
  intro d out
  have hdmem := srt4PdDigit_mem f B (srt4Estimate f S C)
  have hd : -3 ≤ d ∧ d ≤ 3 := by simpa [d] using hdmem
  have hest := srt4Estimate_interval f hf B S C r k hS hC hrep hrlo hrhi hB4
  have hlo : (srt4Estimate f S C) * ((FDivV7.u f : Nat) : Int) ≤ 4 * r := by simpa using hest.1
  have hhi : 4 * r < (srt4Estimate f S C + 2) * ((FDivV7.u f : Nat) : Int) := by simpa using hest.2
  have hpd := srt4_pd_legal_of_interval f hf B (srt4Estimate f S C) r hB2 hB4 hrlo hrhi hlo hhi
  have hpd' : -((B : Nat) : Int) ≤ 4 * r - d * (B : Int) ∧
      4 * r - d * (B : Int) < (B : Int) := by simpa [d] using hpd
  have hbounds := srt4Update_bounds f hf B S C d hB3 hS hC hd
  have hrepd := srt4Update_rep f hf B S C d hB3 hd r k hrep
  have hbits := srt4Bits_value d hd
  have hout : out = ((srt4Update f B S C d).1, (srt4Update f B S C d).2,
      (4 * pos + 2 * (srt4PosBits d).1 + (srt4PosBits d).2),
      (4 * neg + 2 * (srt4NegBits d).1 + (srt4NegBits d).2)) := by
    dsimp [out, FDivMultiCycleV3.srt4HwStep, d]
  refine ⟨?_, ?_, hpd'.1, hpd'.2, ?_, ?_⟩
  · rw [hout]; exact hbounds.1
  · rw [hout]; exact hbounds.2
  · rw [hout]
    obtain ⟨k', hk'⟩ := hrepd
    exact ⟨k', hk'⟩
  · rw [hout]
    simp only [srt4PosBits, srt4NegBits] at hbits ⊢
    omega

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem srt4Accum_step (P B r S S1 d r1 : Int)
    (hP : P = S * B + r) (hpos : S1 = 4 * S + d)
    (hr1 : r1 = 4 * r - d * B) :
    4 * P = S1 * B + r1 := by
  rw [hP, hpos, hr1, Int.mul_add, Int.add_mul]
  rw [← Int.mul_assoc 4 S B]
  omega

theorem srt4HwLoop_spec (f : Format) (hf : f.Valid) (B : Nat)
    (hB3 : 3 * B < 2 ^ FDivV7.csaWidth f)
    (hB2 : 2 * FDivV7.u f ≤ B)
    (hB4 : B < 4 * FDivV7.u f) :
    ∀ (n : Nat) (S C pos neg : Nat) (P r k : Int),
    S < 2 ^ FDivV7.csaWidth f →
    C < 2 ^ (FDivV7.csaWidth f - 1) →
    (S : Int) + 2 * (C : Int)
      = r + k * ((2 ^ FDivV7.csaWidth f : Nat) : Int) →
    -((B : Nat) : Int) ≤ r → r < (B : Int) →
    P = ((pos : Int) - (neg : Int)) * (B : Int) + r →
    1 ≤ (pos : Int) - (neg : Int) →
    let out := srt4HwLoop f B n (S, C, pos, neg)
    out.1 < 2 ^ FDivV7.csaWidth f ∧
      out.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
      ∃ r' k' : Int,
        -((B : Nat) : Int) ≤ r' ∧ r' < (B : Int) ∧
        (out.1 : Int) + 2 * (out.2.1 : Int)
          = r' + k' * ((2 ^ FDivV7.csaWidth f : Nat) : Int) ∧
        1 ≤ (out.2.2.1 : Int) - (out.2.2.2 : Int) ∧
        P * ((4 ^ n : Nat) : Int)
          = ((out.2.2.1 : Int) - (out.2.2.2 : Int)) * (B : Int) + r' := by
  intro n
  induction n with
  | zero =>
      intro S C pos neg P r k hS hC hrep hrlo hrhi hP hSacc
      refine ⟨hS, hC, r, k, hrlo, hrhi, hrep, hSacc, ?_⟩
      simpa [srt4HwLoop] using hP
  | succ n ih =>
      intro S C pos neg P r k hS hC hrep hrlo hrhi hP hSacc
      let d := srt4PdDigit f B (srt4Estimate f S C)
      let st1 := srt4HwStep f B S C pos neg
      let r1 := 4 * r - d * (B : Int)
      have hstep := srt4HwStep_spec f hf B S C pos neg r k hB2 hB4 hB3
        hS hC hrep hrlo hrhi
      have hspec : st1.1 < 2 ^ FDivV7.csaWidth f ∧
          st1.2.1 < 2 ^ (FDivV7.csaWidth f - 1) ∧
          -((B : Nat) : Int) ≤ r1 ∧ r1 < (B : Int) ∧
          (∃ k' : Int, (st1.1 : Int) + 2 * (st1.2.1 : Int)
            = r1 + k' * ((2 ^ FDivV7.csaWidth f : Nat) : Int)) ∧
          ((st1.2.2.1 : Int) - (st1.2.2.2 : Int))
            = 4 * ((pos : Int) - (neg : Int)) + d := by
        simpa [st1, r1, d] using hstep
      obtain ⟨hS1, hC1, hr1lo, hr1hi, hrep1, hpos1⟩ := hspec
      obtain ⟨k1, hrep1'⟩ := hrep1
      have hdmem := srt4PdDigit_mem f B (srt4Estimate f S C)
      have hd : -3 ≤ d ∧ d ≤ 3 := by simpa [d] using hdmem
      have hSacc1 : 1 ≤ (st1.2.2.1 : Int) - (st1.2.2.2 : Int) := by
        rw [hpos1]
        omega
      have hP1 : 4 * P = ((st1.2.2.1 : Int) - (st1.2.2.2 : Int)) * (B : Int) + r1 := by
        exact srt4Accum_step P (B : Int) r ((pos : Int) - (neg : Int))
          ((st1.2.2.1 : Int) - (st1.2.2.2 : Int)) d r1 hP hpos1 rfl
      have hIH := ih st1.1 st1.2.1 st1.2.2.1 st1.2.2.2 (4 * P) r1 k1
        hS1 hC1 hrep1' hr1lo hr1hi hP1 hSacc1
      simpa [srt4HwLoop, st1, Nat.pow_succ, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using hIH

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem totalDigits_le_generatedDigits (f : Format) :
    totalDigits f ≤ generatedDigits f := by
  unfold generatedDigits bitsPerCycle iterCycles
  let N := totalDigits f
  have h := Nat.div_add_mod (N + 1) 2
  have hmod := Nat.mod_lt (N + 1) (by omega : 0 < 2)
  dsimp [N] at h hmod
  omega

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem finalize_stateFromExtended_eq_v6_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (q : Nat) (rem : Bool) (rm : RoundingMode) (tm : TininessMode)
    (hq : q = FDivV3.manActual f a * 2 ^ (generatedDigits f)
      / FDivV3.manActual f b)
    (hrem : rem = decide (FDivV3.manActual f a * 2 ^ (generatedDigits f)
      % FDivV3.manActual f b ≠ 0)) :
    FDivMultiCycleV1.finalize f a b rm tm
      (FDivMultiCycleV1.stateFromExtended f q (generatedDigits f) rem)
      = FDivV6 f a b rm tm := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let N := totalDigits f
  let Ngen := generatedDigits f
  let d := extraDigits f
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hle := totalDigits_le_generatedDigits f
  have hNgen : Ngen = N + d := by
    dsimp [Ngen, N, d, extraDigits]
    omega
  let q0 := A * 2 ^ N / B
  let r0 := A * 2 ^ N % B
  let h := r0 * 2 ^ d / B
  let R := r0 * 2 ^ d % B
  have hX := Nat.div_add_mod (A * 2 ^ N) B
  have hY : A * 2 ^ Ngen = B * (q0 * 2 ^ d) + r0 * 2 ^ d := by
    have hpow : 2 ^ Ngen = 2 ^ N * 2 ^ d := by
      rw [hNgen, Nat.pow_add]
    calc
      A * 2 ^ Ngen = A * (2 ^ N * 2 ^ d) := by rw [hpow]
      _ = (A * 2 ^ N) * 2 ^ d := by ac_rfl
      _ = (B * q0 + r0) * 2 ^ d := by rw [hX]
      _ = B * (q0 * 2 ^ d) + r0 * 2 ^ d := by
        rw [Nat.add_mul]
        ac_rfl
  have hqEq : q = q0 * 2 ^ d + h := by
    have hY' : A * 2 ^ Ngen = r0 * 2 ^ d + B * (q0 * 2 ^ d) := by
      rw [hY]; ac_rfl
    rw [hq]
    dsimp [q0, r0, h, A]
    rw [hY', Nat.add_mul_div_left _ _ hBpos]
    ac_rfl
  have hRrem : A * 2 ^ Ngen % B = R := by
    have hY' : A * 2 ^ Ngen = r0 * 2 ^ d + B * (q0 * 2 ^ d) := by
      rw [hY]; ac_rfl
    rw [hY', Nat.add_mul_mod_self_left]
  have hh_lt : h < 2 ^ d := by
    dsimp [h]
    rw [Nat.div_lt_iff_lt_mul hBpos]
    have hr0 : r0 < B := Nat.mod_lt _ hBpos
    have hm : r0 * 2 ^ d < B * 2 ^ d :=
      Nat.mul_lt_mul_of_pos_right hr0 (Nat.two_pow_pos d)
    simpa [Nat.mul_comm] using hm
  have hdecomp : r0 * 2 ^ d = h * B + R := by
    dsimp [h, R]
    have := Nat.div_add_mod (r0 * 2 ^ d) B
    rw [Nat.mul_comm B] at this
    exact this.symm
  have hshift := FDivMultiCycleV1.stateFromExtended_shift f q0 h r0 R d B
    hBpos hh_lt hdecomp
  have hrem' : rem = decide (R ≠ 0) := by
    rw [hrem, hRrem]
  have hNgen_eq : Ngen = f.mBits + 2 + d := by
    dsimp [Ngen, N, totalDigits] at hNgen ⊢
    omega
  have hNgen_eq' : generatedDigits f = f.mBits + 2 + d := by
    simpa [Ngen] using hNgen_eq
  -- rewrite the left state using hqEq/hNgen_eq'/hrem'
  rw [hqEq, hNgen_eq', hrem']
  -- RHS becomes stateFromExtended q0 (m+2) (decide (r0 ≠ 0))
  have hshift' : FDivMultiCycleV1.stateFromExtended f (q0 * 2 ^ d + h)
      (f.mBits + 2 + d) (decide (R ≠ 0))
      = FDivMultiCycleV1.stateFromExtended f q0 (f.mBits + 2)
          (decide (r0 ≠ 0)) := by
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hshift
  rw [hshift']
  have hq0lt : q0 < 2 ^ (f.mBits + 3) := by
    dsimp [q0, N, totalDigits]
    rw [Nat.div_lt_iff_lt_mul hBpos]
    have hpL : 2 ^ (f.mBits + 3) * 2 ^ f.mBits = 2 ^ (2 * f.mBits + 3) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpR : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 2) = 2 ^ (2 * f.mBits + 3) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hA' : A * 2 ^ (f.mBits + 2) < 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 2) :=
      Nat.mul_lt_mul_of_pos_right hA.2 (Nat.two_pow_pos _)
    have hB' : 2 ^ (f.mBits + 3) * 2 ^ f.mBits ≤ 2 ^ (f.mBits + 3) * B :=
      Nat.mul_le_mul_left _ hB.1
    calc
      A * 2 ^ (f.mBits + 2) < 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 2) := hA'
      _ = 2 ^ (2 * f.mBits + 3) := hpR
      _ = 2 ^ (f.mBits + 3) * 2 ^ f.mBits := hpL.symm
      _ ≤ 2 ^ (f.mBits + 3) * B := hB'
  rw [← FDivMultiCycleV1.stateFromWord_eq_stateFromExtended f q0 (decide (r0 ≠ 0)) hq0lt]
  have hq0 : q0 = FDivV3.quotient f a b := by
    dsimp [q0, N, totalDigits]
    rw [← FDivV3.quotient_eq f hf a b ha hb]
  have hr0 : decide (r0 ≠ 0) = decide (A * 2 ^ (f.mBits + 2) % B ≠ 0) := by
    dsimp [r0, N, totalDigits, A, B]
    rfl
  rw [hq0, hr0]
  exact FDivMultiCycleV1.finalize_stateFromWord_eq_v6 f hf a b ha hb rm tm

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem srt4HwComputed (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FDivMultiCycleV3.srt4HwWordNat f a b
        = FDivV3.manActual f a * 2 ^ (generatedDigits f)
          / FDivV3.manActual f b
      ∧ FDivMultiCycleV3.srt4HwRemainderNonZero f a b =
        decide (FDivV3.manActual f a * 2 ^ (generatedDigits f)
          % FDivV3.manActual f b ≠ 0) := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let Ngen := generatedDigits f
  let W := FDivV7.csaWidth f
  let M := 2 ^ W
  have hm : 1 ≤ f.mBits := hf.2
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hu4 := FDivV7.four_u_eq f hf
  have hB2 : 2 * FDivV7.u f ≤ B := by
    have := FDivV7.two_u_le f hf b hb
    omega
  have hB4 : B < 4 * FDivV7.u f := by omega
  have hB3 : 3 * B < M := by
    have hM16 : M = 16 * FDivV7.u f := by dsimp [M, W]; exact FDivV7.csaWidth_pow f hf
    omega
  have hAlt : A < 2 * B := by
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    have hB2' : 2 ^ f.mBits * 2 ≤ B * 2 := Nat.mul_le_mul_right 2 hB.1
    have hA2 : A < 2 ^ f.mBits * 2 := by simpa [hp] using hA.2
    omega
  have hAM : A < M := by
    dsimp [M, W, FDivV7.csaWidth]
    have : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 3) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hBM : B < M := by
    dsimp [M, W, FDivV7.csaWidth]
    have : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 3) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hnegBM : M - 1 - B < M := by
    have hMpos : 0 < M := Nat.two_pow_pos _
    omega
  have h1M : 1 < M := by
    dsimp [M, W, FDivV7.csaWidth]
    have : 2 ^ 1 ≤ 2 ^ (f.mBits + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hS0 : FDivV7.initSum f a b < M := by
    dsimp [FDivV7.initSum, A, B, W, M]
    exact FDivV7.csaSum_lt _ _ _ W hAM hnegBM h1M
  have hC0 : FDivV7.initCarry f a b < 2 ^ (W - 1) := by
    dsimp [FDivV7.initCarry, W, M]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨k0, hk0⟩ := FDivV7.r2InitialRep f hf a b ha hb
  have hr0 := FDivV7.r2InitialRange f hf a b ha hb
  have hP0 : (A : Int) = ((1 : Int) - (0 : Int)) * (B : Int)
      + ((A : Int) - (B : Int)) := by omega
  have hSacc0 : 1 ≤ ((1 : Int) - (0 : Int)) := by omega
  let st := srt4HwLoop f B (iterCycles f)
    (FDivV7.initSum f a b, FDivV7.initCarry f a b, 1, 0)
  have hloop := srt4HwLoop_spec f hf B hB3 hB2 hB4 (iterCycles f)
    (FDivV7.initSum f a b) (FDivV7.initCarry f a b) 1 0 (A : Int)
    ((A : Int) - (B : Int)) k0 hS0 hC0 (by simpa [A, B, M, W] using hk0)
    hr0.1 hr0.2 hP0 hSacc0
  have hloop' : st.1 < M ∧ st.2.1 < 2 ^ (W - 1) ∧
      ∃ r' k' : Int, -((B : Nat) : Int) ≤ r' ∧ r' < (B : Int) ∧
        (st.1 : Int) + 2 * (st.2.1 : Int) = r' + k' * (M : Int) ∧
        1 ≤ (st.2.2.1 : Int) - (st.2.2.2 : Int) ∧
        (A : Int) * ((4 ^ iterCycles f : Nat) : Int)
          = ((st.2.2.1 : Int) - (st.2.2.2 : Int)) * (B : Int) + r' := by
    simpa [st, W, M] using hloop
  obtain ⟨hSout, hCout, r', k', hrlo, hrhi, hrep, hSacc, hP⟩ := hloop'
  have hpow : ((4 ^ iterCycles f : Nat) : Int) = ((2 ^ Ngen : Nat) : Int) := by
    have h := Nat.pow_mul 2 2 (iterCycles f)
    have hpowNat : 4 ^ iterCycles f = 2 ^ Ngen := by
      have hs : Ngen = 2 * iterCycles f := by
        dsimp [Ngen, generatedDigits, bitsPerCycle]
      rw [hs]
      exact h.symm
    exact_mod_cast hpowNat
  have hP2 : (A : Int) * ((2 ^ Ngen : Nat) : Int)
      = ((st.2.2.1 : Int) - (st.2.2.2 : Int)) * (B : Int) + r' := by
    simpa [hpow] using hP
  have hfinal := FDivV7.hwFinalResidual_eq f hf B st.1 st.2.1 r' k' hB4 hSout hCout
    hrlo hrhi hrep
  have hconv := FDivV7.word_from_invariant A B Ngen r'
    ((st.2.2.1 : Int) - (st.2.2.2 : Int)) hBpos hrlo hrhi hSacc hP2.symm
  constructor
  · have hhw : FDivMultiCycleV3.srt4HwWordNat f a b
        = Int.toNat (((st.2.2.1 : Int) - (st.2.2.2 : Int))
          - (if FDivV7.hwFinalResidual f st.1 st.2.1 < 0 then (1 : Int) else 0)) := by
      rfl
    rw [hhw, hfinal, hconv.1]
  · have hrem : FDivMultiCycleV3.srt4HwRemainderNonZero f a b
        = (decide (FDivV7.hwFinalResidual f st.1 st.2.1 ≠ 0)
          && decide (FDivV7.hwFinalResidual f st.1 st.2.1 ≠ -(B : Int))) := by
      rfl
    rw [hrem, hfinal, hconv.2]

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem compute_eq_v6_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (tm : TininessMode) :
    compute f a b rm tm = FDivV6 f a b rm tm := by
  unfold compute hwQuotientState
  have hw := srt4HwComputed f hf a b ha hb
  exact finalize_stateFromExtended_eq_v6_finite f hf a b ha hb
    (srt4HwWordNat f a b) (srt4HwRemainderNonZero f a b) rm tm hw.1 hw.2

theorem compute_eq_v6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    compute f a b rm tm = FDivV6 f a b rm tm := by
  by_cases hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true
  · have hfinA : f.isFiniteNonzeroB a = true := (Bool.and_eq_true_iff.mp hfin).1
    have hfinB : f.isFiniteNonzeroB b = true := (Bool.and_eq_true_iff.mp hfin).2
    have ha : f.isFiniteNonzero a :=
      (Format.isFiniteNonzeroB_eq_true_iff f a).mp hfinA
    have hb : f.isFiniteNonzero b :=
      (Format.isFiniteNonzeroB_eq_true_iff f b).mp hfinB
    exact compute_eq_v6_finite f hf a b ha hb rm tm
  · have hfinFalse : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false :=
      Bool.eq_false_iff.mpr hfin
    unfold compute
    exact FDivMultiCycleV1.finalize_eq_v6_not_finite f a b rm tm
      (hwQuotientState f a b) hfinFalse

end FDivMultiCycleV3

namespace FDivMultiCycleV3

theorem finalize_stateFromExtended_eq_v6_of_le (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (Ngen : Nat) (hN : totalDigits f ≤ Ngen)
    (q : Nat) (rem : Bool) (rm : RoundingMode) (tm : TininessMode)
    (hq : q = FDivV3.manActual f a * 2 ^ Ngen
      / FDivV3.manActual f b)
    (hrem : rem = decide (FDivV3.manActual f a * 2 ^ Ngen
      % FDivV3.manActual f b ≠ 0)) :
    FDivMultiCycleV1.finalize f a b rm tm
      (FDivMultiCycleV1.stateFromExtended f q Ngen rem)
      = FDivV6 f a b rm tm := by
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let N := totalDigits f
  let d := Ngen - totalDigits f
  have hA : 2 ^ f.mBits ≤ A ∧ A < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf a ha
  have hB : 2 ^ f.mBits ≤ B ∧ B < 2 ^ (f.mBits + 1) :=
    FDivV3.manActual_bounds f hf b hb
  have hBpos : 0 < B := by omega
  have hle := hN
  have hNgen : Ngen = N + d := by
    dsimp [N, d]
    omega
  let q0 := A * 2 ^ N / B
  let r0 := A * 2 ^ N % B
  let h := r0 * 2 ^ d / B
  let R := r0 * 2 ^ d % B
  have hX := Nat.div_add_mod (A * 2 ^ N) B
  have hY : A * 2 ^ Ngen = B * (q0 * 2 ^ d) + r0 * 2 ^ d := by
    have hpow : 2 ^ Ngen = 2 ^ N * 2 ^ d := by
      rw [hNgen, Nat.pow_add]
    calc
      A * 2 ^ Ngen = A * (2 ^ N * 2 ^ d) := by rw [hpow]
      _ = (A * 2 ^ N) * 2 ^ d := by ac_rfl
      _ = (B * q0 + r0) * 2 ^ d := by rw [hX]
      _ = B * (q0 * 2 ^ d) + r0 * 2 ^ d := by
        rw [Nat.add_mul]
        ac_rfl
  have hqEq : q = q0 * 2 ^ d + h := by
    have hY' : A * 2 ^ Ngen = r0 * 2 ^ d + B * (q0 * 2 ^ d) := by
      rw [hY]; ac_rfl
    rw [hq]
    dsimp [q0, r0, h, A]
    rw [hY', Nat.add_mul_div_left _ _ hBpos]
    ac_rfl
  have hRrem : A * 2 ^ Ngen % B = R := by
    have hY' : A * 2 ^ Ngen = r0 * 2 ^ d + B * (q0 * 2 ^ d) := by
      rw [hY]; ac_rfl
    rw [hY', Nat.add_mul_mod_self_left]
  have hh_lt : h < 2 ^ d := by
    dsimp [h]
    rw [Nat.div_lt_iff_lt_mul hBpos]
    have hr0 : r0 < B := Nat.mod_lt _ hBpos
    have hm : r0 * 2 ^ d < B * 2 ^ d :=
      Nat.mul_lt_mul_of_pos_right hr0 (Nat.two_pow_pos d)
    simpa [Nat.mul_comm] using hm
  have hdecomp : r0 * 2 ^ d = h * B + R := by
    dsimp [h, R]
    have := Nat.div_add_mod (r0 * 2 ^ d) B
    rw [Nat.mul_comm B] at this
    exact this.symm
  have hshift := FDivMultiCycleV1.stateFromExtended_shift f q0 h r0 R d B
    hBpos hh_lt hdecomp
  have hrem' : rem = decide (R ≠ 0) := by
    rw [hrem, hRrem]
  have hNgen_eq : Ngen = f.mBits + 2 + d := by
    dsimp [N, totalDigits] at hNgen ⊢
    omega
  rw [hqEq, hNgen_eq, hrem']
  -- RHS becomes stateFromExtended q0 (m+2) (decide (r0 ≠ 0))
  have hshift' : FDivMultiCycleV1.stateFromExtended f (q0 * 2 ^ d + h)
      (f.mBits + 2 + d) (decide (R ≠ 0))
      = FDivMultiCycleV1.stateFromExtended f q0 (f.mBits + 2)
          (decide (r0 ≠ 0)) := by
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hshift
  rw [hshift']
  have hq0lt : q0 < 2 ^ (f.mBits + 3) := by
    dsimp [q0, N, totalDigits]
    rw [Nat.div_lt_iff_lt_mul hBpos]
    have hpL : 2 ^ (f.mBits + 3) * 2 ^ f.mBits = 2 ^ (2 * f.mBits + 3) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpR : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 2) = 2 ^ (2 * f.mBits + 3) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hA' : A * 2 ^ (f.mBits + 2) < 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 2) :=
      Nat.mul_lt_mul_of_pos_right hA.2 (Nat.two_pow_pos _)
    have hB' : 2 ^ (f.mBits + 3) * 2 ^ f.mBits ≤ 2 ^ (f.mBits + 3) * B :=
      Nat.mul_le_mul_left _ hB.1
    calc
      A * 2 ^ (f.mBits + 2) < 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 2) := hA'
      _ = 2 ^ (2 * f.mBits + 3) := hpR
      _ = 2 ^ (f.mBits + 3) * 2 ^ f.mBits := hpL.symm
      _ ≤ 2 ^ (f.mBits + 3) * B := hB'
  rw [← FDivMultiCycleV1.stateFromWord_eq_stateFromExtended f q0 (decide (r0 ≠ 0)) hq0lt]
  have hq0 : q0 = FDivV3.quotient f a b := by
    dsimp [q0, N, totalDigits]
    rw [← FDivV3.quotient_eq f hf a b ha hb]
  have hr0 : decide (r0 ≠ 0) = decide (A * 2 ^ (f.mBits + 2) % B ≠ 0) := by
    dsimp [r0, N, totalDigits, A, B]
    rfl
  rw [hq0, hr0]
  exact FDivMultiCycleV1.finalize_stateFromWord_eq_v6 f hf a b ha hb rm tm

end FDivMultiCycleV3

theorem FDivMultiCycleV3_correct : FDivMultiCycleV3_correct_statement := by
  unfold FDivMultiCycleV3_correct_statement
  intro f hf a b rm tm
  unfold FDivMultiCycleV3 FDivMultiCycleV3.spec
  rw [FDivMultiCycleV3.compute_eq_v6 f hf a b rm tm]
  exact FDivV6_correct f hf a b rm tm

end Fpu
