import Fpu.FAdd.Spec.FAddV7Spec
import Fpu.FAdd.Proof.FAddV6Proof

/-!
# FAddV7 correctness proof

FAddV7 differs from FAddV6 only in its transition to exponent-only
subnormal-or-zero classification and the close-path expDiff LSB check.  Both
changes vanish on finite nonzero inputs once the step-1 actual exponent and
significand agree with V6, and on special inputs step 4 masks the path state.
The proof below first establishes those state correspondences and then reduces
V7 to the already verified V6 implementation.
-/

namespace Fpu

set_option linter.unusedSimpArgs false

theorem FAddV7.isSubnormalOrZeroField_eq_of_finiteNonzero (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    FAddV7.isSubnormalOrZeroField f (f.expField x) =
      FAddV3.isSubnormalField f (f.expField x) (f.manField x) := by
  unfold FAddV7.isSubnormalOrZeroField FAddV3.isSubnormalField
  rcases hx with ⟨hexp, hnonzero⟩
  by_cases h : (f.expField x).toNat = 0
  · have hm : (f.manField x).toNat ≠ 0 := by
      rcases hnonzero with h0 | hman
      · omega
      · exact hman
    simp [h, hm]
  · simp [h]

theorem FAddV7.expActualOf_eq_of_finiteNonzero (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    FAddV7.expActualOf f (f.expField x) =
      FAddV3.expActualOf f (f.expField x) (f.manField x) := by
  unfold FAddV7.expActualOf FAddV3.expActualOf
  rw [FAddV7.isSubnormalOrZeroField_eq_of_finiteNonzero f x hx]

theorem FAddV7.manActualOf_eq_of_finiteNonzero (f : Format) (x : BitVec f.width)
    (hx : f.isFiniteNonzero x) :
    FAddV7.manActualOf f (f.expField x) (f.manField x) =
      FAddV3.manActualOf f (f.expField x) (f.manField x) := by
  unfold FAddV7.manActualOf FAddV3.manActualOf
  rw [FAddV7.isSubnormalOrZeroField_eq_of_finiteNonzero f x hx]

theorem FAddV7.step1_common_eq (f : Format) (a b : BitVec f.width) :
    let s7 := FAddV7.step1 f a b
    let s6 := FAddV6.step1 f a b
    s7.signA = s6.signA ∧ s7.signB = s6.signB ∧
      s7.expA = s6.expA ∧ s7.expB = s6.expB ∧
      s7.manA = s6.manA ∧ s7.manB = s6.manB ∧
      s7.isZeroA = s6.isZeroA ∧ s7.isZeroB = s6.isZeroB ∧
      s7.isInfA = s6.isInfA ∧ s7.isInfB = s6.isInfB ∧
      s7.isNaNA = s6.isNaNA ∧ s7.isNaNB = s6.isNaNB ∧
      s7.isSNaNA = s6.isSNaNA ∧ s7.isSNaNB = s6.isSNaNB ∧
      s7.isSubnormalA = s6.isSubnormalA ∧
      s7.isSubnormalB = s6.isSubnormalB ∧
      s7.signX = s6.signX ∧ s7.subtract = s6.subtract := by
  simp [FAddV7.step1, FAddV6.step1]

theorem FAddV7.step1_nonzero_eq (f : Format) (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    let s7 := FAddV7.step1 f a b
    let s6 := FAddV6.step1 f a b
    s7.expAActual = s6.expAActual ∧ s7.expBActual = s6.expBActual ∧
      s7.manAActual = s6.manAActual ∧ s7.manBActual = s6.manBActual ∧
      s7.expXActual = s6.expXActual ∧ s7.expYActual = s6.expYActual ∧
      s7.manXActual = s6.manXActual ∧ s7.manYActual = s6.manYActual ∧
      s7.expDiff = s6.expDiff ∧
      s7.isSubnormalOrZeroA = s6.isSubnormalA ∧
      s7.isSubnormalOrZeroB = s6.isSubnormalB := by
  have haE := FAddV7.expActualOf_eq_of_finiteNonzero f a ha
  have hbE := FAddV7.expActualOf_eq_of_finiteNonzero f b hb
  have haM := FAddV7.manActualOf_eq_of_finiteNonzero f a ha
  have hbM := FAddV7.manActualOf_eq_of_finiteNonzero f b hb
  have haS := FAddV7.isSubnormalOrZeroField_eq_of_finiteNonzero f a ha
  have hbS := FAddV7.isSubnormalOrZeroField_eq_of_finiteNonzero f b hb
  simp [FAddV7.step1, FAddV6.step1, haE, hbE, haM, hbM, haS, hbS]

theorem FAddV7.far_fields_eq_of_step1_eq (f : Format) (s7 : FAddV7.Step1 f)
    (s6 : FAddV6.Step1 f) (rm : RoundingMode)
    (hSX : s7.signX = s6.signX)
    (hEX : s7.expXActual = s6.expXActual)
    (hMX : s7.manXActual = s6.manXActual)
    (hMY : s7.manYActual = s6.manYActual)
    (hD : s7.expDiff = s6.expDiff)
    (hSub : s7.subtract = s6.subtract)
    (hBoth : FAddV7.farBothSubnormal f s7 = FAddV6.farBothSubnormal f s6) :
    FAddV7.farResSign f s7 = FAddV6.farResSign f s6 ∧
      FAddV7.farResExp f s7 = FAddV6.farResExp f s6 ∧
      FAddV7.farResMan f s7 = FAddV6.farResMan f s6 ∧
      FAddV7.farRoundBitAfterShift f s7 = FAddV6.farRoundBitAfterShift f s6 ∧
      FAddV7.farStickyBitAfterShift f s7 = FAddV6.farStickyBitAfterShift f s6 ∧
      FAddV7.farResManFinal f s7 rm = FAddV6.farResManFinal f s6 rm ∧
      FAddV7.farExpAdj f s7 rm = FAddV6.farExpAdj f s6 rm := by
  have hSum : FAddV7.farSum f s7 = FAddV6.farSum f s6 := by
    simp [FAddV7.farSum, FAddV6.farSum,
      FAddV7.farManXSigned, FAddV6.farManXSigned,
      FAddV7.farManYAfterShift, FAddV6.farManYAfterShift,
      hMX, hMY, hD, hSub]
  have hGuard : FAddV7.farGuardBit f s7 = FAddV6.farGuardBit f s6 := by
    simp [FAddV7.farGuardBit, FAddV6.farGuardBit, FAddV7.farManYSigned, FAddV6.farManYSigned, hMY, hD, hSub]
  have hRound : FAddV7.farRoundBit f s7 = FAddV6.farRoundBit f s6 := by
    simp [FAddV7.farRoundBit, FAddV6.farRoundBit, FAddV7.farManYSigned, FAddV6.farManYSigned, hMY, hD, hSub]
  have hSticky : FAddV7.farStickyBit f s7 = FAddV6.farStickyBit f s6 := by
    simp [FAddV7.farStickyBit, FAddV6.farStickyBit, FAddV7.farManYSigned, FAddV6.farManYSigned, hMY, hD, hSub]
  have hNormExp : FAddV7.farNormResExp f s7 = FAddV6.farNormResExp f s6 := by
    simp [FAddV7.farNormResExp, FAddV6.farNormResExp, hSum, hEX]
  have hNormMan : FAddV7.farNormResMan f s7 = FAddV6.farNormResMan f s6 := by
    simp [FAddV7.farNormResMan, FAddV6.farNormResMan, hSum, hGuard]
  have hNormRound : FAddV7.farNormRound f s7 = FAddV6.farNormRound f s6 := by
    simp [FAddV7.farNormRound, FAddV6.farNormRound, hSum, hGuard, hRound]
  have hNormSticky : FAddV7.farNormSticky f s7 = FAddV6.farNormSticky f s6 := by
    simp [FAddV7.farNormSticky, FAddV6.farNormSticky, hSum, hGuard, hRound, hSticky]
  have hSign : FAddV7.farResSign f s7 = FAddV6.farResSign f s6 := by
    simp [FAddV7.farResSign, FAddV6.farResSign, hSX]
  have hExp : FAddV7.farResExp f s7 = FAddV6.farResExp f s6 := by
    simp [FAddV7.farResExp, FAddV6.farResExp, hBoth, hSum, hNormExp]
  have hMan : FAddV7.farResMan f s7 = FAddV6.farResMan f s6 := by
    simp [FAddV7.farResMan, FAddV6.farResMan, hBoth, hSum, hNormMan]
  have hRoundAfter : FAddV7.farRoundBitAfterShift f s7 =
      FAddV6.farRoundBitAfterShift f s6 := by
    simp [FAddV7.farRoundBitAfterShift, FAddV6.farRoundBitAfterShift, hBoth, hNormRound]
  have hStickyAfter : FAddV7.farStickyBitAfterShift f s7 =
      FAddV6.farStickyBitAfterShift f s6 := by
    simp [FAddV7.farStickyBitAfterShift, FAddV6.farStickyBitAfterShift, hBoth, hNormSticky]
  have hInc : FAddV7.farIncrement f s7 rm = FAddV6.farIncrement f s6 rm := by
    simp [FAddV7.farIncrement, FAddV6.farIncrement, hSign, hRoundAfter,
      hStickyAfter, hMan]
  have hManPlus : FAddV7.farResManAfterPlus f s7 rm =
      FAddV6.farResManAfterPlus f s6 rm := by
    simp [FAddV7.farResManAfterPlus, FAddV6.farResManAfterPlus, hMan, hInc]
  have hCarry : FAddV7.farCarryAfterPlus f s7 rm =
      FAddV6.farCarryAfterPlus f s6 rm := by
    simp [FAddV7.farCarryAfterPlus, FAddV6.farCarryAfterPlus, hManPlus]
  have hManFinal : FAddV7.farResManFinal f s7 rm =
      FAddV6.farResManFinal f s6 rm := by
    simp [FAddV7.farResManFinal, FAddV6.farResManFinal, hManPlus, hCarry]
  have hExpAdj : FAddV7.farExpAdj f s7 rm = FAddV6.farExpAdj f s6 rm := by
    simp [FAddV7.farExpAdj, FAddV6.farExpAdj, hExp, hCarry]
  exact ⟨hSign, hExp, hMan, hRoundAfter, hStickyAfter, hManFinal, hExpAdj⟩

theorem FAddV7.closeShiftedManX_eq_of_step1_eq (f : Format) (hf : f.Valid)
    (s7 : FAddV7.Step1 f) (s6 : FAddV6.Step1 f)
    (hMX : s7.manXActual = s6.manXActual)
    (hD : s7.expDiff = s6.expDiff)
    (hLe : s7.expDiff.toNat < 2) :
    FAddV7.closeShiftedManX f s7 = FAddV6.closeShiftedManX f s6 := by
  unfold FAddV7.closeShiftedManX FAddV6.closeShiftedManX
  rw [hMX, hD]
  have hLe6 : s6.expDiff.toNat < 2 := by simpa [← hD] using hLe
  have hPow : 1 < 2 ^ f.eBits := by
    have h2 : 2 ≤ f.eBits := hf.1
    have h : 2 ≤ 2 ^ f.eBits := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ f.eBits)
    omega
  by_cases h0 : s6.expDiff.toNat = 0
  · have hEq0 : s6.expDiff = BitVec.ofNat f.eBits 0 := by
      apply BitVec.toNat_inj.mp
      rw [h0]
      rw [BitVec.toNat_ofNat]
      simp
    simp [hEq0]
  · have h1 : s6.expDiff.toNat = 1 := by omega
    have hEq1 : s6.expDiff = BitVec.ofNat f.eBits 1 := by
      apply BitVec.toNat_inj.mp
      rw [h1]
      rw [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hPow]
    simp [hEq1]

set_option linter.unusedSimpArgs false

theorem FAddV7.close_fields_eq_of_step1_eq (f : Format) (hf : f.Valid)
    (s7 : FAddV7.Step1 f) (s6 : FAddV6.Step1 f) (rm : RoundingMode)
    (hSX : s7.signX = s6.signX)
    (hSub : s7.subtract = s6.subtract)
    (hMX : s7.manXActual = s6.manXActual)
    (hMY : s7.manYActual = s6.manYActual)
    (hEY : s7.expYActual = s6.expYActual)
    (hD : s7.expDiff = s6.expDiff)
    (hLe : s7.expDiff.toNat < 2) :
    FAddV7.closeResSign f s7 rm = FAddV6.closeResSign f s6 rm ∧
      FAddV7.closeResMan f s7 rm = FAddV6.closeResMan f s6 rm ∧
      FAddV7.closeResExp f s7 = FAddV6.closeResExp f s6 ∧
      FAddV7.closeRoundBitAfterShift f s7 = FAddV6.closeRoundBitAfterShift f s6 := by
  have hShift := FAddV7.closeShiftedManX_eq_of_step1_eq f hf s7 s6 hMX hD hLe
  have hManX : FAddV7.closeManXSigned f s7 = FAddV6.closeManXSigned f s6 := by
    simp [FAddV7.closeManXSigned, FAddV6.closeManXSigned, hShift]
  have hManY : FAddV7.closeManYSigned f s7 = FAddV6.closeManYSigned f s6 := by
    simp [FAddV7.closeManYSigned, FAddV6.closeManYSigned, hMY]
  have hSum1 : FAddV7.closeSum1 f s7 = FAddV6.closeSum1 f s6 := by
    simp [FAddV7.closeSum1, FAddV6.closeSum1, hManX, hManY]
  have hSum2 : FAddV7.closeSum2 f s7 = FAddV6.closeSum2 f s6 := by
    simp [FAddV7.closeSum2, FAddV6.closeSum2, hManX, hManY]
  have hSumNeg : FAddV7.closeSumNegative f s7 =
      FAddV6.closeSumNegative f s6 := by
    simp [FAddV7.closeSumNegative, FAddV6.closeSumNegative, hSum1]
  have hSumAbs : FAddV7.closeSumAbsolute f s7 =
      FAddV6.closeSumAbsolute f s6 := by
    simp [FAddV7.closeSumAbsolute, FAddV6.closeSumAbsolute, hSumNeg, hSum1, hSum2]
  have hSumZero : FAddV7.closeSumIsZero f s7 = FAddV6.closeSumIsZero f s6 := by
    simp [FAddV7.closeSumIsZero, FAddV6.closeSumIsZero, hSumAbs]
  have hLead : FAddV7.closeLeadingZeros f s7 =
      FAddV6.closeLeadingZeros f s6 := by
    simp [FAddV7.closeLeadingZeros, FAddV6.closeLeadingZeros, hSumAbs]
  have hExpNorm : FAddV7.closeExpNorm f s7 = FAddV6.closeExpNorm f s6 := by
    simp [FAddV7.closeExpNorm, FAddV6.closeExpNorm, hLead, hEY]
  have hOut : FAddV7.closeOutputSubnormal f s7 =
      FAddV6.closeOutputSubnormal f s6 := by
    simp [FAddV7.closeOutputSubnormal, FAddV6.closeOutputSubnormal, hEY, hLead]
  have hResSign : FAddV7.closeResSign f s7 rm = FAddV6.closeResSign f s6 rm := by
    simp [FAddV7.closeResSign, FAddV6.closeResSign, hSumZero, hSub, hSX, hSumNeg]
  have hTop : FAddV7.closeTopOne f s7 = FAddV6.closeTopOne f s6 := by
    simp [FAddV7.closeTopOne, FAddV6.closeTopOne, hSumAbs]
  have hResMan : FAddV7.closeResMan f s7 rm = FAddV6.closeResMan f s6 rm := by
    simp [FAddV7.closeResMan, FAddV6.closeResMan, hSumZero, hTop, hOut,
      hLead, hResSign, hSumAbs, hEY]
  have hRound : FAddV7.closeRoundBitAfterShift f s7 =
      FAddV6.closeRoundBitAfterShift f s6 := by
    simp [FAddV7.closeRoundBitAfterShift, FAddV6.closeRoundBitAfterShift,
      hSumZero, hTop, hSumAbs]
  have hResExp : FAddV7.closeResExp f s7 = FAddV6.closeResExp f s6 := by
    simp [FAddV7.closeResExp, FAddV6.closeResExp, hSumZero, hTop, hOut,
      hExpNorm, hEY]
  exact ⟨hResSign, hResMan, hResExp, hRound⟩


theorem FAddV7.step3_fields_eq_of_finiteNonzero (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) (rm : RoundingMode) :
    let s7 := FAddV7.step1 f a b
    let s6 := FAddV6.step1 f a b
    let far7 := FAddV7.step2Far f s7 rm
    let far6 := FAddV6.step2Far f s6 rm
    let close7 := FAddV7.step2Close f s7 rm
    let close6 := FAddV6.step2Close f s6 rm
    let st7 := FAddV7.step3 f s7 far7 close7
    let st6 := FAddV6.step3 f s6 far6 close6
    st7.resSign = st6.resSign ∧
      st7.resManFinal = st6.resManFinal ∧
      st7.expAdj = st6.expAdj ∧
      st7.roundBitAfterShift = st6.roundBitAfterShift ∧
      st7.stickyBitAfterShift = st6.stickyBitAfterShift := by
  intro s7 s6 far7 far6 close7 close6 st7 st6
  have hc := FAddV7.step1_common_eq f a b
  dsimp only at hc
  obtain ⟨hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB,
    hNA, hNB, hSNa, hSNb, hSubA, hSubB, hSX, hSub⟩ := hc
  have hn := FAddV7.step1_nonzero_eq f a b ha hb
  dsimp only at hn
  obtain ⟨hEAA, hEBA, hMAA, hMBA, hEX, hEY, hMX, hMY, hD, hSOA, hSOB⟩ := hn
  have hSX7 : s7.signX = s6.signX := hSX
  have hSub7 : s7.subtract = s6.subtract := hSub
  have hEX7 : s7.expXActual = s6.expXActual := hEX
  have hEY7 : s7.expYActual = s6.expYActual := hEY
  have hMX7 : s7.manXActual = s6.manXActual := hMX
  have hMY7 : s7.manYActual = s6.manYActual := hMY
  have hD7 : s7.expDiff = s6.expDiff := hD
  have hSOA7 : s7.isSubnormalOrZeroA = s6.isSubnormalA := hSOA
  have hSOB7 : s7.isSubnormalOrZeroB = s6.isSubnormalB := hSOB
  have hBoth : FAddV7.farBothSubnormal f s7 = FAddV6.farBothSubnormal f s6 := by
    simp [FAddV7.farBothSubnormal, FAddV6.farBothSubnormal, hSOA7, hSOB7]
  have hFar := FAddV7.far_fields_eq_of_step1_eq f s7 s6 rm
    hSX7 hEX7 hMX7 hMY7 hD7 hSub7 hBoth
  obtain ⟨hFsign, hFexp, hFman, hFround, hFsticky, hFmanFinal, hFexpAdj⟩ := hFar
  have huse : (decide (2 ≤ s7.expDiff.toNat) || !s7.subtract) =
      (decide (2 ≤ s6.expDiff.toNat) || !s6.subtract) := by
    simp [hD7, hSub7]
  by_cases huf : (decide (2 ≤ s7.expDiff.toNat) || !s7.subtract) = true
  · have huf6 : (decide (2 ≤ s6.expDiff.toNat) || !s6.subtract) = true := by
      rw [← huse]
      exact huf
    simp [st7, st6, far7, far6, FAddV7.step3, FAddV6.step3,
      FAddV7.step2Far, FAddV6.step2Far, huf, huf6,
      hFsign, hFround, hFsticky, hFmanFinal, hFexpAdj]
  · have hF7 : (decide (2 ≤ s7.expDiff.toNat) || !s7.subtract) = false := by
      cases h : (decide (2 ≤ s7.expDiff.toNat) || !s7.subtract)
      · rfl
      · exact absurd h huf
    have hF6 : (decide (2 ≤ s6.expDiff.toNat) || !s6.subtract) = false := by
      rw [← huse]
      exact hF7
    have hLe : s7.expDiff.toNat < 2 := by
      by_cases hge : 2 ≤ s7.expDiff.toNat
      · exfalso
        have hdec : decide (2 ≤ s7.expDiff.toNat) = true := decide_eq_true hge
        have htrue : (decide (2 ≤ s7.expDiff.toNat) || !s7.subtract) = true := by
          simp [hdec]
        rw [hF7] at htrue
        cases htrue
      · omega
    have hSubT : s7.subtract = true := by
      cases h : s7.subtract
      · exfalso
        have htrue : (decide (2 ≤ s7.expDiff.toNat) || !s7.subtract) = true := by
          simp [h]
        rw [hF7] at htrue
        cases htrue
      · rfl
    have hClose := FAddV7.close_fields_eq_of_step1_eq f hf s7 s6 rm
      hSX7 hSub7 hMX7 hMY7 hEY7 hD7 hLe
    obtain ⟨hCsign, hCman, hCexp, hCround⟩ := hClose
    simp [st7, st6, close7, close6, FAddV7.step3, FAddV6.step3,
      FAddV7.step2Close, FAddV6.step2Close, hF7, hF6,
      hCsign, hCman, hCexp, hCround]


theorem FAddV7.step4_eq_of_common (f : Format)
    (s7 : FAddV7.Step1 f) (s6 : FAddV6.Step1 f)
    (st7 : FAddV7.Step3 f) (st6 : FAddV6.Step3 f) (rm : RoundingMode)
    (hSA : s7.signA = s6.signA) (hSB : s7.signB = s6.signB)
    (hEA : s7.expA = s6.expA) (hEB : s7.expB = s6.expB)
    (hMA : s7.manA = s6.manA) (hMB : s7.manB = s6.manB)
    (hZA : s7.isZeroA = s6.isZeroA) (hZB : s7.isZeroB = s6.isZeroB)
    (hIA : s7.isInfA = s6.isInfA) (hIB : s7.isInfB = s6.isInfB)
    (hNA : s7.isNaNA = s6.isNaNA) (hNB : s7.isNaNB = s6.isNaNB)
    (hSNa : s7.isSNaNA = s6.isSNaNA) (hSNb : s7.isSNaNB = s6.isSNaNB)
    (hStSign : st7.resSign = st6.resSign)
    (hStMan : st7.resManFinal = st6.resManFinal)
    (hStExp : st7.expAdj = st6.expAdj)
    (hStRound : st7.roundBitAfterShift = st6.roundBitAfterShift)
    (hStSticky : st7.stickyBitAfterShift = st6.stickyBitAfterShift) :
    FAddV7.step4 f s7 st7 rm = FAddV6.step4 f s6 st6 rm := by
  simp [FAddV7.step4, FAddV6.step4,
    FAddV7.finiteRes, FAddV6.finiteRes,
    FAddV7.finiteFlags, FAddV6.finiteFlags,
    FAddV7.finiteExp, FAddV6.finiteExp,
    FAddV7.finiteMan, FAddV6.finiteMan,
    FAddV7.finiteOverflow, FAddV6.finiteOverflow,
    FAddV7.overflowExp, FAddV6.overflowExp,
    FAddV7.overflowMan, FAddV6.overflowMan,
    hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB,
    hIA, hIB, hNA, hNB, hSNa, hSNb,
    hStSign, hStMan, hStExp, hStRound, hStSticky]

theorem FAddV7.step1_isNaNA (f : Format) (a b : BitVec f.width) :
    (FAddV7.step1 f a b).isNaNA = f.isNaN a := rfl

theorem FAddV7.step1_isNaNB (f : Format) (a b : BitVec f.width) :
    (FAddV7.step1 f a b).isNaNB = f.isNaN b := rfl

theorem FAddV7.step1_isInfA (f : Format) (a b : BitVec f.width) :
    (FAddV7.step1 f a b).isInfA = f.isInf a := rfl

theorem FAddV7.step1_isInfB (f : Format) (a b : BitVec f.width) :
    (FAddV7.step1 f a b).isInfB = f.isInf b := rfl

theorem FAddV7.step1_isZeroA (f : Format) (a b : BitVec f.width) :
    (FAddV7.step1 f a b).isZeroA = f.isZero a := rfl

theorem FAddV7.step1_isZeroB (f : Format) (a b : BitVec f.width) :
    (FAddV7.step1 f a b).isZeroB = f.isZero b := rfl


theorem FAddV7.special_condition_of_not_finiteNonzero (f : Format)
    (a b : BitVec f.width)
    (hnot : ¬ (f.isFiniteNonzero a ∧ f.isFiniteNonzero b)) :
    let s7 := FAddV7.step1 f a b
    ¬ ((s7.isNaNA || s7.isNaNB) = false ∧
        (s7.isInfA && s7.isInfB) = false ∧
        s7.isInfA = false ∧ s7.isInfB = false ∧
        (s7.isZeroA && s7.isZeroB) = false ∧
        s7.isZeroA = false ∧ s7.isZeroB = false) := by
  intro s7 h
  obtain ⟨hNaN, _, hInfA, hInfB, _, hZeroA, hZeroB⟩ := h
  have hNaN' : (f.isNaN a || f.isNaN b) = false := by
    simpa [s7, FAddV7.step1_isNaNA, FAddV7.step1_isNaNB] using hNaN
  have hNaF : f.isNaN a = false := by
    cases h : f.isNaN a <;> simp_all
  have hNbF : f.isNaN b = false := by
    cases h : f.isNaN b <;> simp_all
  have hIaF : f.isInf a = false := by
    simpa [s7, FAddV7.step1_isInfA] using hInfA
  have hIbF : f.isInf b = false := by
    simpa [s7, FAddV7.step1_isInfB] using hInfB
  have hZaF : f.isZero a = false := by
    simpa [s7, FAddV7.step1_isZeroA] using hZeroA
  have hZbF : f.isZero b = false := by
    simpa [s7, FAddV7.step1_isZeroB] using hZeroB
  exact hnot ⟨FAddV4.finiteNonzero_of_not_special f a hZaF hIaF hNaF,
    FAddV4.finiteNonzero_of_not_special f b hZbF hIbF hNbF⟩

theorem FAddV7.step4_eq_of_common_special (f : Format)
    (s7 : FAddV7.Step1 f) (s6 : FAddV6.Step1 f)
    (st7 : FAddV7.Step3 f) (st6 : FAddV6.Step3 f) (rm : RoundingMode)
    (hSA : s7.signA = s6.signA) (hSB : s7.signB = s6.signB)
    (hEA : s7.expA = s6.expA) (hEB : s7.expB = s6.expB)
    (hMA : s7.manA = s6.manA) (hMB : s7.manB = s6.manB)
    (hZA : s7.isZeroA = s6.isZeroA) (hZB : s7.isZeroB = s6.isZeroB)
    (hIA : s7.isInfA = s6.isInfA) (hIB : s7.isInfB = s6.isInfB)
    (hNA : s7.isNaNA = s6.isNaNA) (hNB : s7.isNaNB = s6.isNaNB)
    (hSNa : s7.isSNaNA = s6.isSNaNA) (hSNb : s7.isSNaNB = s6.isSNaNB)
    (hSpec : ¬ ((s7.isNaNA || s7.isNaNB) = false ∧
        (s7.isInfA && s7.isInfB) = false ∧
        s7.isInfA = false ∧ s7.isInfB = false ∧
        (s7.isZeroA && s7.isZeroB) = false ∧
        s7.isZeroA = false ∧ s7.isZeroB = false)) :
    FAddV7.step4 f s7 st7 rm = FAddV6.step4 f s6 st6 rm := by
  have hq1eq : (s7.isNaNA || s7.isNaNB) = (s6.isNaNA || s6.isNaNB) := by
    simp [hNA, hNB]
  have hq2eq : (s7.isInfA && s7.isInfB) = (s6.isInfA && s6.isInfB) := by
    simp [hIA, hIB]
  have hq5eq : (s7.isZeroA && s7.isZeroB) = (s6.isZeroA && s6.isZeroB) := by
    simp [hZA, hZB]
  by_cases h1t : (s7.isNaNA || s7.isNaNB) = true
  · have h1t6 : (s6.isNaNA || s6.isNaNB) = true := by rw [← hq1eq]; exact h1t
    simp [FAddV7.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1t, h1t6]
  · have h1f : (s7.isNaNA || s7.isNaNB) = false := by
      cases h : (s7.isNaNA || s7.isNaNB) <;> simp_all
    have h1f6 : (s6.isNaNA || s6.isNaNB) = false := by rw [← hq1eq]; exact h1f
    by_cases h2t : (s7.isInfA && s7.isInfB) = true
    · have h2t6 : (s6.isInfA && s6.isInfB) = true := by rw [← hq2eq]; exact h2t
      simp [FAddV7.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2t, h1f6, h2t6]
    · have h2f : (s7.isInfA && s7.isInfB) = false := by
        cases h : (s7.isInfA && s7.isInfB) <;> simp_all
      have h2f6 : (s6.isInfA && s6.isInfB) = false := by rw [← hq2eq]; exact h2f
      by_cases h3t : s7.isInfA = true
      · have h3t6 : s6.isInfA = true := by rw [← hIA]; exact h3t
        simp [FAddV7.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2f, h3t, h1f6, h2f6, h3t6]
      · have h3f : s7.isInfA = false := by
          cases h : s7.isInfA <;> simp_all
        have h3f6 : s6.isInfA = false := by rw [← hIA]; exact h3f
        by_cases h4t : s7.isInfB = true
        · have h4t6 : s6.isInfB = true := by rw [← hIB]; exact h4t
          simp [FAddV7.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2f, h3f, h4t, h1f6, h2f6, h3f6, h4t6]
        · have h4f : s7.isInfB = false := by
            cases h : s7.isInfB <;> simp_all
          have h4f6 : s6.isInfB = false := by rw [← hIB]; exact h4f
          by_cases h5t : (s7.isZeroA && s7.isZeroB) = true
          · have h5t6 : (s6.isZeroA && s6.isZeroB) = true := by rw [← hq5eq]; exact h5t
            simp [FAddV7.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2f, h3f, h4f, h5t, h1f6, h2f6, h3f6, h4f6, h5t6]
          · have h5f : (s7.isZeroA && s7.isZeroB) = false := by
              cases h : (s7.isZeroA && s7.isZeroB) <;> simp_all
            have h5f6 : (s6.isZeroA && s6.isZeroB) = false := by rw [← hq5eq]; exact h5f
            by_cases h6t : s7.isZeroA = true
            · have h6t6 : s6.isZeroA = true := by rw [← hZA]; exact h6t
              simp [FAddV7.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2f, h3f, h4f, h5f, h6t, h1f6, h2f6, h3f6, h4f6, h5f6, h6t6]
            · have h6f : s7.isZeroA = false := by
                cases h : s7.isZeroA <;> simp_all
              have h6f6 : s6.isZeroA = false := by rw [← hZA]; exact h6f
              by_cases h7t : s7.isZeroB = true
              · have h7t6 : s6.isZeroB = true := by rw [← hZB]; exact h7t
                simp [FAddV7.step4, FAddV6.step4, hSA, hSB, hEA, hEB, hMA, hMB, hZA, hZB, hIA, hIB, hNA, hNB, hSNa, hSNb, h1f, h2f, h3f, h4f, h5f, h6f, h7t, h1f6, h2f6, h3f6, h4f6, h5f6, h6f6, h7t6]
              · have h7f : s7.isZeroB = false := by
                  cases h : s7.isZeroB <;> simp_all
                have h7f6 : s6.isZeroB = false := by rw [← hZB]; exact h7f
                exfalso
                apply hSpec
                exact ⟨h1f, h2f, h3f, h4f, h5f, h6f, h7f⟩

theorem FAddV7_eq_FAddV6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FAddV7 f a b rm tm = FAddV6 f a b rm tm := by
  let s7 := FAddV7.step1 f a b
  let s6 := FAddV6.step1 f a b
  let far7 := FAddV7.step2Far f s7 rm
  let far6 := FAddV6.step2Far f s6 rm
  let close7 := FAddV7.step2Close f s7 rm
  let close6 := FAddV6.step2Close f s6 rm
  let st7 := FAddV7.step3 f s7 far7 close7
  let st6 := FAddV6.step3 f s6 far6 close6
  change FAddV7.step4 f s7 st7 rm = FAddV6.step4 f s6 st6 rm
  have hc := FAddV7.step1_common_eq f a b
  dsimp only at hc
  obtain ⟨hSA0, hSB0, hEA0, hEB0, hMA0, hMB0, hZA0, hZB0,
    hIA0, hIB0, hNA0, hNB0, hSNa0, hSNb0, hSubA0, hSubB0, hSX0, hSub0⟩ := hc
  by_cases hfin : f.isFiniteNonzero a ∧ f.isFiniteNonzero b
  · have hst := FAddV7.step3_fields_eq_of_finiteNonzero f hf a b hfin.1 hfin.2 rm
    dsimp only at hst
    obtain ⟨hStSign, hStMan, hStExp, hStRound, hStSticky⟩ := hst
    exact FAddV7.step4_eq_of_common f s7 s6 st7 st6 rm
      hSA0 hSB0 hEA0 hEB0 hMA0 hMB0 hZA0 hZB0 hIA0 hIB0 hNA0 hNB0
      hSNa0 hSNb0 hStSign hStMan hStExp hStRound hStSticky
  · have hSpec := FAddV7.special_condition_of_not_finiteNonzero f a b hfin
    exact FAddV7.step4_eq_of_common_special f s7 s6 st7 st6 rm
      hSA0 hSB0 hEA0 hEB0 hMA0 hMB0 hZA0 hZB0 hIA0 hIB0 hNA0 hNB0
      hSNa0 hSNb0 hSpec

theorem FAddV7_correct : FAddV7_correct_statement := by
  unfold FAddV7_correct_statement
  intro f hf a b rm tm
  have heq := FAddV7_eq_FAddV6 f hf a b rm tm
  have h6 := FAddV6_correct f hf a b rm tm
  rw [heq]
  simpa [FAddV6.spec, FAddV7.spec, FAddV7.specResult, FAddV7.specFlags] using h6

end Fpu
