import Fpu.FAddV2
import Fpu.FAddV2Lemmas

/-!
# Correctness of FAddV2

The theorem below is the contract for the FAddV2 proof.  It states that the
bit-accurate model agrees with the mathematical exact-sum rounding
specification for all positive normal inputs, all formats, all five rounding
modes, and all non-overflowing rounded results.
-/

namespace Fpu

/-- Core correctness of the post-alignment part of FAddV2. -/
theorem FAddV2.finish_correct (f : Format) (hf : f.Valid)
    (ex ey : BitVec f.eBits) (mx my : BitVec f.mBits)
    (hx1 : 1 ≤ ex.toNat) (hx2 : ex.toNat ≤ 2 ^ f.eBits - 2)
    (hy1 : 1 ≤ ey.toNat) (hy2 : ey.toNat ≤ 2 ^ f.eBits - 2)
    (hge : ey.toNat ≤ ex.toNat) (rm : RoundingMode)
    (hno : FAddV2.specExpXY f ex ey mx my rm ≤ 2 ^ f.eBits - 2) :
    FAddV2.finish f false ex ey mx my rm = FAddV2.specXY f ex ey mx my rm := by
  let s := FAddV1.align f ex ey mx my
  let V := FAddV1.exactSumXY f ex ey mx my
  let K := Nat.log2 V
  let u := K - f.mBits
  let Q := V / 2 ^ u
  let R := V % 2 ^ u
  let rd := f.expActual ex - f.expActual ey
  let rightShift := f.expActual ex - f.expActual ey
  let sum := FAddV1.align f ex ey mx my
  let carry := sum.getLsbD (f.mBits + 1)
  let resMan := FAddV1.resManOf f sum
  let alignRound := FAddV2.roundBitOf f my rightShift
  let alignSticky := FAddV2.stickyBitOf f my rightShift
  let roundBit := if carry then sum.getLsbD 0 else alignRound
  let stickyBit :=
    if carry then (alignSticky || alignRound) else alignSticky
  let increment := FAddV2.roundingLogic rm false
    roundBit stickyBit (resMan.getLsbD 0)
  let incNat := if increment then 1 else 0
  let resManAfterPlus :=
    BitVec.zeroExtend (f.mBits + 1) resMan
      + BitVec.ofNat (f.mBits + 1) incNat
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  let expAdj :=
    if carry || carryAfterPlus then
      f.expActual ex + BitVec.ofNat f.eBits 1
    else f.expActual ex
  let resExp := expAdj + BitVec.ofNat f.eBits f.bias
  have hfinish : FAddV2.finish f false ex ey mx my rm =
      f.pack (BitVec.ofNat 1 0) resExp resManFinal := rfl
  have hm1 : 1 ≤ f.mBits := hf.2
  have hQb := FAddV2.specQ_bounds f ex ey mx my hx1 hy1
  have hQlo : 2 ^ f.mBits ≤ Q := hQb.1
  have hQhi : Q < 2 ^ (f.mBits + 1) := hQb.2
  have hle : u + 1 ≤ FAddV2.specExpXY f ex ey mx my rm := by
    dsimp [FAddV2.specExpXY]
    exact Nat.le_add_right _ _
  have hnoV1 : Nat.log2 V - f.mBits + 1 ≤ 2 ^ f.eBits - 2 := by omega
  have hV1 := FAddV1_core f hf ex ey mx my hx1 hx2 hy1 hy2 hge hnoV1
  have hresManEq : resMan =
      BitVec.ofNat f.mBits (Q - 2 ^ f.mBits) := by
    have h := hV1.2
    simpa [resMan, sum, s, Q, u, K, V] using h
  have hpow2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
  have hQdiff_lt : Q - 2 ^ f.mBits < 2 ^ f.mBits := by omega
  have hresManToNat : resMan.toNat = Q - 2 ^ f.mBits := by
    rw [hresManEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hQdiff_lt]
  have hlsb : resMan.getLsbD 0 = decide (Q % 2 = 1) := by
    rw [hresManEq]
    exact FAddV2.ofNat_sub_getLsb_zero f hf Q hQlo hQhi
  have hQspec : Q = FAddV2.specQXY f ex ey mx my := rfl
  have hRspec : R = FAddV2.specRXY f ex ey mx my := rfl
  have huspec : u = FAddV2.specUXY f ex ey mx my := rfl
  have hgr := FAddV2.grs_eq f hf ex ey mx my hx1 hx2 hy1 hy2 hge
  have hroundBit : roundBit = decide (2 ^ (u - 1) ≤ R) := by
    simpa [roundBit, carry, alignRound, sum, s, rightShift, rd, u, R, V, K]
      using hgr.1
  have hstickyBit : stickyBit = decide (R % 2 ^ (u - 1) ≠ 0) := by
    simpa [stickyBit, carry, alignRound, alignSticky, sum, s, rightShift, rd,
      u, R, V, K] using hgr.2
  have hu_pos : 1 ≤ u := FAddV2.specU_pos f ex ey mx my
  have hRlt : R < 2 ^ u := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hincB : increment = FAddV2.roundIncrementBool rm Q R u := by
    dsimp [increment]
    rw [hroundBit, hstickyBit, hlsb]
    exact FAddV2.roundingLogic_grs rm Q R u hu_pos hRlt
  have hincNat : incNat = FAddV2.roundIncrement rm Q R u := by
    dsimp [incNat]
    rw [hincB]
    rfl
  let q' := Q + FAddV2.roundIncrement rm Q R u
  let carryAfterNat := if q' = 2 ^ (f.mBits + 1) then 1 else 0
  let specMant := if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits
  let specExp := u + 1 + carryAfterNat
  have hq' : q' = Q + incNat := by
    dsimp [q']
    rw [hincNat]
  have hincNat_le : incNat ≤ 1 := by
    dsimp [incNat]
    by_cases h : increment
    · simp [h]
    · simp [h]
  have hzeroExt : (BitVec.zeroExtend (f.mBits + 1) resMan).toNat =
      resMan.toNat := by
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hreslt : resMan.toNat < 2 ^ f.mBits := by
      rw [hresManToNat]
      exact hQdiff_lt
    have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
    rw [hpow2]
    omega
  have hofNat : (BitVec.ofNat (f.mBits + 1) incNat).toNat = incNat := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have hpowbig : 2 ≤ 2 ^ (f.mBits + 1) :=
      pow_two_ge_two (f.mBits + 1) (by omega)
    omega
  have hsumAfterLt : (BitVec.zeroExtend (f.mBits + 1) resMan).toNat +
      (BitVec.ofNat (f.mBits + 1) incNat).toNat < 2 ^ (f.mBits + 1) := by
    rw [hzeroExt, hofNat, hresManToNat]
    have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
    rw [hpow2]
    omega
  have hresManAfterToNat : resManAfterPlus.toNat =
      (Q - 2 ^ f.mBits) + incNat := by
    have hdef : resManAfterPlus =
        BitVec.zeroExtend (f.mBits + 1) resMan
          + BitVec.ofNat (f.mBits + 1) incNat := rfl
    rw [hdef, BitVec.toNat_add_of_lt hsumAfterLt, hzeroExt, hofNat, hresManToNat]
  have hcarryBit : carryAfterPlus = true ↔
      2 ^ f.mBits ≤ resManAfterPlus.toNat := by
    exact getLsbD_eq_true_iff_two_pow_le resManAfterPlus f.mBits
      resManAfterPlus.isLt
  have hq'le : q' ≤ 2 ^ (f.mBits + 1) := by
    rw [hq']
    have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
    omega
  have hcarryAfterIff : carryAfterPlus = true ↔
      q' = 2 ^ (f.mBits + 1) := by
    rw [hcarryBit, hresManAfterToNat]
    constructor
    · intro hle
      omega
    · intro heq
      omega
  have hcarryAfterDecide : carryAfterPlus =
      decide (q' = 2 ^ (f.mBits + 1)) := by
    apply Bool.eq_iff_iff.mpr
    simpa [decide_eq_true_eq] using hcarryAfterIff
  have hnotBoth : ¬ (carry = true ∧ carryAfterPlus = true) := by
    intro hboth
    have hci := FAddV2.carry_imp_q_lt f hf ex ey mx my hx1 hx2 hy1 hy2 hge rm
      (by simpa [carry, sum, s] using hboth.1)
    have hci' : Q + FAddV2.roundIncrement rm Q R u < 2 ^ (f.mBits + 1) := by
      rw [hQspec, hRspec, huspec]
      exact hci
    have hq'lt : q' < 2 ^ (f.mBits + 1) := by
      simpa [q'] using hci'
    have hqeq := hcarryAfterIff.mp hboth.2
    omega
  have hspecMant_XY : FAddV2.specMantXY f ex ey mx my rm = specMant := by
    rfl
  have hspecExp_XY : FAddV2.specExpXY f ex ey mx my rm = specExp := by
    rfl
  have hq'ge : 2 ^ f.mBits ≤ q' := by
    rw [hq']
    omega
  have hspecMant_lt : specMant < 2 ^ f.mBits := by
    dsimp [specMant]
    by_cases hq : q' = 2 ^ (f.mBits + 1)
    · rw [ite_eq_left hq]
      exact Nat.two_pow_pos _
    · rw [ite_eq_right hq]
      have hqlt : q' < 2 ^ (f.mBits + 1) := by omega
      omega
  have hresManFinalToNat : resManFinal.toNat = specMant := by
    by_cases hq : q' = 2 ^ (f.mBits + 1)
    · have hca : carryAfterPlus = true := hcarryAfterIff.mpr hq
      have hspec : specMant = 0 := by
        dsimp [specMant]
        simp [hq]
      rw [hspec]
      simp [resManFinal, hca]
    · have hca : carryAfterPlus = false := by
        rw [hcarryAfterDecide]
        simp [hq]
      have hspec : specMant = q' - 2 ^ f.mBits := by
        dsimp [specMant]
        simp [hq]
      rw [hspec]
      dsimp [resManFinal]
      simp only [hca, Bool.false_eq_true, ite_false]
      rw [BitVec.extractLsb'_toNat]
      simp only [Nat.shiftRight_zero]
      rw [hresManAfterToNat]
      have hval : (Q - 2 ^ f.mBits) + incNat = q' - 2 ^ f.mBits := by omega
      rw [hval]
      apply Nat.mod_eq_of_lt
      have hqlt : q' < 2 ^ (f.mBits + 1) := by omega
      omega
  have hManEq : resManFinal =
      BitVec.ofNat f.mBits (FAddV2.specMantXY f ex ey mx my rm) := by
    rw [hspecMant_XY]
    apply BitVec.toNat_inj.mp
    rw [hresManFinalToNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hspecMant_lt]

  have hifAfter : (if carryAfterPlus then (1 : Nat) else 0) =
      (if q' = 2 ^ (f.mBits + 1) then 1 else 0) := by
    rw [hcarryAfterDecide]
    by_cases hq : q' = 2 ^ (f.mBits + 1) <;> simp [hq]
  have hu1 : u + 1 = ex.toNat + (if carry then 1 else 0) := by
    have h := FAddV2.u_eq f hf ex ey mx my hx1 hx2 hy1 hy2 hge
    have h' : u = ex.toNat - 1 + (if carry then 1 else 0) := by
      simpa [u, K, V, carry, sum, s] using h
    rw [h']
    by_cases hc : carry = true
    · simp [hc]
      omega
    · have hcf : carry = false := by
        cases h : carry with
        | false => rfl
        | true => exact absurd h hc
      simp [hcf]
      omega
  have hcOR : (if (carry || carryAfterPlus) then (1 : Nat) else 0) =
      (if carry then 1 else 0) + (if carryAfterPlus then 1 else 0) := by
    by_cases hc : carry = true <;> by_cases hca : carryAfterPlus = true
    · exact absurd ⟨hc, hca⟩ hnotBoth
    · simp [hc, hca]
    · simp [hc, hca]
    · simp [hc, hca]
  have hEqExp : ex.toNat + (if (carry || carryAfterPlus) then 1 else 0) =
      specExp := by
    calc
      ex.toNat + (if (carry || carryAfterPlus) then 1 else 0)
          = ex.toNat + ((if carry then 1 else 0) +
              (if carryAfterPlus then 1 else 0)) := by rw [hcOR]
      _ = ex.toNat + ((if carry then 1 else 0) +
              (if q' = 2 ^ (f.mBits + 1) then 1 else 0)) := by rw [hifAfter]
      _ = (ex.toNat + (if carry then 1 else 0)) +
            (if q' = 2 ^ (f.mBits + 1) then 1 else 0) := (Nat.add_assoc _ _ _).symm
      _ = (u + 1) + (if q' = 2 ^ (f.mBits + 1) then 1 else 0) := by rw [← hu1]
      _ = specExp := by
        dsimp [specExp, carryAfterNat, q']
  have hspecExp_le : specExp ≤ 2 ^ f.eBits - 2 := by
    rw [← hspecExp_XY]
    exact hno
  have hnoC : ex.toNat + (if (carry || carryAfterPlus) then 1 else 0)
      ≤ 2 ^ f.eBits - 2 := by
    rw [hEqExp]
    exact hspecExp_le
  have hExpToNat : resExp.toNat =
      ex.toNat + (if (carry || carryAfterPlus) then 1 else 0) := by
    have h := resExp_toNat f hf ex (carry || carryAfterPlus)
      hx1 hx2 hnoC
    simpa [resExp, expAdj] using h
  have hspecExp_lt : specExp < 2 ^ f.eBits := by
    have hpowbig : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hf.1
    omega
  have hExpEq : resExp = BitVec.ofNat f.eBits specExp := by
    apply BitVec.toNat_inj.mp
    rw [hExpToNat, hEqExp, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hspecExp_lt]
  rw [hfinish, hExpEq, hManEq]
  unfold FAddV2.specXY
  rw [hspecExp_XY, hspecMant_XY]

/-- FAddV2 computes the exact sum rounded to the format in the selected
rounding mode, for positive normal inputs and non-overflowing results. -/
theorem FAddV2_correct (f : Format) (hf : f.Valid) :
    ∀ (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
      f.isPosNormal a →
      f.isPosNormal b →
      FAddV2.specExp f a b rm ≤ 2 ^ f.eBits - 2 →
      FAddV2 f a b rm tm = (FAddV2.spec f a b rm, Flags.zero) := by
  intro a b rm tm ha hb hno
  let expA := f.expField a
  let expB := f.expField b
  let manA := f.manField a
  let manB := f.manField b
  have hA1 : 1 ≤ expA.toNat := ha.2.1
  have hA2 : expA.toNat ≤ 2 ^ f.eBits - 2 := ha.2.2
  have hB1 : 1 ≤ expB.toNat := hb.2.1
  have hB2 : expB.toNat ≤ 2 ^ f.eBits - 2 := hb.2.2
  have hsign : (f.signField a).getLsbD 0 = false := by
    rw [ha.1]
    rfl
  by_cases hlt : expA < expB
  · have hge : expA.toNat ≤ expB.toNat := Nat.le_of_lt (BitVec.lt_def.mp hlt)
    have hltRaw : f.expField a < f.expField b := hlt
    have hnoSwap : FAddV2.specExpXY f expB expA manB manA rm ≤ 2 ^ f.eBits - 2 := by
      have h0 : FAddV2.specExpXY f expA expB manA manB rm ≤ 2 ^ f.eBits - 2 := by
        simpa [FAddV2.specExp, expA, expB, manA, manB] using hno
      simpa [FAddV2.specExpXY_swap f expA expB manA manB rm] using h0
    have hfin := FAddV2.finish_correct f hf expB expA manB manA
      hB1 hB2 hA1 hA2 hge rm hnoSwap
    have hmodel : FAddV2 f a b rm tm =
        (FAddV2.finish f false expB expA manB manA rm, Flags.zero) := by
      simp only [FAddV2, expA, expB, manA, manB]
      rw [hsign]
      simp [hltRaw]
    rw [hmodel, hfin]
    have hspec_eq : FAddV2.specXY f expB expA manB manA rm = FAddV2.spec f a b rm := by
      rw [FAddV2.specXY_swap f expB expA manB manA rm]
      rfl
    rw [hspec_eq]
  · have hnot : ¬ expA.toNat < expB.toNat := by
      intro h
      exact hlt (BitVec.lt_def.mpr h)
    have hge : expB.toNat ≤ expA.toNat := by omega
    have hnotRaw : ¬ (f.expField a < f.expField b) := hlt
    have hnoSame : FAddV2.specExpXY f expA expB manA manB rm ≤ 2 ^ f.eBits - 2 := by
      simpa [FAddV2.specExp, expA, expB, manA, manB] using hno
    have hfin := FAddV2.finish_correct f hf expA expB manA manB
      hA1 hA2 hB1 hB2 hge rm hnoSame
    have hmodel : FAddV2 f a b rm tm =
        (FAddV2.finish f false expA expB manA manB rm, Flags.zero) := by
      simp only [FAddV2, expA, expB, manA, manB]
      rw [hsign]
      simp [hnotRaw]
    rw [hmodel, hfin]
    rfl

end Fpu
