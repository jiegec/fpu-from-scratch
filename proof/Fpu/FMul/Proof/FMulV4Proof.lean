import Fpu.FMul.Impl.FMulV4
import Fpu.FMul.Spec.FMulV4Spec
import Fpu.FMul.Proof.FMulV3Proof
import Lean.Elab.Tactic.Omega

/-!
FMulV4 keeps the FMulV3 finite datapath and adds canonical special values
and overflow rounding.  The proof establishes the finite-result and special
value behavior and reduces correctness to the FMulV3 specification.
-/

set_option maxHeartbeats 2000000

namespace Fpu

private theorem pow_eBits_eq_two_bias_add_two_local (f : Format) (hf : f.Valid) :
    2 ^ f.eBits = 2 * f.bias + 2 := by
  have he2 : 2 ≤ f.eBits := hf.1
  have he1 : 1 ≤ f.eBits := by omega
  have h := pow_two_eq_two_mul_pred f.eBits he1
  have hb := Nat.one_le_two_pow (n := f.eBits - 1)
  unfold Format.bias
  omega

private theorem pow_eBits_add_one_eq_local (f : Format) (hf : f.Valid) :
    2 ^ (f.eBits + 1) = 4 * f.bias + 4 := by
  have h := pow_eBits_eq_two_bias_add_two_local f hf
  rw [Nat.pow_succ, h]
  omega

private theorem pow_two_intCast_mul_nat_local (w : Nat) (hw : 1 ≤ w) :
    ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
  have h := pow_two_eq_two_mul_pred w hw
  rw [h]
  simp [Int.natCast_mul]

private theorem zeroExtend_toNat_eq_local {w v : Nat} (h : w ≤ v) (x : BitVec w) :
    (BitVec.zeroExtend v x).toNat = x.toNat := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  calc
    x.toNat < 2 ^ w := x.isLt
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) h

private theorem toInt_ofNat_small_local {w d : Nat} (hw : 2 ≤ w)
    (hd : d < 2 ^ (w - 1)) :
    (BitVec.ofNat w d).toInt = (d : Int) := by
  rw [BitVec.toInt_ofNat']
  have hpow := pow_two_intCast_mul_nat_local w (by omega : 1 ≤ w)
  have hd' : (d : Int) < ((2 ^ (w - 1) : Nat) : Int) := by
    exact_mod_cast hd
  have hd0 : (0 : Int) ≤ d := by exact_mod_cast Nat.zero_le d
  apply Int.bmod_eq_of_le_mul_two
  · rw [hpow]
    omega
  · rw [hpow]
    omega

private theorem toInt_add_of_range_local {w : Nat} (hw : 1 ≤ w)
    (x y : BitVec w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < ((2 ^ (w - 1) : Nat) : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat_local w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat_local w hw
    rw [hpow]
    omega

private theorem eMin_eq_local (f : Format) : f.eMin = 1 - (f.bias : Int) := rfl

private theorem toInt_ofInt_of_range_local {w : Nat} (hw : 1 ≤ w) (x : Int)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x)
    (hhi : x < ((2 ^ (w - 1) : Nat) : Int)) :
    (BitVec.ofInt w x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two
  · have hpow := pow_two_intCast_mul_nat_local w hw
    rw [hpow]
    omega
  · have hpow := pow_two_intCast_mul_nat_local w hw
    rw [hpow]
    omega

private theorem mantAfterPlus_toNat_local (f : Format) (r : BitVec f.mBits)
    (inc : Bool) :
    (FMulV2.mantAfterPlus f r inc).toNat =
      r.toNat + (if inc then 1 else 0) := by
  unfold FMulV2.mantAfterPlus
  let x := BitVec.zeroExtend (f.mBits + 1) r
  let y := BitVec.ofNat (f.mBits + 1) (if inc then 1 else 0)
  have hze : x.toNat = r.toNat := by
    dsimp [x]
    apply zeroExtend_toNat_eq_local
    omega
  have hy : y.toNat = (if inc then 1 else 0) := by
    dsimp [y]
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    cases inc <;> simp [Nat.two_pow_pos]
  have hlt : r.toNat + (if inc then 1 else 0) < 2 ^ (f.mBits + 1) := by
    have hr := r.isLt
    have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
      rw [Nat.pow_succ, Nat.mul_comm]
    cases inc <;> simp <;> omega
  have hsumlt : x.toNat + y.toNat < 2 ^ (f.mBits + 1) := by
    rw [hze, hy]
    exact hlt
  change (x + y).toNat = _
  rw [BitVec.toNat_add_of_lt hsumlt, hze, hy]

theorem FMulV4.expAfterPlus_toInt_normal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnormal : f.eMin ≤ FMulV3.specK f a b) :
    (FMulV4.finiteOf f (FMulV3.specSign f a b)
      (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt =
      FMulV3.specExpInt f a b rm - (f.bias : Int) := by
  let sign := FMulV3.specSign f a b
  let A := FMulV3.manActualOf f (f.expField a) (f.manField a)
  let B := FMulV3.manActualOf f (f.expField b) (f.manField b)
  let EA := FMulV3.expActualOf f (f.expField a) (f.manField a)
  let EB := FMulV3.expActualOf f (f.expField b) (f.manField b)
  let mul := FMulV3.mulOf f A B
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let expMul := FMulV3.expMulOf f EA EB
  let resMan3 := FMulV2.resManOf f mul
  let round3 := FMulV2.roundBitOf f mul
  let sticky3 := FMulV2.stickyBitOf f mul
  let expMulAdj := FMulV3.expMulAdjOf f carry expMul
  let M := FMulV3.specM f a b
  let Eexp := FMulV3.specE f a b
  let L := Nat.log2 M
  let u := L - f.mBits
  let Q := M / 2 ^ u
  let R := M % 2 ^ u
  let K := FMulV3.specK f a b
  have he2 : 2 ≤ f.eBits := hf.1
  have hm1 : 1 ≤ f.mBits := hf.2
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowE1 := pow_eBits_add_one_eq_local f hf
  -- normalized operands
  have hAnorm : A.toNat = FMulV3.normMan f (f.expField a) (f.manField a) :=
    FMulV3.manActualOf_toNat f hf (f.expField a) (f.manField a)
  have hBnorm : B.toNat = FMulV3.normMan f (f.expField b) (f.manField b) :=
    FMulV3.manActualOf_toNat f hf (f.expField b) (f.manField b)
  have hAb := FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)
  have hBb := FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)
  have hAlo : 2 ^ f.mBits ≤ A.toNat := by rw [hAnorm]; exact hAb.1
  have hAhi : A.toNat < 2 ^ (f.mBits + 1) := by rw [hAnorm]; exact hAb.2
  have hBlo : 2 ^ f.mBits ≤ B.toNat := by rw [hBnorm]; exact hBb.1
  have hBhi : B.toNat < 2 ^ (f.mBits + 1) := by rw [hBnorm]; exact hBb.2
  have hM_eq : M = A.toNat * B.toNat := by
    change FMulV3.specM f a b = A.toNat * B.toNat
    unfold FMulV3.specM
    rw [← hAnorm, ← hBnorm]
  have hMge : 2 ^ (2 * f.mBits) ≤ M := by
    rw [hM_eq]
    calc
      2 ^ (2 * f.mBits) = 2 ^ f.mBits * 2 ^ f.mBits := by
        rw [show 2 * f.mBits = f.mBits + f.mBits by omega, Nat.pow_add]
      _ ≤ A.toNat * B.toNat := Nat.mul_le_mul hAlo hBlo
  have hMlt : M < 2 ^ (2 * f.mBits + 2) := by
    rw [hM_eq]
    have hprod := Nat.mul_lt_mul'' hAhi hBhi
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) =
        2 ^ (2 * f.mBits + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    omega
  have hMne : M ≠ 0 := by
    have hpos : 0 < 2 ^ (2 * f.mBits) := Nat.two_pow_pos _
    omega
  have hLge : 2 * f.mBits ≤ L := by
    have h := (Nat.le_log2 hMne).mpr hMge
    simpa [L] using h
  have hLogM : 2 ^ L ≤ M ∧ M < 2 ^ (L + 1) :=
    (Nat.log2_eq_iff hMne).mp rfl
  have hQlo : 2 ^ f.mBits ≤ Q := by
    dsimp [Q]
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos u)]
    have hpow : 2 ^ f.mBits * 2 ^ u = 2 ^ L := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [u]
      omega
    rw [hpow]
    exact hLogM.1
  have hQhi : Q < 2 ^ (f.mBits + 1) := by
    dsimp [Q]
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ u * 2 ^ (f.mBits + 1) = 2 ^ (L + 1) := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [u]
      omega
    rw [hpow]
    exact hLogM.2
  have hRlt : R < 2 ^ u := Nat.mod_lt M (Nat.two_pow_pos u)
  have hLogSub : (L - 2 * f.mBits : Nat) = (if carry then 1 else 0) := by
    have hL' : L = 2 * f.mBits + (if carry then 1 else 0) := by
      dsimp [L]
      rw [hM_eq]
      exact FMulV3.mulOf_log2 f A B hAlo hAhi hBlo hBhi
    rw [hL']
    by_cases hc : carry = true <;> simp [hc]
  have hLogSubInt : ((L - 2 * f.mBits : Nat) : Int) =
      (if carry then (1 : Int) else 0) := by
    rw [hLogSub]
    by_cases hc : carry = true <;> simp [hc]
  have hLogSubInt' : (L : Int) - 2 * (f.mBits : Int) =
      (if carry then (1 : Int) else 0) := by
    have hcast : ((L - 2 * f.mBits : Nat) : Int) =
        (L : Int) - 2 * (f.mBits : Int) := by
      have hsub := Int.ofNat_sub (m := 2 * f.mBits) (n := L) hLge
      simpa [Int.natCast_mul] using hsub
    rw [← hcast]
    exact hLogSubInt
  have hu_eq : u = f.mBits + (if carry then 1 else 0) := by
    dsimp [u]
    omega
  have hu1 : 1 ≤ u := by
    rw [hu_eq]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  -- exponent arithmetic
  have hEA : EA.toInt = FMulV3.normExp f (f.expField a) (f.manField a) :=
    FMulV3.expActualOf_toInt f hf hmb a ha
  have hEB : EB.toInt = FMulV3.normExp f (f.expField b) (f.manField b) :=
    FMulV3.expActualOf_toInt f hf hmb b hb
  have hEAb := FMulV3.normExp_bounds f hf hmb a ha
  have hEBb := FMulV3.normExp_bounds f hf hmb b hb
  have hEmul_toInt : expMul.toInt = Eexp := by
    dsimp [expMul, Eexp, FMulV3.specE]
    rw [FMulV3.expMulOf_toInt f hf hmb EA EB
      (by rw [hEA]; exact hEAb.1)
      (by rw [hEA]; exact hEAb.2)
      (by rw [hEB]; exact hEBb.1)
      (by rw [hEB]; exact hEBb.2), hEA, hEB]
  have hElow : 2 * (f.eMin - (f.mBits : Int)) ≤ Eexp := by
    dsimp [Eexp, FMulV3.specE]
    omega
  have hEhi : Eexp ≤ 2 * (f.bias : Int) := by
    dsimp [Eexp, FMulV3.specE]
    omega
  have hAdj : expMulAdj.toInt =
      expMul.toInt + (if carry then (1 : Int) else 0) :=
    FMulV3.expMulAdjOf_toInt f hf hmb carry expMul
      (by rw [hEmul_toInt]; exact hElow)
      (by rw [hEmul_toInt]; exact hEhi)
  have hK : expMulAdj.toInt = K := by
    change expMulAdj.toInt = Eexp + ((L : Int) - 2 * (f.mBits : Int))
    rw [hAdj, hEmul_toInt, hLogSubInt']
  have hKlow : 2 * (f.eMin - (f.mBits : Int)) ≤ K := by
    rw [← hK, hAdj, hEmul_toInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  -- step-3 significand and round bits
  have hres3 : resMan3.toNat = Q - 2 ^ f.mBits := by
    have h := FMulV3.resMan3_toNat f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [resMan3, Q, u, L] using h
  have hround3 : round3 =
      decide (2 ^ (u - 1) ≤ R) := by
    have h := FMulV3.roundBit3_eq f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [round3, R, u, L] using h
  have hsticky3 : sticky3 =
      decide (R % 2 ^ (u - 1) ≠ 0) := by
    have h := FMulV3.stickyBit3_eq f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [sticky3, R, u, L] using h
  have hlsb3 : resMan3.getLsbD 0 = decide (Q % 2 = 1) := by
    have h := FMulV3.resMan3_lsb_eq f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [resMan3, Q, u, L] using h
  have hsubBool : FMulV3.outputSubnormalOf f expMulAdj =
      decide (K < f.eMin) := by
    unfold FMulV3.outputSubnormalOf
    rw [hK]

  -- ------------------------------------------------------------------
  have hnormal' : f.eMin ≤ FMulV3.specK f a b := hnormal
  have hKnot : ¬ K < f.eMin := by omega
  have hsubfalse : FMulV3.outputSubnormalOf f expMulAdj = false := by
    rw [hsubBool]
    simp [hKnot]
  have hspecS : FMulV3.specS f a b = u := by
    unfold FMulV3.specS
    simp only [hnormal', ite_true]
    rfl
  have hspecQ : FMulV3.specQ f a b = Q := by
    unfold FMulV3.specQ
    rw [hspecS]
  have hspecR : FMulV3.specR f a b = R := by
    unfold FMulV3.specR
    rw [hspecS]
  let incBool := FAddV2.roundingLogic rm sign round3 sticky3
    (resMan3.getLsbD 0)
  let after := FMulV2.mantAfterPlus f resMan3 incBool
  let carryAfter := after.getLsbD f.mBits
  let q' := Q + FAddV3.roundIncrement rm sign Q R u
  have hincBool : incBool =
      FAddV3.roundIncrementBool rm sign Q R u := by
    dsimp [incBool]
    rw [hround3, hsticky3, hlsb3]
    exact FAddV2.roundingLogic_grs_signed rm sign Q R u hu1 hRlt
  have hincNat : (if incBool then 1 else 0) =
      FAddV3.roundIncrement rm sign Q R u := by
    unfold FAddV3.roundIncrement
    rw [hincBool]
  have hspecQAfter : FMulV3.specQAfter f a b rm = q' := by
    unfold FMulV3.specQAfter
    rw [hspecQ, hspecR, hspecS]
  have hQ'lo : 2 ^ f.mBits ≤ q' := by
    have hinc := FMulV2.roundIncrement_le_one rm sign Q R u
    dsimp [q']; omega
  have hQ'le : q' ≤ 2 ^ (f.mBits + 1) := by
    have hinc := FMulV2.roundIncrement_le_one rm sign Q R u
    dsimp [q']; omega
  have hafter : after.toNat = q' - 2 ^ f.mBits := by
    have hm := mantAfterPlus_toNat_local f resMan3 incBool
    dsimp [after]
    rw [hm, hincNat, hres3]
    dsimp [q']
    omega
  have hcarryAfter : carryAfter = decide (q' = 2 ^ (f.mBits + 1)) := by
    have hafterlt : after.toNat < 2 ^ (f.mBits + 1) := by
      rw [hafter]
      omega
    have hbit := getLsbD_eq_true_iff_two_pow_le after f.mBits hafterlt
    have hiff : carryAfter = true ↔ q' = 2 ^ (f.mBits + 1) := by
      dsimp [carryAfter]
      rw [hbit, hafter]
      constructor
      · intro hle
        omega
      · intro heq
        rw [heq]
        have hpow : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact hiff

  have hKhi : K ≤ 2 * (f.bias : Int) + 1 := by
    rw [← hK, hAdj, hEmul_toInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  have hKloI : 1 - (f.bias : Int) ≤ K := by
    have h := hnormal
    rw [eMin_eq_local] at h
    exact h
  have hpowW : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
      2 * (f.bias : Int) + 2 := by
    rw [show f.eBits + 1 - 1 = f.eBits by omega]
    exact_mod_cast hpowE
  have hKhiForWidth : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤ K ∧
      K < ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
    rw [hpowW]
    constructor <;> omega
  let expShift := FMulV3.expMulAdjAfterShiftOf f false expMulAdj
  have hExpShiftInt : expShift.toInt = K := by
    dsimp [expShift]
    unfold FMulV3.expMulAdjAfterShiftOf
    simp only [Bool.false_eq_true, ite_false]
    rw [← hK]
    apply toInt_setWidth_eq (x := expMulAdj)
      (by omega : 1 ≤ f.eBits + 1) (by omega)
    · rw [hK]; exact hKhiForWidth.1
    · rw [hK]; exact hKhiForWidth.2
  have hKle2b_of_carry : carryAfter = true → K ≤ 2 * (f.bias : Int) := by
    intro hc
    by_cases hKmax : K = 2 * (f.bias : Int) + 1
    · exfalso
      have hKexp : K = Eexp + (if carry then (1 : Int) else 0) := by
        rw [← hK, hAdj, hEmul_toInt]
      have hcarry0true : carry = true := by
        by_cases hc0 : carry = true
        · exact hc0
        · have hcf0 : carry = false := Bool.eq_false_iff.mpr hc0
          have hEq : K = Eexp := by
            rw [hKexp, hcf0]
            simp
          have hEhi' := hEhi
          omega
      have hEqE : Eexp = 2 * (f.bias : Int) := by
        have h := hKmax
        rw [hKexp] at h
        simp [hcarry0true] at h
        omega
      have hL_eq : L = 2 * f.mBits + 1 := by
        have h := hLogSub
        have hcu : (if carry then 1 else 0) = 1 := by simp [hcarry0true]
        rw [hcu] at h
        omega
      have hu_eq' : u = f.mBits + 1 := by dsimp [u]; omega
      let a := 2 ^ (f.mBits + 1)
      have hAle : A.toNat ≤ a - 1 := by dsimp [a]; omega
      have hBle : B.toNat ≤ a - 1 := by dsimp [a]; omega
      have hMle : M ≤ (a - 1) * (a - 1) := by
        rw [hM_eq]
        exact Nat.mul_le_mul hAle hBle
      have ha_gt1 : 1 < a := by
        have h := pow_two_ge_two (f.mBits + 1) (by omega : 2 ≤ f.mBits + 1)
        dsimp [a]
        omega
      have hposm : 0 < a - 1 := by omega
      have hprodlt : (a - 1) * (a - 1) < a * (a - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega : a - 1 < a) hposm
      have hMltA : M < a * (a - 1) := by omega
      have hQlt : Q < a - 1 := by
        dsimp [Q, a]
        rw [hu_eq']
        exact Nat.div_lt_of_lt_mul hMltA
      have hinc := FMulV2.roundIncrement_le_one rm sign Q R u
      have hq'lt : q' < a := by dsimp [q']; omega
      have hnot : ¬ q' = a := by omega
      have hnot' : ¬ q' = 2 ^ (f.mBits + 1) := by simpa [a] using hnot
      have hcf : carryAfter = false := by
        rw [hcarryAfter]
        simp [hnot']
      simp [hcf] at hc
    · omega
  let KcInt : Int := if carryAfter then (1 : Int) else 0
  let J : Int := K + (f.bias : Int) + KcInt
  let expAfterPlus := FMulV3.expMulAdjAfterPlusOf f expShift carryAfter
  have hOne : (BitVec.ofNat (f.eBits + 1) 1).toInt = (1 : Int) := by
    apply toInt_ofNat_small_local (by omega)
    have hpow : 1 < 2 ^ f.eBits := by
      have h1 : 2 ^ 1 ≤ 2 ^ f.eBits :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact hpow
  have hExpAfterInt : expAfterPlus.toInt = J - (f.bias : Int) := by
    dsimp [expAfterPlus]
    unfold FMulV3.expMulAdjAfterPlusOf
    by_cases hc : carryAfter = true
    · simp only [hc, ite_true]
      have hKle := hKle2b_of_carry hc
      have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
          expShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt := by
        rw [hpowW, hExpShiftInt, hOne]
        omega
      have hhi : expShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt <
          ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
        rw [hpowW, hExpShiftInt, hOne]
        omega
      rw [toInt_add_of_range_local (by omega : 1 ≤ f.eBits + 1) _ _ hlo hhi,
        hExpShiftInt, hOne]
      dsimp [J, KcInt]
      simp [hc]
      omega
    · have hcf : carryAfter = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ite_false]
      rw [hExpShiftInt]
      dsimp [J, KcInt]
      simp [hcf]
  have hspecK_eq : FMulV3.specK f a b = K := rfl
  have hcarryIntEq : (if q' = 2 ^ (f.mBits + 1) then (1 : Int) else 0) =
      KcInt := by
    dsimp [KcInt]
    rw [hcarryAfter]
    by_cases hq : q' = 2 ^ (f.mBits + 1) <;> simp [hq]
  have hspecExpInt : FMulV3.specExpInt f a b rm = J := by
    unfold FMulV3.specExpInt
    simp only [hnormal', ite_true]
    rw [hspecQAfter, hspecK_eq, hcarryIntEq]
  have hExpDef : (FMulV4.finiteOf f (FMulV3.specSign f a b)
      (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus =
      expAfterPlus := by
    have hsubfalse_raw := hsubfalse
    dsimp only [expMulAdj, expMul, carry, mul, A, B, EA, EB] at hsubfalse_raw
    unfold FMulV4.finiteOf
    dsimp only
    simp only [hsubfalse_raw, Bool.false_eq_true, ite_false]
    rfl
  calc
    (FMulV4.finiteOf f (FMulV3.specSign f a b)
      (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt
        = expAfterPlus.toInt := by rw [hExpDef]
    _ = J - (f.bias : Int) := hExpAfterInt
    _ = FMulV3.specExpInt f a b rm - (f.bias : Int) := by
      rw [hspecExpInt]

theorem FMulV4.outputSubnormal_eq (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FMulV3.outputSubnormalOf f
      (FMulV3.expMulAdjOf f
        ((FMulV3.mulOf f
            (FMulV3.manActualOf f (f.expField a) (f.manField a))
            (FMulV3.manActualOf f (f.expField b) (f.manField b))).getLsbD
          (2 * f.mBits + 1))
        (FMulV3.expMulOf f
          (FMulV3.expActualOf f (f.expField a) (f.manField a))
          (FMulV3.expActualOf f (f.expField b) (f.manField b)))) = decide (FMulV3.specK f a b < f.eMin) := by
  let sign := FMulV3.specSign f a b
  let A := FMulV3.manActualOf f (f.expField a) (f.manField a)
  let B := FMulV3.manActualOf f (f.expField b) (f.manField b)
  let EA := FMulV3.expActualOf f (f.expField a) (f.manField a)
  let EB := FMulV3.expActualOf f (f.expField b) (f.manField b)
  let mul := FMulV3.mulOf f A B
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let expMul := FMulV3.expMulOf f EA EB
  let resMan3 := FMulV2.resManOf f mul
  let round3 := FMulV2.roundBitOf f mul
  let sticky3 := FMulV2.stickyBitOf f mul
  let expMulAdj := FMulV3.expMulAdjOf f carry expMul
  let M := FMulV3.specM f a b
  let Eexp := FMulV3.specE f a b
  let L := Nat.log2 M
  let u := L - f.mBits
  let Q := M / 2 ^ u
  let R := M % 2 ^ u
  let K := FMulV3.specK f a b
  have he2 : 2 ≤ f.eBits := hf.1
  have hm1 : 1 ≤ f.mBits := hf.2
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowE1 := pow_eBits_add_one_eq_local f hf
  -- normalized operands
  have hAnorm : A.toNat = FMulV3.normMan f (f.expField a) (f.manField a) :=
    FMulV3.manActualOf_toNat f hf (f.expField a) (f.manField a)
  have hBnorm : B.toNat = FMulV3.normMan f (f.expField b) (f.manField b) :=
    FMulV3.manActualOf_toNat f hf (f.expField b) (f.manField b)
  have hAb := FMulV3.normMan_bounds f hf (f.expField a) (f.manField a)
  have hBb := FMulV3.normMan_bounds f hf (f.expField b) (f.manField b)
  have hAlo : 2 ^ f.mBits ≤ A.toNat := by rw [hAnorm]; exact hAb.1
  have hAhi : A.toNat < 2 ^ (f.mBits + 1) := by rw [hAnorm]; exact hAb.2
  have hBlo : 2 ^ f.mBits ≤ B.toNat := by rw [hBnorm]; exact hBb.1
  have hBhi : B.toNat < 2 ^ (f.mBits + 1) := by rw [hBnorm]; exact hBb.2
  have hM_eq : M = A.toNat * B.toNat := by
    change FMulV3.specM f a b = A.toNat * B.toNat
    unfold FMulV3.specM
    rw [← hAnorm, ← hBnorm]
  have hMge : 2 ^ (2 * f.mBits) ≤ M := by
    rw [hM_eq]
    calc
      2 ^ (2 * f.mBits) = 2 ^ f.mBits * 2 ^ f.mBits := by
        rw [show 2 * f.mBits = f.mBits + f.mBits by omega, Nat.pow_add]
      _ ≤ A.toNat * B.toNat := Nat.mul_le_mul hAlo hBlo
  have hMlt : M < 2 ^ (2 * f.mBits + 2) := by
    rw [hM_eq]
    have hprod := Nat.mul_lt_mul'' hAhi hBhi
    have hpow : 2 ^ (f.mBits + 1) * 2 ^ (f.mBits + 1) =
        2 ^ (2 * f.mBits + 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    omega
  have hMne : M ≠ 0 := by
    have hpos : 0 < 2 ^ (2 * f.mBits) := Nat.two_pow_pos _
    omega
  have hLge : 2 * f.mBits ≤ L := by
    have h := (Nat.le_log2 hMne).mpr hMge
    simpa [L] using h
  have hLogM : 2 ^ L ≤ M ∧ M < 2 ^ (L + 1) :=
    (Nat.log2_eq_iff hMne).mp rfl
  have hQlo : 2 ^ f.mBits ≤ Q := by
    dsimp [Q]
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos u)]
    have hpow : 2 ^ f.mBits * 2 ^ u = 2 ^ L := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [u]
      omega
    rw [hpow]
    exact hLogM.1
  have hQhi : Q < 2 ^ (f.mBits + 1) := by
    dsimp [Q]
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ u * 2 ^ (f.mBits + 1) = 2 ^ (L + 1) := by
      rw [← Nat.pow_add]
      congr 1
      dsimp [u]
      omega
    rw [hpow]
    exact hLogM.2
  have hRlt : R < 2 ^ u := Nat.mod_lt M (Nat.two_pow_pos u)
  have hLogSub : (L - 2 * f.mBits : Nat) = (if carry then 1 else 0) := by
    have hL' : L = 2 * f.mBits + (if carry then 1 else 0) := by
      dsimp [L]
      rw [hM_eq]
      exact FMulV3.mulOf_log2 f A B hAlo hAhi hBlo hBhi
    rw [hL']
    by_cases hc : carry = true <;> simp [hc]
  have hLogSubInt : ((L - 2 * f.mBits : Nat) : Int) =
      (if carry then (1 : Int) else 0) := by
    rw [hLogSub]
    by_cases hc : carry = true <;> simp [hc]
  have hLogSubInt' : (L : Int) - 2 * (f.mBits : Int) =
      (if carry then (1 : Int) else 0) := by
    have hcast : ((L - 2 * f.mBits : Nat) : Int) =
        (L : Int) - 2 * (f.mBits : Int) := by
      have hsub := Int.ofNat_sub (m := 2 * f.mBits) (n := L) hLge
      simpa [Int.natCast_mul] using hsub
    rw [← hcast]
    exact hLogSubInt
  have hu_eq : u = f.mBits + (if carry then 1 else 0) := by
    dsimp [u]
    omega
  have hu1 : 1 ≤ u := by
    rw [hu_eq]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  -- exponent arithmetic
  have hEA : EA.toInt = FMulV3.normExp f (f.expField a) (f.manField a) :=
    FMulV3.expActualOf_toInt f hf hmb a ha
  have hEB : EB.toInt = FMulV3.normExp f (f.expField b) (f.manField b) :=
    FMulV3.expActualOf_toInt f hf hmb b hb
  have hEAb := FMulV3.normExp_bounds f hf hmb a ha
  have hEBb := FMulV3.normExp_bounds f hf hmb b hb
  have hEmul_toInt : expMul.toInt = Eexp := by
    dsimp [expMul, Eexp, FMulV3.specE]
    rw [FMulV3.expMulOf_toInt f hf hmb EA EB
      (by rw [hEA]; exact hEAb.1)
      (by rw [hEA]; exact hEAb.2)
      (by rw [hEB]; exact hEBb.1)
      (by rw [hEB]; exact hEBb.2), hEA, hEB]
  have hElow : 2 * (f.eMin - (f.mBits : Int)) ≤ Eexp := by
    dsimp [Eexp, FMulV3.specE]
    omega
  have hEhi : Eexp ≤ 2 * (f.bias : Int) := by
    dsimp [Eexp, FMulV3.specE]
    omega
  have hAdj : expMulAdj.toInt =
      expMul.toInt + (if carry then (1 : Int) else 0) :=
    FMulV3.expMulAdjOf_toInt f hf hmb carry expMul
      (by rw [hEmul_toInt]; exact hElow)
      (by rw [hEmul_toInt]; exact hEhi)
  have hK : expMulAdj.toInt = K := by
    change expMulAdj.toInt = Eexp + ((L : Int) - 2 * (f.mBits : Int))
    rw [hAdj, hEmul_toInt, hLogSubInt']
  have hKlow : 2 * (f.eMin - (f.mBits : Int)) ≤ K := by
    rw [← hK, hAdj, hEmul_toInt]
    by_cases hc : carry = true <;> simp [hc] <;> omega
  -- step-3 significand and round bits
  have hres3 : resMan3.toNat = Q - 2 ^ f.mBits := by
    have h := FMulV3.resMan3_toNat f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [resMan3, Q, u, L] using h
  have hround3 : round3 =
      decide (2 ^ (u - 1) ≤ R) := by
    have h := FMulV3.roundBit3_eq f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [round3, R, u, L] using h
  have hsticky3 : sticky3 =
      decide (R % 2 ^ (u - 1) ≠ 0) := by
    have h := FMulV3.stickyBit3_eq f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [sticky3, R, u, L] using h
  have hlsb3 : resMan3.getLsbD 0 = decide (Q % 2 = 1) := by
    have h := FMulV3.resMan3_lsb_eq f hf A B hAlo hAhi hBlo hBhi
    rw [← hM_eq] at h
    simpa [resMan3, Q, u, L] using h
  have hsubBool : FMulV3.outputSubnormalOf f expMulAdj =
      decide (K < f.eMin) := by
    unfold FMulV3.outputSubnormalOf
    rw [hK]
  exact hsubBool

private theorem subnormalFinalExp_toInt_le (f : Format) (hf : f.Valid)
    (expMulAdj : BitVec (f.eBits + 2)) (carry : Bool) :
    (FMulV3.expMulAdjAfterPlusOf f
      (FMulV3.expMulAdjAfterShiftOf f true expMulAdj) carry).toInt ≤
      1 - (f.bias : Int) := by
  have he2 : 2 ≤ f.eBits := hf.1
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowEI : ((2 ^ f.eBits : Nat) : Int) = 2 * (f.bias : Int) + 2 := by
    exact_mod_cast hpowE
  let expShift := FMulV3.expMulAdjAfterShiftOf f true expMulAdj
  have hShift : expShift.toInt = -(f.bias : Int) := by
    dsimp [expShift]
    change (BitVec.ofInt (f.eBits + 1) (-(f.bias : Int))).toInt =
      -(f.bias : Int)
    have hw : 1 ≤ f.eBits + 1 := by omega
    have hw_eq : f.eBits + 1 - 1 = f.eBits := by omega
    apply toInt_ofInt_of_range_local (w := f.eBits + 1) hw _ _ _
    · rw [hw_eq, hpowEI]
      omega
    · rw [hw_eq, hpowEI]
      omega
  unfold FMulV3.expMulAdjAfterPlusOf
  by_cases hc : carry = true
  · simp only [hc, ite_true]
    have hOne : (BitVec.ofNat (f.eBits + 1) 1).toInt = (1 : Int) := by
      apply toInt_ofNat_small_local (by omega)
      have hpow : 1 < 2 ^ f.eBits := by
        have h1 : 2 ^ 1 ≤ 2 ^ f.eBits :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact hpow
    have hpowW : ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) =
        2 * (f.bias : Int) + 2 := by
      rw [show f.eBits + 1 - 1 = f.eBits by omega]
      exact hpowEI
    have hlo : -((2 ^ (f.eBits + 1 - 1) : Nat) : Int) ≤
        expShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt := by
      rw [hpowW, hShift, hOne]
      omega
    have hhi : expShift.toInt + (BitVec.ofNat (f.eBits + 1) 1).toInt <
        ((2 ^ (f.eBits + 1 - 1) : Nat) : Int) := by
      rw [hpowW, hShift, hOne]
      omega
    rw [toInt_add_of_range_local (by omega : 1 ≤ f.eBits + 1) _ _ hlo hhi,
      hShift, hOne]
    omega
  · have hcf : carry = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ite_false]
    change expShift.toInt ≤ 1 - (f.bias : Int)
    rw [hShift]
    omega

theorem FMulV4.expAfterPlus_toInt_subnormal (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hsub : FMulV3.specK f a b < f.eMin) :
    (FMulV4.finiteOf f (FMulV3.specSign f a b)
      (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt ≤
      1 - (f.bias : Int) := by
  have hbool : FMulV3.outputSubnormalOf f
      (FMulV3.expMulAdjOf f
        ((FMulV3.mulOf f
            (FMulV3.manActualOf f (f.expField a) (f.manField a))
            (FMulV3.manActualOf f (f.expField b) (f.manField b))).getLsbD
          (2 * f.mBits + 1))
        (FMulV3.expMulOf f
          (FMulV3.expActualOf f (f.expField a) (f.manField a))
          (FMulV3.expActualOf f (f.expField b) (f.manField b)))) = true := by
    rw [FMulV4.outputSubnormal_eq f hf hmb a b ha hb]
    simp [hsub]
  unfold FMulV4.finiteOf
  dsimp only
  simp only [hbool, ite_true]
  exact subnormalFinalExp_toInt_le f hf _ _

theorem FMulV4.finiteResult_eq_finish_no_overflow (f : Format) (_hf : f.Valid)
    (_hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (_ha : f.isFiniteNonzero a) (_hb : f.isFiniteNonzero b)
    (hov : ¬ f.eMax <
      (FMulV4.finiteOf f (FMulV3.specSign f a b)
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt) :
    FMulV4.finiteResult f (FMulV3.specSign f a b)
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm =
      FMulV3.finish f (FMulV3.specSign f a b)
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm := by
  unfold FMulV4.finiteResult
  dsimp only
  rw [ite_eq_right hov]
  unfold FMulV3.finish FMulV4.finiteOf
  dsimp only

theorem FMulV4.finiteResult_eq_overflow (f : Format) (hf : f.Valid)
    (hmb : f.mBits < f.bias)
    (a b : BitVec f.width) (rm : RoundingMode)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hnormal : f.eMin ≤ FMulV3.specK f a b)
    (hovspec : ((2 ^ f.eBits - 2 : Nat) : Int) < FMulV3.specExpInt f a b rm) :
    FMulV4.finiteResult f (FMulV3.specSign f a b)
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm =
      FAddV4.overflowResult f (FMulV3.specSign f a b) rm := by
  have hrel := FMulV4.expAfterPlus_toInt_normal f hf hmb a b rm ha hb hnormal
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hpowMinus2 : ((2 ^ f.eBits - 2 : Nat) : Int) = 2 * (f.bias : Int) := by
    have hge := pow_two_ge_two f.eBits hf.1
    have hsubI := Int.ofNat_sub (m := 2) (n := 2 ^ f.eBits)
      (by omega : 2 ≤ 2 ^ f.eBits)
    have hcast : ((2 ^ f.eBits : Nat) : Int) =
        2 * (f.bias : Int) + 2 := by exact_mod_cast hpowE
    rw [hsubI, hcast]
    omega
  have hov : f.eMax <
      (FMulV4.finiteOf f (FMulV3.specSign f a b)
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt := by
    rw [hrel]
    rw [hpowMinus2] at hovspec
    have heMax : f.eMax = (f.bias : Int) := rfl
    rw [heMax]
    omega
  unfold FMulV4.finiteResult
  dsimp only
  rw [ite_eq_left hov]

private theorem isFiniteNonzero_of_not_special (f : Format) (x : BitVec f.width)
    (hnan : f.isNaN x = false) (hinf : f.isInf x = false)
    (hzero : f.isZero x = false) :
    f.isFiniteNonzero x := by
  by_cases hall : (f.expField x).toNat = 2 ^ f.eBits - 1
  · by_cases hm0 : (f.manField x).toNat = 0
    · have h : f.isInf x = true := by
        unfold Format.isInf
        simp [hall, hm0]
      simp [hinf] at h
    · have h : f.isNaN x = true := by
        unfold Format.isNaN
        simp [hall, hm0]
      simp [hnan] at h
  · by_cases hz : (f.expField x).toNat = 0
    · by_cases h0 : (f.manField x).toNat = 0
      · have h : f.isZero x = true := by
          unfold Format.isZero
          simp [hz, h0]
        simp [hzero] at h
      · have hall0 : (0 : Nat) ≠ 2 ^ f.eBits - 1 := by
          simpa [hz] using hall
        unfold Format.isFiniteNonzero
        rw [hz]
        exact ⟨hall0, Or.inr h0⟩
    · unfold Format.isFiniteNonzero
      simp [hall, hz]

private theorem bool_or_eq_false_left {a b : Bool} (h : (a || b) = false) :
    a = false := by
  by_cases ha : a = true
  · have h2 : (a || b) = true := by simp [ha]
    rw [h] at h2
    exact Bool.noConfusion h2
  · exact Bool.eq_false_iff.mpr ha

private theorem bool_or_eq_false_right {a b : Bool} (h : (a || b) = false) :
    b = false := by
  by_cases hb : b = true
  · have h2 : (a || b) = true := by simp [hb]
    rw [h] at h2
    exact Bool.noConfusion h2
  · exact Bool.eq_false_iff.mpr hb

theorem FMulV4.select_eq (f : Format) (a b : BitVec f.width)
    (sign : Bool) (rm : RoundingMode)
    (finite finiteSpec : BitVec f.width)
    (hsign : sign = FMulV3.specSign f a b)
    (hfinite : f.isFiniteNonzero a → f.isFiniteNonzero b →
      finite = finiteSpec) :
    FMulV4.select f a b sign rm finite =
      FMulV4.selectSpec f a b rm finiteSpec := by
  unfold FMulV4.select FMulV4.selectSpec
  dsimp only
  rw [hsign]
  by_cases c1 : (f.isNaN a || f.isNaN b) = true
  · simp [c1]
  · have c1f : (f.isNaN a || f.isNaN b) = false :=
      Bool.eq_false_iff.mpr c1
    by_cases c2 : ((f.isZero a && f.isInf b) ||
        (f.isInf a && f.isZero b)) = true
    · simp [c1f, c2]
    · have c2f : ((f.isZero a && f.isInf b) ||
          (f.isInf a && f.isZero b)) = false :=
        Bool.eq_false_iff.mpr c2
      by_cases c3 : (f.isInf a || f.isInf b) = true
      · simp [c1f, c2f, c3]
      · have c3f : (f.isInf a || f.isInf b) = false :=
          Bool.eq_false_iff.mpr c3
        by_cases c4 : (f.isZero a || f.isZero b) = true
        · simp [c1f, c2f, c3f, c4]
        · have c4f : (f.isZero a || f.isZero b) = false :=
            Bool.eq_false_iff.mpr c4
          simp only [c1f, c2f, c3f, c4f, Bool.false_eq_true, ite_false]
          apply hfinite
          · have hna : f.isNaN a = false := bool_or_eq_false_left c1f
            have hnb : f.isNaN b = false := bool_or_eq_false_right c1f
            have hia : f.isInf a = false := bool_or_eq_false_left c3f
            have hza : f.isZero a = false := bool_or_eq_false_left c4f
            exact isFiniteNonzero_of_not_special f a hna hia hza
          · have hnb : f.isNaN b = false := bool_or_eq_false_right c1f
            have hib : f.isInf b = false := bool_or_eq_false_right c3f
            have hzb : f.isZero b = false := bool_or_eq_false_right c4f
            exact isFiniteNonzero_of_not_special f b hnb hib hzb

private theorem pow_eBits_minus_two_eq_local (f : Format) (hf : f.Valid) :
    ((2 ^ f.eBits - 2 : Nat) : Int) = 2 * (f.bias : Int) := by
  have hpowE := pow_eBits_eq_two_bias_add_two_local f hf
  have hge := pow_two_ge_two f.eBits hf.1
  have hsubI := Int.ofNat_sub (m := 2) (n := 2 ^ f.eBits)
    (by omega : 2 ≤ 2 ^ f.eBits)
  have hcast : ((2 ^ f.eBits : Nat) : Int) =
      2 * (f.bias : Int) + 2 := by exact_mod_cast hpowE
  rw [hsubI, hcast]
  omega

theorem FMulV4_correct : FMulV4_correct_statement := by
  unfold FMulV4_correct_statement
  intro f hf hmb a b rm tm
  let sign := FMulV3.specSign f a b
  let finite := FMulV4.finiteResult f sign
    (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm
  let finiteSpec := FMulV4.finiteSpec f a b rm
  have hfinite : f.isFiniteNonzero a → f.isFiniteNonzero b →
      finite = finiteSpec := by
    intro ha hb
    have he2 : 2 ≤ f.eBits := hf.1
    have hpm := pow_eBits_minus_two_eq_local f hf
    by_cases hnormal : f.eMin ≤ FMulV3.specK f a b
    · by_cases hovspec : ((2 ^ f.eBits - 2 : Nat) : Int) <
          FMulV3.specExpInt f a b rm
      · have hfin := FMulV4.finiteResult_eq_overflow f hf hmb a b rm ha hb
          hnormal hovspec
        change FMulV4.finiteResult f (FMulV3.specSign f a b)
          (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm =
          FMulV4.finiteSpec f a b rm
        rw [hfin]
        unfold FMulV4.finiteSpec
        rw [ite_eq_left hovspec]
      · have hrel := FMulV4.expAfterPlus_toInt_normal f hf hmb a b rm ha hb
          hnormal
        have hleInt : FMulV3.specExpInt f a b rm ≤
            ((2 ^ f.eBits - 2 : Nat) : Int) := by
          have h := hovspec
          rw [hpm] at h
          omega
        have hov : ¬ f.eMax <
            (FMulV4.finiteOf f (FMulV3.specSign f a b)
              (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt := by
          rw [hrel]
          have heMax : f.eMax = (f.bias : Int) := rfl
          rw [heMax]
          omega
        have hfinV3 := FMulV4.finiteResult_eq_finish_no_overflow f hf hmb a b rm
          ha hb hov
        have hnonneg : 0 ≤ FMulV3.specExpInt f a b rm := by
          unfold FMulV3.specExpInt
          rw [ite_eq_left hnormal]
          have h := hnormal
          rw [eMin_eq_local] at h
          split <;> omega
        have hcast : ((FMulV3.specExpInt f a b rm).toNat : Int) =
            FMulV3.specExpInt f a b rm := Int.toNat_of_nonneg hnonneg
        have hno : FMulV3.specExp f a b rm ≤ 2 ^ f.eBits - 2 := by
          unfold FMulV3.specExp
          have hle : ((FMulV3.specExpInt f a b rm).toNat : Int) ≤
              ((2 ^ f.eBits - 2 : Nat) : Int) := by
            rw [hcast]
            exact hleInt
          exact_mod_cast hle
        have hcore := FMulV3_core f hf hmb a b rm ha hb hno
        change FMulV4.finiteResult f (FMulV3.specSign f a b)
          (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm =
          FMulV4.finiteSpec f a b rm
        rw [hfinV3, hcore]
        unfold FMulV4.finiteSpec
        rw [ite_eq_right hovspec]
    · have hsub : FMulV3.specK f a b < f.eMin := by omega
      have hbound := FMulV4.expAfterPlus_toInt_subnormal f hf hmb a b rm ha hb
        hsub
      have hbiasNat : 1 ≤ f.bias := by
        have hm1 := hf.2
        omega
      have hbiasI : (1 : Int) ≤ (f.bias : Int) := by exact_mod_cast hbiasNat
      have hov : ¬ f.eMax <
          (FMulV4.finiteOf f (FMulV3.specSign f a b)
            (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm).expAfterPlus.toInt := by
        have heMax : f.eMax = (f.bias : Int) := rfl
        rw [heMax]
        omega
      have hExpNonneg : 0 ≤ FMulV3.specExpInt f a b rm := by
        unfold FMulV3.specExpInt
        rw [ite_eq_right hnormal]
        split <;> omega
      have hExpLe1 : FMulV3.specExpInt f a b rm ≤ 1 := by
        unfold FMulV3.specExpInt
        rw [ite_eq_right hnormal]
        split <;> omega
      have hmaxgeNat : 1 ≤ 2 ^ f.eBits - 2 := by
        have h2 := pow_two_ge_two f.eBits hf.1
        omega
      have hmaxgeI : (1 : Int) ≤ ((2 ^ f.eBits - 2 : Nat) : Int) := by
        exact_mod_cast hmaxgeNat
      have hovspecFalse : ¬ ((2 ^ f.eBits - 2 : Nat) : Int) <
          FMulV3.specExpInt f a b rm := by
        omega
      have hcast : ((FMulV3.specExpInt f a b rm).toNat : Int) =
          FMulV3.specExpInt f a b rm := Int.toNat_of_nonneg hExpNonneg
      have hno : FMulV3.specExp f a b rm ≤ 2 ^ f.eBits - 2 := by
        unfold FMulV3.specExp
        have hle : ((FMulV3.specExpInt f a b rm).toNat : Int) ≤
            ((2 ^ f.eBits - 2 : Nat) : Int) := by
          rw [hcast]
          omega
        exact_mod_cast hle
      have hfinV3 := FMulV4.finiteResult_eq_finish_no_overflow f hf hmb a b rm
        ha hb hov
      have hcore := FMulV3_core f hf hmb a b rm ha hb hno
      change FMulV4.finiteResult f (FMulV3.specSign f a b)
        (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm =
        FMulV4.finiteSpec f a b rm
      rw [hfinV3, hcore]
      unfold FMulV4.finiteSpec
      rw [ite_eq_right hovspecFalse]
  have hsel := FMulV4.select_eq f a b sign rm finite finiteSpec (by rfl) hfinite
  have hmodel : FMulV4 f a b rm tm =
      (FMulV4.select f a b sign rm finite, Flags.zero) := by
    simp [FMulV4, sign, finite, FMulV3.specSign]
  have hspecDef : FMulV4.spec f a b rm =
      FMulV4.selectSpec f a b rm finiteSpec := rfl
  rw [hmodel, hspecDef, hsel]

end Fpu
