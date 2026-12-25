import Fpu.FAdd.Impl.FAddV3
import Fpu.FAdd.Spec.FAddV3Spec
import Fpu.FAdd.Proof.FAddV2Proof
import Fpu.BasicLemmas
import Lean.Elab.Tactic.Omega

/-!
# FAddV3 correctness

The theorem states that the bit-accurate FAddV3 model agrees with the exact
signed-sum rounding specification for finite nonzero normal/subnormal inputs,
all five rounding modes, and non-overflowing results.
-/

namespace Fpu

theorem FAddV3.ofNat_one_toNat (f : Format) (hf : f.Valid) :
    (BitVec.ofNat f.eBits 1).toNat = 1 := by
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hge : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hf.1
  omega


/-- The signed value of the subnormal exponent literal `eMin`. -/
theorem FAddV3.ofInt_eMin_toInt (f : Format) (hf : f.Valid) :
    (BitVec.ofInt f.eBits f.eMin).toInt = f.eMin := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two
  · unfold Format.eMin
    have hw : 2 ≤ f.eBits := hf.1
    have hw1 : 1 ≤ f.eBits := by omega
    have hbI : (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := bias_intCast f
    have hpowI : ((2 ^ f.eBits : Nat) : Int) =
        2 * (2 : Int) ^ (f.eBits - 1) :=
      two_pow_intCast_eq_mul f.eBits hw1
    have hX : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
      have hNat : 2 ≤ 2 ^ (f.eBits - 1) := by
        have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
          (show 1 ≤ f.eBits - 1 by omega)
        simpa using h
      exact_mod_cast hNat
    rw [hbI, hpowI]
    omega
  · unfold Format.eMin
    have hw : 2 ≤ f.eBits := hf.1
    have hw1 : 1 ≤ f.eBits := by omega
    have hbI : (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := bias_intCast f
    have hpowI : ((2 ^ f.eBits : Nat) : Int) =
        2 * (2 : Int) ^ (f.eBits - 1) :=
      two_pow_intCast_eq_mul f.eBits hw1
    have hX : (2 : Int) ≤ (2 : Int) ^ (f.eBits - 1) := by
      have hNat : 2 ≤ 2 ^ (f.eBits - 1) := by
        have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
          (show 1 ≤ f.eBits - 1 by omega)
        simpa using h
      exact_mod_cast hNat
    rw [hbI, hpowI]
    omega

/-- The RTL's actual exponent for a subnormal field. -/
theorem FAddV3.expActualOf_toInt_subnormal (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hsub : FAddV3.isSubnormalField f e m = true) :
    (FAddV3.expActualOf f e m).toInt = f.eMin := by
  unfold FAddV3.expActualOf
  rw [ite_eq_left hsub]
  exact FAddV3.ofInt_eMin_toInt f hf

/-- The RTL's actual exponent for a normal field. -/
theorem FAddV3.expActualOf_toInt_normal (f : Format) (hf : f.Valid)
    (e : BitVec f.eBits) (m : BitVec f.mBits)
    (hsub : FAddV3.isSubnormalField f e m = false)
    (hx1 : 1 ≤ e.toNat) (hx2 : e.toNat ≤ 2 ^ f.eBits - 2) :
    (FAddV3.expActualOf f e m).toInt = (e.toNat : Int) - (f.bias : Int) := by
  unfold FAddV3.expActualOf
  simp only [hsub, Bool.false_eq_true, ite_false]
  exact expActual_toInt f hf e hx1 hx2

/-- The significand with the implicit leading one restored. -/
theorem FAddV3.manActualOf_toNat (f : Format)
    (e : BitVec f.eBits) (m : BitVec f.mBits) :
    (FAddV3.manActualOf f e m).toNat =
      if FAddV3.isSubnormalField f e m then m.toNat
      else 2 ^ f.mBits + m.toNat := by
  unfold FAddV3.manActualOf
  by_cases hsub : FAddV3.isSubnormalField f e m = true
  · simp only [hsub, ite_true]
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hlt := m.isLt
    have hp : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
      have h2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
      omega
    omega
  · have hfalse : FAddV3.isSubnormalField f e m = false := by
      cases h : FAddV3.isSubnormalField f e m <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ite_false]
    have hzero : (BitVec.zeroExtend (f.mBits + 1) m).toNat = m.toNat := by
      rw [BitVec.toNat_setWidth]
      apply Nat.mod_eq_of_lt
      have hp : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
        have h2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
        have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
        omega
      have hlt := m.isLt
      omega
    have hof : (BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)).toNat = 2 ^ f.mBits := by
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      have h2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
      omega
    have hsumlt : (BitVec.zeroExtend (f.mBits + 1) m).toNat
        + (BitVec.ofNat (f.mBits + 1) (2 ^ f.mBits)).toNat
        < 2 ^ (f.mBits + 1) := by
      rw [hzero, hof]
      have hlt := m.isLt
      have h2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      omega
    rw [BitVec.toNat_add_of_lt hsumlt, hzero, hof, Nat.add_comm]

/-- The exponent difference, in units of the smallest subnormal quantum, that
a normal significand must be shifted by. -/
def FAddV3.actualScale (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) : Nat :=
  ((FAddV3.expActualOf f e m).toInt - f.eMin).toNat

/-- Exponent scaling applied to an already-computed actual exponent. -/
def FAddV3.scaleActual (f : Format) (exp : BitVec f.eBits) : Nat :=
  (exp.toInt - f.eMin).toNat

theorem FAddV3.scaleActual_expActualOf (f : Format) (e : BitVec f.eBits)
    (m : BitVec f.mBits) :
    FAddV3.scaleActual f (FAddV3.expActualOf f e m) =
      FAddV3.actualScale f e m := rfl

/-- The specification's magnitude equals the restored significand scaled by
the actual exponent. -/
theorem FAddV3.magnitudeUnits_eq (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    FAddV3.magnitudeUnits f x =
      (FAddV3.manActualOf f (f.expField x) (f.manField x)).toNat
        * 2 ^ FAddV3.actualScale f (f.expField x) (f.manField x) := by
  let e := f.expField x
  let m := f.manField x
  have hman := FAddV3.manActualOf_toNat f e m
  by_cases hsub : FAddV3.isSubnormalField f e m = true
  · have hsub' := hsub
    unfold FAddV3.isSubnormalField at hsub'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub'
    have he0 : e.toNat = 0 := hsub'.1
    have hman' : (FAddV3.manActualOf f e m).toNat = m.toNat := by
      rw [hman]
      simp [hsub]
    have hexp' : (FAddV3.expActualOf f e m).toInt = f.eMin :=
      FAddV3.expActualOf_toInt_subnormal f hf e m hsub
    have hscale : FAddV3.actualScale f e m = 0 := by
      dsimp [FAddV3.actualScale]
      rw [hexp']
      simp
    have hmag : FAddV3.magnitudeUnits f x = m.toNat := by
      dsimp [FAddV3.magnitudeUnits]
      simp [e, m, he0]
    rw [hmag, hman', hscale]
    simp
  · have hfalse : FAddV3.isSubnormalField f e m = false := by
      cases h : FAddV3.isSubnormalField f e m <;> simp_all
    have hene : e.toNat ≠ 0 := by
      intro he0
      have hmne : m.toNat ≠ 0 := by
        rcases hx.2 with h | h
        · exact (h (by simpa [e] using he0)).elim
        · exact h
      have htrue : FAddV3.isSubnormalField f e m = true := by
        unfold FAddV3.isSubnormalField
        simp [he0, hmne]
      rw [htrue] at hfalse
      contradiction
    have hx1 : 1 ≤ e.toNat := by omega
    have hx2 : e.toNat ≤ 2 ^ f.eBits - 2 := by
      have hne : e.toNat ≠ 2 ^ f.eBits - 1 := by
        simpa [e] using hx.1
      omega
    have hman' : (FAddV3.manActualOf f e m).toNat =
        2 ^ f.mBits + m.toNat := by
      rw [hman]
      simp [hfalse]
    have hexp' : (FAddV3.expActualOf f e m).toInt =
        (e.toNat : Int) - (f.bias : Int) :=
      FAddV3.expActualOf_toInt_normal f hf e m hfalse hx1 hx2
    have hscale : FAddV3.actualScale f e m = e.toNat - 1 := by
      dsimp [FAddV3.actualScale]
      rw [hexp']
      unfold Format.eMin
      omega
    have hmag : FAddV3.magnitudeUnits f x =
        (2 ^ f.mBits + m.toNat) * 2 ^ (e.toNat - 1) := by
      dsimp [FAddV3.magnitudeUnits]
      simp [e, m, hene]
    rw [hmag, hman', hscale]

/-- Adding the bias to an unbiased exponent produces the biased exponent
field.  The hypothesis `hx` is the signed value of the unbiased exponent. -/
theorem FAddV3.expField_of_unbiased (f : Format) (hf : f.Valid)
    (x : BitVec f.eBits) (U : Nat)
    (hx : x.toInt = (U : Int) + f.eMin)
    (hno : U + 1 ≤ 2 ^ f.eBits - 2) :
    (x + BitVec.ofNat f.eBits f.bias).toNat = U + 1 := by
  have hge : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hf.1
  have hd : U + 1 < 2 ^ f.eBits := by omega
  apply toNat_eq_of_toInt_bmod
    (x := x + BitVec.ofNat f.eBits f.bias) (d := U + 1) hd
  rw [BitVec.toInt_add, hx, ofNat_bias_toInt f hf]
  have hsum : (U : Int) + f.eMin + (f.bias : Int) = ((U + 1 : Nat) : Int) := by
    unfold Format.eMin
    omega
  rw [hsum]

/-- Adding one to the unbiased exponent and then the bias, under the
no-overflow bound, gives the biased exponent plus one. -/
theorem FAddV3.expField_add_one_toNat (f : Format) (hf : f.Valid)
    (x : BitVec f.eBits) (U : Nat)
    (hx : x.toInt = (U : Int) + f.eMin)
    (hno : U + 2 ≤ 2 ^ f.eBits - 2) :
    ((x + BitVec.ofNat f.eBits 1) + BitVec.ofNat f.eBits f.bias).toNat
      = U + 2 := by
  have h1 : U + 1 ≤ 2 ^ f.eBits - 2 := by omega
  have hy := FAddV3.expField_of_unbiased f hf x U hx h1
  have hone := FAddV3.ofNat_one_toNat f hf
  have hge : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hf.1
  have hsumlt : (x + BitVec.ofNat f.eBits f.bias).toNat
      + (BitVec.ofNat f.eBits 1).toNat < 2 ^ f.eBits := by
    rw [hy, hone]
    omega
  have hcomm : (x + BitVec.ofNat f.eBits 1) + BitVec.ofNat f.eBits f.bias
      = (x + BitVec.ofNat f.eBits f.bias) + BitVec.ofNat f.eBits 1 := by
    ac_rfl
  rw [hcomm, BitVec.toNat_add_of_lt hsumlt, hy, hone]

/-- When the sign is positive, the signed increment agrees with the positive-only
increment used by FAddV2. -/
theorem FAddV3.roundIncrementBool_false (rm : RoundingMode) (q r u : Nat) :
    FAddV3.roundIncrementBool rm false q r u =
      FAddV2.roundIncrementBool rm q r u := by
  cases rm <;> simp [FAddV3.roundIncrementBool, FAddV2.roundIncrementBool]

/-- Guard/sticky rounding logic agrees with exact-remainder rounding for both
signs.  This generalizes `FAddV2.roundingLogic_grs` from the positive-sign case
to arbitrary signs. -/
theorem FAddV2.roundingLogic_grs_signed (rm : RoundingMode) (sign : Bool)
    (q r u : Nat) (hu : 1 ≤ u) (hr : r < 2 ^ u) :
    FAddV2.roundingLogic rm sign
        (decide (2 ^ (u - 1) ≤ r))
        (decide (r % 2 ^ (u - 1) ≠ 0))
        (decide (q % 2 = 1))
      = FAddV3.roundIncrementBool rm sign q r u := by
  let h := 2 ^ (u - 1)
  have hpos : 0 < h := Nat.two_pow_pos _
  have hpow : 2 ^ u = 2 * h := by
    dsimp [h]
    have h2 : 2 ^ ((u - 1) + 1) = 2 ^ u := by
      rw [show (u - 1) + 1 = u by omega]
    rw [← h2, Nat.pow_succ, Nat.mul_comm]
  have hr' : r < 2 * h := by simpa [hpow] using hr
  cases sign with
  | false =>
    rw [FAddV3.roundIncrementBool_false]
    exact FAddV2.roundingLogic_grs rm q r u hu hr
  | true =>
    cases rm with
    | RNE =>
      rw [FAddV2.roundingLogic_eq]
      have hfalse := FAddV2.roundingLogic_grs .RNE q r u hu hr
      rw [FAddV2.roundingLogic_eq] at hfalse
      simpa [FAddV3.roundIncrementBool, FAddV2.roundIncrementBool] using hfalse
    | RNA =>
      simp [FAddV2.roundingLogic, FAddV3.roundIncrementBool]
    | RUP =>
      simp [FAddV2.roundingLogic, FAddV3.roundIncrementBool]
    | RDN =>
      rw [FAddV2.roundingLogic_eq]
      simp only [Bool.true_and]
      dsimp [FAddV3.roundIncrementBool]
      have hiff := half_le_or_mod_ne_iff_pos h r hpos hr'
      have hor := or_decide_eq_decide_or (h ≤ r) (r % h ≠ 0)
      rw [hor]
      exact decide_eq_decide.mpr hiff
    | RTZ =>
      simp [FAddV2.roundingLogic, FAddV3.roundIncrementBool]


/-- If a pre-round state represents a normal truncated value `V = q * 2^U + R`,
with the expected guard/sticky bits and exponent, then step 3 rounds it exactly
as `roundExp`/`roundMant` prescribe. -/
theorem FAddV3.roundPack_normal (f : Format) (hf : f.Valid)
    (u : FAddV3.Unrounded f) (rm : RoundingMode)
    (V U R q : Nat)
    (hV : V = q * 2 ^ U + R) (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + u.man.toNat)
    (hexp : u.exp.toInt = (U : Int) + f.eMin)
    (hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R))
    (hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0))
    (hno : FAddV3.roundExp f V u.sign rm ≤ 2 ^ f.eBits - 2) :
    FAddV3.roundPack f rm u =
      f.pack (BitVec.ofBool u.sign)
        (BitVec.ofNat f.eBits (FAddV3.roundExp f V u.sign rm))
        (BitVec.ofNat f.mBits (FAddV3.roundMant f V u.sign rm)) := by
  let increment := FAddV2.roundingLogic rm u.sign u.roundBit u.stickyBit
    (u.man.getLsbD 0)
  let incNat := if increment then 1 else 0
  let resManAfterPlus :=
    BitVec.zeroExtend (f.mBits + 1) u.man
      + BitVec.ofNat (f.mBits + 1) incNat
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  let expAdj :=
    if carryAfterPlus then u.exp + BitVec.ofNat f.eBits 1 else u.exp
  let resExp := expAdj + BitVec.ofNat f.eBits f.bias
  let q' := q + FAddV3.roundIncrement rm u.sign q R U
  change f.pack (BitVec.ofBool u.sign) resExp resManFinal =
    f.pack (BitVec.ofBool u.sign)
      (BitVec.ofNat f.eBits (FAddV3.roundExp f V u.sign rm))
      (BitVec.ofNat f.mBits (FAddV3.roundMant f V u.sign rm))
  have hm1 : 1 ≤ f.mBits := hf.2
  have hge : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hf.1
  have hman_lt : u.man.toNat < 2 ^ f.mBits := u.man.isLt
  have hqlo : 2 ^ f.mBits ≤ q := by rw [hq]; omega
  have hqhi : q < 2 ^ (f.mBits + 1) := by
    rw [hq]
    have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
    omega
  have hpowU : 1 ≤ 2 ^ U := Nat.one_le_two_pow
  have hVlo : 2 ^ f.mBits ≤ V := by
    have hqpow : q ≤ q * 2 ^ U := by
      have := Nat.mul_le_mul_left q hpowU
      simpa using this
    rw [hV]
    omega
  have hVne : V ≠ 0 := by omega
  have hVdiv : V / 2 ^ U = q := by
    rw [hV, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos U),
      Nat.div_eq_of_lt hR, Nat.zero_add]
  have hVmod : V % 2 ^ U = R := by
    rw [hV, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR]
  have hVlt : V < 2 ^ (f.mBits + U + 1) := by
    have h1 : q * 2 ^ U + R < (q + 1) * 2 ^ U := by
      calc
        q * 2 ^ U + R < q * 2 ^ U + 2 ^ U :=
          Nat.add_lt_add_left hR (q * 2 ^ U)
        _ = (q + 1) * 2 ^ U := by rw [Nat.succ_mul]
    have h2 : (q + 1) * 2 ^ U ≤ 2 ^ (f.mBits + 1) * 2 ^ U :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 ^ (f.mBits + 1) * 2 ^ U = 2 ^ (f.mBits + U + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hV]
    omega
  have hVgePow : 2 ^ (f.mBits + U) ≤ V := by
    rw [hV]
    have hpow : 2 ^ (f.mBits + U) = 2 ^ f.mBits * 2 ^ U := Nat.pow_add 2 f.mBits U
    rw [hpow]
    have hqpow : 2 ^ f.mBits * 2 ^ U ≤ q * 2 ^ U :=
      Nat.mul_le_mul_right _ hqlo
    omega
  have hlog : Nat.log2 V = f.mBits + U := by
    apply (Nat.log2_eq_iff hVne).2
    constructor
    · exact hVgePow
    · exact hVlt
  have hlogsub : Nat.log2 V - f.mBits = U := by omega
  have hq' : q' = q + incNat := by
    dsimp [q']
    have hincNat : incNat = FAddV3.roundIncrement rm u.sign q R U := by
      dsimp [incNat]
      unfold FAddV3.roundIncrement
      have hincB : increment = FAddV3.roundIncrementBool rm u.sign q R U := by
        dsimp [increment]
        by_cases hU0 : U = 0
        · have hR0 : R = 0 := by
            have hlt : R < 1 := by simpa [hU0] using hR
            omega
          have hrb0 : u.roundBit = false := by
            rw [hrb, hU0, hR0]
            simp
          have hsb0 : u.stickyBit = false := by
            rw [hsb, hU0, hR0]
            simp
          have hlogic : FAddV2.roundingLogic rm u.sign false false
              (u.man.getLsbD 0) = false := by
            rw [FAddV2.roundingLogic_eq]
            cases rm <;> simp
          have hbool : FAddV3.roundIncrementBool rm u.sign q 0 0 = false := by
            cases rm <;> simp [FAddV3.roundIncrementBool]
          rw [hR0, hU0, hrb0, hsb0, hlogic, hbool]
        · have hUpos : 1 ≤ U := by omega
          rw [hrb, hsb]
          have hlsb : u.man.getLsbD 0 = decide (q % 2 = 1) := by
            have hman : u.man = BitVec.ofNat f.mBits (q - 2 ^ f.mBits) := by
              apply BitVec.toNat_inj.mp
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [hq]
              omega
            rw [hman]
            exact FAddV2.ofNat_sub_getLsb_zero f hf q hqlo hqhi
          rw [hlsb]
          exact FAddV2.roundingLogic_grs_signed rm u.sign q R U hUpos hR
      rw [hincB]
    rw [hincNat]
  have hcarryAfterBit : carryAfterPlus = true ↔ 2 ^ f.mBits ≤ resManAfterPlus.toNat :=
    getLsbD_eq_true_iff_two_pow_le resManAfterPlus f.mBits resManAfterPlus.isLt
  have hresManAfterToNat : resManAfterPlus.toNat = u.man.toNat + incNat := by
    have hzero : (BitVec.zeroExtend (f.mBits + 1) u.man).toNat = u.man.toNat := by
      rw [BitVec.toNat_setWidth]
      apply Nat.mod_eq_of_lt
      have hp : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
        have h2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
        have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
        omega
      omega
    have hof : (BitVec.ofNat (f.mBits + 1) incNat).toNat = incNat := by
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      have h2 : 2 ≤ 2 ^ (f.mBits + 1) := pow_two_ge_two (f.mBits + 1) (by omega)
      have hinc : incNat ≤ 1 := by
        dsimp [incNat]
        by_cases h : increment <;> simp [h]
      omega
    have hsumlt : (BitVec.zeroExtend (f.mBits + 1) u.man).toNat
        + (BitVec.ofNat (f.mBits + 1) incNat).toNat < 2 ^ (f.mBits + 1) := by
      rw [hzero, hof]
      have hinc : incNat ≤ 1 := by
        dsimp [incNat]
        by_cases h : increment <;> simp [h]
      have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      omega
    have hdef : resManAfterPlus =
        BitVec.zeroExtend (f.mBits + 1) u.man
          + BitVec.ofNat (f.mBits + 1) incNat := rfl
    rw [hdef, BitVec.toNat_add_of_lt hsumlt, hzero, hof]
  have hq'eq : q' = 2 ^ f.mBits + (u.man.toNat + incNat) := by
    rw [hq']
    omega
  have hcarryAfterIff : carryAfterPlus = true ↔ q' = 2 ^ (f.mBits + 1) := by
    rw [hcarryAfterBit, hresManAfterToNat]
    constructor
    · intro hle
      have hle' : 2 ^ f.mBits ≤ u.man.toNat + incNat := hle
      have hinc : incNat ≤ 1 := by
        dsimp [incNat]
        by_cases h : increment <;> simp [h]
      have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      omega
    · intro heq
      omega
  have hcarryAfterDecide : carryAfterPlus = decide (q' = 2 ^ (f.mBits + 1)) := by
    apply Bool.eq_iff_iff.mpr
    simpa [decide_eq_true_eq] using hcarryAfterIff
  have hroundExpEq : FAddV3.roundExp f V u.sign rm =
      U + 1 + (if q' = 2 ^ (f.mBits + 1) then 1 else 0) := by
    dsimp [FAddV3.roundExp]
    rw [ite_eq_right hVne, ite_eq_right (by omega : ¬ V < 2 ^ f.mBits)]
    rw [hlogsub, hVdiv, hVmod]
  have hroundMantEq : FAddV3.roundMant f V u.sign rm =
      if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits := by
    dsimp [FAddV3.roundMant]
    rw [ite_eq_right hVne, ite_eq_right (by omega : ¬ V < 2 ^ f.mBits)]
    rw [hlogsub, hVdiv, hVmod]
  have hinc_le : incNat ≤ 1 := by
    dsimp [incNat]
    by_cases h : increment <;> simp [h]
  have hman_final : resManFinal =
      BitVec.ofNat f.mBits (FAddV3.roundMant f V u.sign rm) := by
    rw [hroundMantEq]
    by_cases hqeq : q' = 2 ^ (f.mBits + 1)
    · have hca : carryAfterPlus = true := hcarryAfterIff.mpr hqeq
      rw [ite_eq_left hqeq]
      simp [resManFinal, hca]
    · have hca : carryAfterPlus = false := by
        rw [hcarryAfterDecide]
        simp [hqeq]
      rw [ite_eq_right hqeq]
      apply BitVec.toNat_inj.mp
      dsimp [resManFinal]
      simp only [hca, Bool.false_eq_true, ite_false]
      rw [BitVec.extractLsb'_toNat]
      simp only [Nat.shiftRight_zero]
      rw [hresManAfterToNat]
      have hq'le : q' ≤ 2 ^ (f.mBits + 1) := by
        rw [hq'eq]
        have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
        omega
      have hqlt : q' < 2 ^ (f.mBits + 1) := by omega
      have hval : u.man.toNat + incNat = q' - 2 ^ f.mBits := by omega
      rw [hval, BitVec.toNat_ofNat]
  have hnoExp : U + 1 + (if q' = 2 ^ (f.mBits + 1) then 1 else 0)
      ≤ 2 ^ f.eBits - 2 := by
    rw [← hroundExpEq]
    exact hno
  have hexp_final : resExp =
      BitVec.ofNat f.eBits (FAddV3.roundExp f V u.sign rm) := by
    rw [hroundExpEq]
    by_cases hqeq : q' = 2 ^ (f.mBits + 1)
    · have hca : carryAfterPlus = true := hcarryAfterIff.mpr hqeq
      have hno' : U + 2 ≤ 2 ^ f.eBits - 2 := by
        rw [ite_eq_left hqeq] at hnoExp
        omega
      have htoNat := FAddV3.expField_add_one_toNat f hf u.exp U hexp hno'
      have hExpAdj : expAdj = u.exp + BitVec.ofNat f.eBits 1 := by
        dsimp [expAdj]
        simp [hca]
      apply BitVec.toNat_inj.mp
      dsimp only [resExp]
      rw [hExpAdj, htoNat]
      rw [ite_eq_left hqeq, BitVec.toNat_ofNat]
      have hlt : U + 2 < 2 ^ f.eBits := by omega
      rw [Nat.mod_eq_of_lt hlt]
    · have hca : carryAfterPlus = false := by
        rw [hcarryAfterDecide]
        simp [hqeq]
      have hno' : U + 1 ≤ 2 ^ f.eBits - 2 := by
        rw [ite_eq_right hqeq] at hnoExp
        omega
      have htoNat := FAddV3.expField_of_unbiased f hf u.exp U hexp hno'
      have hExpAdj : expAdj = u.exp := by
        dsimp [expAdj]
        simp [hca]
      apply BitVec.toNat_inj.mp
      dsimp only [resExp]
      rw [hExpAdj, htoNat]
      rw [ite_eq_right hqeq, BitVec.toNat_ofNat]
      have hlt : U + 1 < 2 ^ f.eBits := by omega
      rw [Nat.mod_eq_of_lt hlt]
  rw [hman_final, hexp_final]


/-- For a subnormal or zero pre-round state (no rounding bits and exponent
`-bias`), step 3 and the packing step are exact and return the magnitude `V`. -/
theorem FAddV3.roundPack_exact (f : Format)
    (u : FAddV3.Unrounded f) (rm : RoundingMode) (V : Nat)
    (hV : V < 2 ^ f.mBits)
    (hman : u.man.toNat = V)
    (hexp : u.exp = BitVec.ofInt f.eBits (-(f.bias : Int)))
    (hrb : u.roundBit = false) (hsb : u.stickyBit = false) :
    FAddV3.roundPack f rm u =
      f.pack (BitVec.ofBool u.sign)
        (BitVec.ofNat f.eBits (FAddV3.roundExp f V u.sign rm))
        (BitVec.ofNat f.mBits (FAddV3.roundMant f V u.sign rm)) := by
  let increment := FAddV2.roundingLogic rm u.sign u.roundBit u.stickyBit
    (u.man.getLsbD 0)
  let incNat := if increment then 1 else 0
  let resManAfterPlus :=
    BitVec.zeroExtend (f.mBits + 1) u.man
      + BitVec.ofNat (f.mBits + 1) incNat
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  let expAdj :=
    if carryAfterPlus then u.exp + BitVec.ofNat f.eBits 1 else u.exp
  let resExp := expAdj + BitVec.ofNat f.eBits f.bias
  change f.pack (BitVec.ofBool u.sign) resExp resManFinal =
    f.pack (BitVec.ofBool u.sign)
      (BitVec.ofNat f.eBits (FAddV3.roundExp f V u.sign rm))
      (BitVec.ofNat f.mBits (FAddV3.roundMant f V u.sign rm))
  have hlogic : FAddV2.roundingLogic rm u.sign false false
      (u.man.getLsbD 0) = false := by
    rw [FAddV2.roundingLogic_eq]
    cases rm <;> simp
  have hinc : increment = false := by
    dsimp [increment]
    rw [hrb, hsb]
    exact hlogic
  have hincNat : incNat = 0 := by
    dsimp [incNat]
    simp [hinc]
  have hroundExp0 : FAddV3.roundExp f V u.sign rm = 0 := by
    dsimp [FAddV3.roundExp]
    by_cases hV0 : V = 0
    · simp [hV0]
    · simp [hV0, hV]
  have hroundMantV : FAddV3.roundMant f V u.sign rm = V := by
    dsimp [FAddV3.roundMant]
    by_cases hV0 : V = 0
    · simp [hV0]
    · simp [hV0, hV]
  have hzero : (BitVec.zeroExtend (f.mBits + 1) u.man).toNat = V := by
    rw [BitVec.toNat_setWidth]
    have hp : 2 ^ f.mBits < 2 ^ (f.mBits + 1) := by
      have h2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
      omega
    rw [Nat.mod_eq_of_lt (by omega : u.man.toNat < 2 ^ (f.mBits + 1))]
    exact hman
  have hresManAfterToNat : resManAfterPlus.toNat = V := by
    have hof : (BitVec.ofNat (f.mBits + 1) incNat).toNat = 0 := by
      rw [BitVec.toNat_ofNat, hincNat]
      simp
    have hsumlt : (BitVec.zeroExtend (f.mBits + 1) u.man).toNat
        + (BitVec.ofNat (f.mBits + 1) incNat).toNat < 2 ^ (f.mBits + 1) := by
      rw [hzero, hof]
      have h2 : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
      omega
    have hdef : resManAfterPlus =
        BitVec.zeroExtend (f.mBits + 1) u.man
          + BitVec.ofNat (f.mBits + 1) incNat := rfl
    rw [hdef, BitVec.toNat_add_of_lt hsumlt, hzero, hof, Nat.add_zero]
  have hcarry : carryAfterPlus = false := by
    have hbit := getLsbD_eq_true_iff_two_pow_le resManAfterPlus f.mBits
      resManAfterPlus.isLt
    have hnot : ¬ 2 ^ f.mBits ≤ resManAfterPlus.toNat := by
      rw [hresManAfterToNat]
      omega
    cases h : carryAfterPlus with
    | false => rfl
    | true => exact absurd (hbit.mp h) hnot
  have hman_final : resManFinal = BitVec.ofNat f.mBits V := by
    apply BitVec.toNat_inj.mp
    dsimp [resManFinal]
    simp only [hcarry, Bool.false_eq_true, ite_false]
    rw [BitVec.extractLsb'_toNat]
    simp only [Nat.shiftRight_zero]
    rw [hresManAfterToNat, Nat.mod_eq_of_lt hV]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hV]
  have hnegBias : BitVec.ofInt f.eBits (-(f.bias : Int))
      = -BitVec.ofNat f.eBits f.bias := by
    rw [BitVec.ofInt_neg]
    have hpos : BitVec.ofInt f.eBits (f.bias : Int) =
        BitVec.ofNat f.eBits f.bias := by
      simp
    rw [hpos]
  have hexp_zero : resExp = BitVec.ofNat f.eBits 0 := by
    have hsingle : (BitVec.ofInt f.eBits (-(f.bias : Int))
        + BitVec.ofNat f.eBits f.bias) = BitVec.ofNat f.eBits 0 := by
      rw [hnegBias]
      simpa using bitvec_neg_add_self (BitVec.ofNat f.eBits f.bias)
    have hExpAdj : expAdj = u.exp := by
      dsimp [expAdj]
      simp [hcarry]
    dsimp [resExp]
    rw [hExpAdj, hexp, hsingle]
  have hExpEq : resExp =
      BitVec.ofNat f.eBits (FAddV3.roundExp f V u.sign rm) := by
    rw [hroundExp0]
    exact hexp_zero
  have hManEq : resManFinal =
      BitVec.ofNat f.mBits (FAddV3.roundMant f V u.sign rm) := by
    rw [hroundMantV]
    exact hman_final
  rw [hExpEq, hManEq]


/-- The actual exponent as a function of the exponent field alone, for finite
nonzero operands.  Subnormal and minimum-normal fields both map to `eMin`. -/
def FAddV3.actualFieldExp (f : Format) (e : BitVec f.eBits) : Int :=
  if e.toNat = 0 then f.eMin else (e.toNat : Int) - (f.bias : Int)

/-- The semantic actual exponent is monotone in the exponent field. -/
theorem FAddV3.actualFieldExp_mono (f : Format) (e1 e2 : BitVec f.eBits)
    (hle : e1.toNat ≤ e2.toNat) :
    FAddV3.actualFieldExp f e1 ≤ FAddV3.actualFieldExp f e2 := by
  unfold FAddV3.actualFieldExp
  by_cases h10 : e1.toNat = 0
  · simp [h10]
    by_cases h20 : e2.toNat = 0
    · simp [h20]
    · have hpos : (1 : Int) ≤ (e2.toNat : Int) := by
        have hnat : 1 ≤ e2.toNat := Nat.one_le_iff_ne_zero.mpr h20
        exact_mod_cast hnat
      simp [h20]
      unfold Format.eMin
      omega
  · have hpos1 : (1 : Int) ≤ (e1.toNat : Int) := by
      have hnat : 1 ≤ e1.toNat := Nat.one_le_iff_ne_zero.mpr h10
      exact_mod_cast hnat
    by_cases h20 : e2.toNat = 0
    · have hzero : e1.toNat ≤ 0 := by omega
      omega
    · have hpos2 : (1 : Int) ≤ (e2.toNat : Int) := by
        have hnat : 1 ≤ e2.toNat := Nat.one_le_iff_ne_zero.mpr h20
        exact_mod_cast hnat
      simp [h10, h20]
      have hleInt : (e1.toNat : Int) ≤ (e2.toNat : Int) := by exact_mod_cast hle
      omega

/-- For a finite nonzero encoding, the RTL's actual exponent agrees with the
semantic field-only exponent. -/
theorem FAddV3.expActualOf_toInt_field (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    (FAddV3.expActualOf f (f.expField x) (f.manField x)).toInt =
      FAddV3.actualFieldExp f (f.expField x) := by
  let e := f.expField x
  let m := f.manField x
  by_cases he0 : e.toNat = 0
  · have hmne : m.toNat ≠ 0 := by
      rcases hx.2 with h | h
      · exact (h (by simpa [e] using he0)).elim
      · exact h
    have hsub : FAddV3.isSubnormalField f e m = true := by
      unfold FAddV3.isSubnormalField
      simp [he0, hmne]
    rw [FAddV3.expActualOf_toInt_subnormal f hf e m hsub]
    change f.eMin = FAddV3.actualFieldExp f e
    unfold FAddV3.actualFieldExp
    simp [he0]
  · have hsub : FAddV3.isSubnormalField f e m = false := by
      unfold FAddV3.isSubnormalField
      simp [he0]
    have hx1 : 1 ≤ e.toNat := by omega
    have hx2 : e.toNat ≤ 2 ^ f.eBits - 2 := by
      have hne : e.toNat ≠ 2 ^ f.eBits - 1 := by simpa [e] using hx.1
      omega
    rw [FAddV3.expActualOf_toInt_normal f hf e m hsub hx1 hx2]
    change (e.toNat : Int) - (f.bias : Int) = FAddV3.actualFieldExp f e
    unfold FAddV3.actualFieldExp
    simp [he0]

/-- If two signed exponents differ by a nonnegative amount below `2^w`, their
bit-vector subtraction gives that difference as an unsigned number. -/
theorem FAddV3.bitvec_sub_toNat_of_nonneg (w : Nat) (x y : BitVec w)
    (X Y : Int) (hx : x.toInt = X) (hy : y.toInt = Y) (hle : Y ≤ X)
    (hlt : X - Y < (2 ^ w : Nat)) :
    (x - y).toNat = (X - Y).toNat := by
  let d := (X - Y).toNat
  have hdInt : (d : Int) = X - Y := Int.toNat_of_nonneg (by omega)
  have hdlt : d < 2 ^ w := by
    have h : (d : Int) < ((2 ^ w : Nat) : Int) := by
      rw [hdInt]
      exact_mod_cast hlt
    exact_mod_cast h
  apply toNat_eq_of_toInt_bmod (x := x - y) (d := d) hdlt
  rw [BitVec.toInt_sub, hx, hy, ← hdInt]


/-- The nonnegative remainder of a signed bit-vector value modulo `2^d`. -/
def FAddV3.remOf {w : Nat} (y : BitVec w) (d : Nat) : Nat :=
  (y.toInt % ((2 ^ d : Nat) : Int)).toNat

theorem FAddV3.remOf_lt {w : Nat} (y : BitVec w) (d : Nat) :
    FAddV3.remOf y d < 2 ^ d := by
  unfold FAddV3.remOf
  have hposNat : 0 < 2 ^ d := Nat.two_pow_pos d
  have hpos : (0 : Int) < ((2 ^ d : Nat) : Int) := by exact_mod_cast hposNat
  have hnonneg : 0 ≤ y.toInt % ((2 ^ d : Nat) : Int) :=
    Int.emod_nonneg _ (by omega)
  have hlt : y.toInt % ((2 ^ d : Nat) : Int) < ((2 ^ d : Nat) : Int) :=
    Int.emod_lt_of_pos _ hpos
  exact (Int.toNat_lt hnonneg).2 hlt

/-- For `d ≤ w`, the remainder is the ordinary low `d` bits of the bit-vector. -/
theorem FAddV3.remOf_le {w : Nat} (y : BitVec w) {d : Nat} (hd : d ≤ w) :
    FAddV3.remOf y d = y.toNat % 2 ^ d := by
  unfold FAddV3.remOf
  have hMnonneg : (0 : Int) ≤ ((2 ^ d : Nat) : Int) := Int.natCast_nonneg _
  have htoNatM : (((2 ^ d : Nat) : Int)).toNat = 2 ^ d := Int.toNat_natCast (2 ^ d)
  by_cases h : 2 * y.toNat < 2 ^ w
  · have hy : y.toInt = (y.toNat : Int) := by simp [BitVec.toInt, h]
    rw [hy]
    have hNnonneg : (0 : Int) ≤ (y.toNat : Int) := Int.natCast_nonneg _
    rw [Int.toNat_emod hNnonneg hMnonneg, htoNatM, Int.toNat_natCast]
  · have hy : y.toInt = (y.toNat : Int) - ((2 ^ w : Nat) : Int) := by
      simp [BitVec.toInt, h]
    rw [hy]
    have hNatW : 2 ^ w = 2 ^ (w - d) * 2 ^ d := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hWmul : ((2 ^ w : Nat) : Int) =
        ((2 ^ (w - d) : Nat) : Int) * ((2 ^ d : Nat) : Int) := by
      exact_mod_cast hNatW
    have hnegW : (-((2 ^ (w - d) : Nat) : Int)) * ((2 ^ d : Nat) : Int)
        = -((2 ^ w : Nat) : Int) := by
      rw [Int.neg_mul, hWmul]
    have hNnonneg : (0 : Int) ≤ (y.toNat : Int) := Int.natCast_nonneg _
    have hrewrite : (y.toNat : Int) - ((2 ^ w : Nat) : Int)
        = (y.toNat : Int) + (-((2 ^ (w - d) : Nat) : Int)) * ((2 ^ d : Nat) : Int) := by
      rw [hnegW, Int.sub_eq_add_neg]
    rw [hrewrite, Int.add_mul_emod_self_right, Int.toNat_emod hNnonneg hMnonneg,
      htoNatM, Int.toNat_natCast]

/-- For `d ≥ w`, reducing modulo `2^d` and then modulo `2^w` recovers the
original unsigned bit-vector value. -/
theorem FAddV3.remOf_ge {w : Nat} (y : BitVec w) {d : Nat} (hd : w ≤ d) :
    FAddV3.remOf y d % 2 ^ w = y.toNat := by
  unfold FAddV3.remOf
  have hxnonneg : 0 ≤ y.toInt % ((2 ^ d : Nat) : Int) :=
    Int.emod_nonneg _ (by
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      have : (0 : Int) < ((2 ^ d : Nat) : Int) := by exact_mod_cast hpos
      omega)
  have hmod : (((y.toInt % ((2 ^ d : Nat) : Int)).toNat) % 2 ^ w)
      = (((y.toInt % ((2 ^ d : Nat) : Int)) % ((2 ^ w : Nat) : Int)).toNat) := by
    rw [Int.toNat_emod hxnonneg (Int.natCast_nonneg _), Int.toNat_natCast]
  rw [hmod]
  have hdiv : ((2 ^ w : Nat) : Int) ∣ ((2 ^ d : Nat) : Int) :=
    (Int.ofNat_dvd).2 (Nat.pow_dvd_pow 2 hd)
  rw [Int.emod_emod_of_dvd _ hdiv]
  have hle := FAddV3.remOf_le y (d := w) (by omega : w ≤ w)
  simpa [FAddV3.remOf] using hle


/-- For a nonnegative signed bit-vector value, the remainder is the ordinary
low-bit remainder for every shift amount. -/
theorem FAddV3.remOf_of_nonneg {w : Nat} (y : BitVec w) (d : Nat)
    (h : 2 * y.toNat < 2 ^ w) :
    FAddV3.remOf y d = y.toNat % 2 ^ d := by
  unfold FAddV3.remOf
  have hy : y.toInt = (y.toNat : Int) := by simp [BitVec.toInt, h]
  have hMnonneg : (0 : Int) ≤ ((2 ^ d : Nat) : Int) := Int.natCast_nonneg _
  have hNnonneg : (0 : Int) ≤ (y.toNat : Int) := Int.natCast_nonneg _
  rw [hy, Int.toNat_emod hNnonneg hMnonneg, Int.toNat_natCast, Int.toNat_natCast]

/-- For a negative signed bit-vector value with `d ≥ w`, the remainder is the
corresponding positive value below `2^d`. -/
theorem FAddV3.remOf_of_neg_ge {w : Nat} (y : BitVec w) {d : Nat}
    (h : ¬ 2 * y.toNat < 2 ^ w) (hd : w ≤ d) :
    FAddV3.remOf y d = 2 ^ d - (2 ^ w - y.toNat) := by
  unfold FAddV3.remOf
  let N := y.toNat
  let W := 2 ^ w
  let M := 2 ^ d
  have hNlt : N < W := y.isLt
  have hy : y.toInt = (N : Int) - (W : Int) := by
    dsimp [N, W]
    simp [BitVec.toInt, h]
  have hWleM : W ≤ M := Nat.pow_le_pow_right (by omega : 0 < 2) hd
  have hWNleM : W - N ≤ M := by omega
  have hWNcast : ((W - N : Nat) : Int) = (W : Int) - (N : Int) := by
    change (((2 ^ w - y.toNat : Nat) : Int)) =
      (((2 ^ w : Nat) : Int) - (y.toNat : Int))
    rw [Int.natCast_sub (Nat.le_of_lt hNlt)]
  have hKge : 0 ≤ (M : Int) - ((W - N : Nat) : Int) := by
    rw [hWNcast]
    omega
  have hKlt : (M : Int) - ((W - N : Nat) : Int) < (M : Int) := by
    rw [hWNcast]
    omega
  have hshift : (N : Int) - (W : Int)
      = ((M : Int) - ((W - N : Nat) : Int)) + (-1) * (M : Int) := by
    rw [hWNcast]
    omega
  have hRint : y.toInt % ((M : Int)) = (M : Int) - ((W - N : Nat) : Int) := by
    rw [hy, hshift, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hKge hKlt]
  rw [hRint]
  change (((2 ^ d : Nat) : Int) - (((2 ^ w - y.toNat : Nat)) : Int)).toNat =
    2 ^ d - (2 ^ w - y.toNat)
  rw [← Int.natCast_sub hWNleM, Int.toNat_natCast]


/-- When the shift amount is greater than the width, the highest bit of the
signed remainder is the sign bit of the original bit-vector. -/
theorem FAddV3.remOf_top_gt {w : Nat} (y : BitVec w) {d : Nat}
    (hw : 1 ≤ w) (hd : w < d) :
    decide (2 ^ (d - 1) ≤ FAddV3.remOf y d) = y.getLsbD (w - 1) := by
  have hpoww : 2 ^ w = 2 * 2 ^ (w - 1) := by
    calc
      2 ^ w = 2 ^ ((w - 1) + 1) := by rw [show (w - 1) + 1 = w by omega]
      _ = 2 ^ (w - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (w - 1) := by rw [Nat.mul_comm]
  have hwexp : w - 1 + 1 = w := by omega
  by_cases hmsb : 2 * y.toNat < 2 ^ w
  · have hR : FAddV3.remOf y d = y.toNat := by
      rw [FAddV3.remOf_of_nonneg y d hmsb]
      apply Nat.mod_eq_of_lt
      have hy := y.isLt
      have hlepow : 2 ^ w ≤ 2 ^ d :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      omega
    rw [hR]
    have hbit : y.getLsbD (w - 1) = false := by
      rw [getLsbD_eq_decide_mod y (w - 1)]
      have hmod : y.toNat % 2 ^ (w - 1 + 1) = y.toNat := by
        rw [hwexp]
        exact Nat.mod_eq_of_lt y.isLt
      rw [hmod]
      have hnot : ¬ 2 ^ (w - 1) ≤ y.toNat := by omega
      simp [hnot]
    rw [hbit]
    have hnot : ¬ 2 ^ (d - 1) ≤ y.toNat := by
      have hy := y.isLt
      have hlepow : 2 ^ w ≤ 2 ^ (d - 1) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      omega
    simp [hnot]
  · have hR : FAddV3.remOf y d = 2 ^ d - (2 ^ w - y.toNat) :=
      FAddV3.remOf_of_neg_ge y hmsb (by omega)
    rw [hR]
    have hNge : 2 ^ (w - 1) ≤ y.toNat := by omega
    have hbit : y.getLsbD (w - 1) = true := by
      rw [getLsbD_eq_decide_mod y (w - 1)]
      have hmod : y.toNat % 2 ^ (w - 1 + 1) = y.toNat := by
        rw [hwexp]
        exact Nat.mod_eq_of_lt y.isLt
      rw [hmod]
      simp [hNge]
    rw [hbit]
    have hWN : 2 ^ w - y.toNat ≤ 2 ^ (w - 1) := by omega
    have hWNle : 2 ^ w - y.toNat ≤ 2 ^ (d - 1) := by
      have hlepow : 2 ^ (w - 1) ≤ 2 ^ (d - 1) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      omega
    have hpowd : 2 ^ d = 2 * 2 ^ (d - 1) := by
      calc
        2 ^ d = 2 ^ ((d - 1) + 1) := by rw [show (d - 1) + 1 = d by omega]
        _ = 2 ^ (d - 1) * 2 := by rw [Nat.pow_succ]
        _ = 2 * 2 ^ (d - 1) := by rw [Nat.mul_comm]
    have hlower : 2 ^ d - 2 ^ (d - 1) ≤ 2 ^ d - (2 ^ w - y.toNat) :=
      Nat.sub_le_sub_left hWNle (2 ^ d)
    have hle : 2 ^ (d - 1) ≤ 2 ^ d - (2 ^ w - y.toNat) := by omega
    simp [hle]

/-- The far-path guard bit is the first bit of the signed remainder. -/
theorem FAddV3.farGuardBit_eq (f : Format) (y : BitVec (f.mBits + 2)) {d : Nat}
    (hd : 1 ≤ d) :
    FAddV3.farGuardBit f y d =
      decide (2 ^ (d - 1) ≤ FAddV3.remOf y d) := by
  unfold FAddV3.farGuardBit
  by_cases hd0 : d = 0
  · omega
  · by_cases hle : d ≤ f.mBits + 2
    · simp only [hd0, hle, ite_false, ite_true]
      rw [getLsbD_eq_decide_mod y (d - 1), FAddV3.remOf_le y hle]
      have hd1 : d - 1 + 1 = d := by omega
      rw [hd1]
    · have hgt : f.mBits + 2 < d := by omega
      simp only [hd0, hle, ite_false]
      have hw : 1 ≤ f.mBits + 2 := by omega
      simpa [eq_comm] using FAddV3.remOf_top_gt y (d := d) hw hgt


/-- When the shift is at least `w+1`, the second discarded bit is the sign bit
of the original signed bit-vector. -/
theorem FAddV3.remOf_top2_gt {w : Nat} (y : BitVec w) {d : Nat}
    (hw : 1 ≤ w) (hd : w + 1 ≤ d) :
    decide (2 ^ (d - 2) ≤ FAddV3.remOf y d % 2 ^ (d - 1)) = y.getLsbD (w - 1) := by
  have hpoww : 2 ^ w = 2 * 2 ^ (w - 1) := by
    calc
      2 ^ w = 2 ^ ((w - 1) + 1) := by rw [show (w - 1) + 1 = w by omega]
      _ = 2 ^ (w - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (w - 1) := by rw [Nat.mul_comm]
  have hwexp : w - 1 + 1 = w := by omega
  by_cases hdeq : d = w + 1
  · subst d
    have hd2 : w + 1 - 2 = w - 1 := by omega
    rw [hd2]
    have hge := FAddV3.remOf_ge y (by omega : w ≤ w + 1)
    simp only [Nat.add_sub_cancel]
    rw [hge]
    rw [getLsbD_eq_decide_mod y (w - 1)]
    have hmod : y.toNat % 2 ^ (w - 1 + 1) = y.toNat := by
      rw [hwexp]
      exact Nat.mod_eq_of_lt y.isLt
    rw [hmod]
  · have hdgt : w + 1 < d := by omega
    by_cases hmsb : 2 * y.toNat < 2 ^ w
    · have hR : FAddV3.remOf y d = y.toNat := by
        rw [FAddV3.remOf_of_nonneg y d hmsb]
        apply Nat.mod_eq_of_lt
        have hy := y.isLt
        have hlepow : 2 ^ w ≤ 2 ^ d :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        omega
      rw [hR]
      have hbit : y.getLsbD (w - 1) = false := by
        rw [getLsbD_eq_decide_mod y (w - 1)]
        have hmod : y.toNat % 2 ^ (w - 1 + 1) = y.toNat := by
          rw [hwexp]
          exact Nat.mod_eq_of_lt y.isLt
        rw [hmod]
        have hnot : ¬ 2 ^ (w - 1) ≤ y.toNat := by omega
        simp [hnot]
      rw [hbit]
      have hmod2 : y.toNat % 2 ^ (d - 1) = y.toNat := by
        apply Nat.mod_eq_of_lt
        have hy := y.isLt
        have hlepow : 2 ^ w ≤ 2 ^ (d - 1) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        omega
      rw [hmod2]
      have hnot : ¬ 2 ^ (d - 2) ≤ y.toNat := by
        have hy := y.isLt
        have hlepow : 2 ^ w ≤ 2 ^ (d - 2) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        omega
      simp [hnot]
    · have hR : FAddV3.remOf y d = 2 ^ d - (2 ^ w - y.toNat) :=
        FAddV3.remOf_of_neg_ge y hmsb (by omega)
      rw [hR]
      have hNge : 2 ^ (w - 1) ≤ y.toNat := by omega
      have hbit : y.getLsbD (w - 1) = true := by
        rw [getLsbD_eq_decide_mod y (w - 1)]
        have hmod : y.toNat % 2 ^ (w - 1 + 1) = y.toNat := by
          rw [hwexp]
          exact Nat.mod_eq_of_lt y.isLt
        rw [hmod]
        simp [hNge]
      rw [hbit]
      let k := 2 ^ w - y.toNat
      have hkpos : 0 < k := by
        dsimp [k]
        have hy := y.isLt
        omega
      have hkle : k ≤ 2 ^ (d - 2) := by
        dsimp [k]
        have hWN : 2 ^ w - y.toNat ≤ 2 ^ (w - 1) := by omega
        have hlepow : 2 ^ (w - 1) ≤ 2 ^ (d - 2) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        omega
      have hkM : k ≤ 2 ^ (d - 1) := by
        have hle : 2 ^ (d - 2) ≤ 2 ^ (d - 1) :=
          Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
        omega
      have hpowbig : 2 ^ d = 2 ^ (d - 1) * 2 := by
        calc
          2 ^ d = 2 ^ ((d - 1) + 1) := by rw [show (d - 1) + 1 = d by omega]
          _ = 2 ^ (d - 1) * 2 := by rw [Nat.pow_succ]
      have hRmod : (2 ^ d - k) % 2 ^ (d - 1) = 2 ^ (d - 1) - k := by
        have hrewrite : 2 ^ d - k = (2 ^ (d - 1) - k) + 1 * 2 ^ (d - 1) := by omega
        rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
        omega
      rw [hRmod]
      have hle : 2 ^ (d - 2) ≤ 2 ^ (d - 1) - k := by
        have hpowhalf : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
          calc
            2 ^ (d - 1) = 2 ^ ((d - 2) + 1) := by rw [show (d - 2) + 1 = d - 1 by omega]
            _ = 2 ^ (d - 2) * 2 := by rw [Nat.pow_succ]
            _ = 2 * 2 ^ (d - 2) := by rw [Nat.mul_comm]
        omega
      simp [hle]

/-- The far-path round bit is the second bit of the signed remainder. -/
theorem FAddV3.farRoundBit_eq (f : Format) (y : BitVec (f.mBits + 2)) {d : Nat}
    (hd : 2 ≤ d) :
    FAddV3.farRoundBit f y d =
      decide (2 ^ (d - 2) ≤ FAddV3.remOf y d % 2 ^ (d - 1)) := by
  unfold FAddV3.farRoundBit
  have hdlt : ¬ d < 2 := by omega
  by_cases hdw : d ≤ f.mBits + 2
  · have hle : d ≤ f.mBits + 2 + 1 := by omega
    simp only [hdlt, hle, ite_false, ite_true]
    rw [getLsbD_eq_decide_mod y (d - 2), FAddV3.remOf_le y hdw]
    rw [Nat.mod_mod_of_dvd y.toNat (Nat.pow_dvd_pow 2 (by omega : d - 1 ≤ d))]
    have hd2 : d - 2 + 1 = d - 1 := by omega
    rw [hd2]
  · have hle : f.mBits + 2 + 1 ≤ d := by omega
    by_cases hdeq : d = f.mBits + 2 + 1
    · subst d
      have hlt' : ¬ f.mBits + 2 + 1 < 2 := by omega
      have hle' : f.mBits + 2 + 1 ≤ f.mBits + 2 + 1 := by omega
      simp only [hlt', hle', ite_false, ite_true]
      have hd2 : f.mBits + 2 + 1 - 2 = f.mBits + 2 - 1 := by omega
      rw [hd2]
      have hw : 1 ≤ f.mBits + 2 := by omega
      exact (FAddV3.remOf_top2_gt y hw
        (by omega : f.mBits + 2 + 1 ≤ f.mBits + 2 + 1)).symm
    · have hle' : ¬ d ≤ f.mBits + 2 + 1 := by omega
      simp only [hdlt, hle', ite_false]
      have hw : 1 ≤ f.mBits + 2 := by omega
      exact (FAddV3.remOf_top2_gt y hw (by omega : f.mBits + 2 + 1 ≤ d)).symm


/-- The far-path sticky bit is the OR of the bits below the round bit. -/
theorem FAddV3.farStickyBit_eq (f : Format) (y : BitVec (f.mBits + 2)) {d : Nat}
    (hd : 2 ≤ d) :
    FAddV3.farStickyBit f y d =
      decide (FAddV3.remOf y d % 2 ^ (d - 2) ≠ 0) := by
  unfold FAddV3.farStickyBit
  by_cases hle : d ≤ f.mBits + 2 + 2
  · have hmin : Nat.min (f.mBits + 2) (d - 2) = d - 2 := by
      apply Nat.min_eq_right
      omega
    rw [hmin]
    dsimp
    have hmod : FAddV3.remOf y d % 2 ^ (d - 2) = y.toNat % 2 ^ (d - 2) := by
      by_cases hdw : d ≤ f.mBits + 2
      · rw [FAddV3.remOf_le y hdw]
        exact Nat.mod_mod_of_dvd y.toNat (Nat.pow_dvd_pow 2 (by omega : d - 2 ≤ d))
      · have hwle : f.mBits + 2 ≤ d := by omega
        have hge := FAddV3.remOf_ge y hwle
        have hd2w : d - 2 ≤ f.mBits + 2 := by omega
        have hdiv : (2 ^ (d - 2) : Nat) ∣ (2 ^ (f.mBits + 2) : Nat) :=
          Nat.pow_dvd_pow 2 hd2w
        rw [← Nat.mod_mod_of_dvd (FAddV3.remOf y d) hdiv, hge]
    rw [hmod]
  · have hgt : f.mBits + 2 + 2 < d := by omega
    have hmin : Nat.min (f.mBits + 2) (d - 2) = f.mBits + 2 := by
      apply Nat.min_eq_left
      omega
    rw [hmin]
    dsimp
    have hyw : y.toNat % 2 ^ (f.mBits + 2) = y.toNat := by
      exact Nat.mod_eq_of_lt y.isLt
    rw [hyw]
    by_cases hy0 : y.toNat = 0
    · have hmsb : 2 * y.toNat < 2 ^ (f.mBits + 2) := by
        rw [hy0]
        have hpos : 0 < 2 ^ (f.mBits + 2) := Nat.two_pow_pos _
        omega
      have hR0 : FAddV3.remOf y d = 0 := by
        rw [FAddV3.remOf_of_nonneg y d hmsb, hy0]
        simp
      simp [hR0, hy0]
    · have hRmod_ne : FAddV3.remOf y d % 2 ^ (d - 2) ≠ 0 := by
        by_cases hmsb : 2 * y.toNat < 2 ^ (f.mBits + 2)
        · have hR : FAddV3.remOf y d = y.toNat := by
            rw [FAddV3.remOf_of_nonneg y d hmsb]
            apply Nat.mod_eq_of_lt
            have hy := y.isLt
            have hlepow : 2 ^ (f.mBits + 2) ≤ 2 ^ d :=
              Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
            omega
          rw [hR]
          have hylt : y.toNat < 2 ^ (d - 2) := by
            have hlepow : 2 ^ (f.mBits + 2) < 2 ^ (d - 2) :=
              Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
            have hy := y.isLt
            omega
          rw [Nat.mod_eq_of_lt hylt]
          exact hy0
        · have hR : FAddV3.remOf y d = 2 ^ d - (2 ^ (f.mBits + 2) - y.toNat) :=
            FAddV3.remOf_of_neg_ge y hmsb (by omega)
          rw [hR]
          let k := 2 ^ (f.mBits + 2) - y.toNat
          have hkpos : 0 < k := by
            dsimp [k]
            have hy := y.isLt
            omega
          have hkWlt : k < 2 ^ (f.mBits + 2) := by
            dsimp [k]
            have hy := y.isLt
            omega
          have hkD : k < 2 ^ (d - 2) := by
            have hlepow : 2 ^ (f.mBits + 2) ≤ 2 ^ (d - 2) :=
              Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
            omega
          have hmod : (2 ^ d - k) % 2 ^ (d - 2) = 2 ^ (d - 2) - k := by
            have hpow4 : 2 ^ d = 4 * 2 ^ (d - 2) := by
              calc
                2 ^ d = 2 ^ ((d - 2) + 2) := by rw [show (d - 2) + 2 = d by omega]
                _ = 2 ^ (d - 2) * 2 ^ 2 := by rw [Nat.pow_add]
                _ = 2 ^ (d - 2) * 4 := by rfl
                _ = 4 * 2 ^ (d - 2) := by rw [Nat.mul_comm]
            have hrewrite : 2 ^ d - k = (2 ^ (d - 2) - k) + 3 * 2 ^ (d - 2) := by omega
            rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
            omega
          rw [hmod]
          omega
      simp [hy0, hRmod_ne]


/-- An arithmetic shift right of a signed bit-vector is floor division of its
signed value. -/
theorem FAddV3.sshiftRight_toInt {w : Nat} (y : BitVec w) (d : Nat) :
    (BitVec.sshiftRight y d).toInt = y.toInt / ((2 ^ d : Nat) : Int) := by
  rw [BitVec.toInt_sshiftRight, int_shiftRight_eq_ediv]


/-- The signed alignment operand in the far path has the expected integer
value `±Y`. -/
theorem FAddV3.manYSigned_toInt (f : Format) (manY : BitVec (f.mBits + 1))
    (subtract : Bool) :
    (if subtract then -BitVec.zeroExtend (f.mBits + 2) manY
     else BitVec.zeroExtend (f.mBits + 2) manY).toInt
      = if subtract then -(manY.toNat : Int) else (manY.toNat : Int) := by
  have hz : (BitVec.zeroExtend (f.mBits + 2) manY).toInt = manY.toNat := by
    simpa using zeroExtend_toInt manY
  by_cases hsub : subtract
  · simp only [hsub, ite_true]
    rw [BitVec.toInt_neg, hz]
    have hYle : (manY.toNat : Int) ≤ ((2 ^ (f.mBits + 1) : Nat) : Int) := by
      exact_mod_cast Nat.le_of_lt manY.isLt
    have hpow : ((2 ^ (f.mBits + 2) : Nat) : Int) =
        2 * ((2 ^ (f.mBits + 1) : Nat) : Int) := by
      rw [Nat.pow_succ]
      rw [Nat.mul_comm]
      rw [Int.natCast_mul]
      simp
    apply Int.bmod_eq_of_le_mul_two
    · rw [hpow]
      omega
    · rw [hpow]
      omega
  · have hfalse : subtract = false := by cases subtract <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ite_false]
    exact hz


/-- The modular form of the far-path sum: it equals `X` plus the shifted signed
`Y`, all modulo the `mBits+2`-bit width. -/
theorem FAddV3.far_sum_mod (f : Format)
    (manX manY : BitVec (f.mBits + 1)) (subtract : Bool) (d : Nat) :
    let w := f.mBits + 2
    let x := BitVec.zeroExtend w manX
    let y := BitVec.sshiftRight
      (if subtract then -BitVec.zeroExtend w manY else BitVec.zeroExtend w manY) d
    (x + y).toNat =
      (manX.toNat +
        (((if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) /
            ((2 ^ d : Nat) : Int)) % ((2 ^ w : Nat) : Int)).toNat) % 2 ^ w := by
  dsimp
  have hx : (BitVec.zeroExtend (f.mBits + 2) manX).toNat = manX.toNat := by
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hlt := manX.isLt
    have hpow : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 2) := by
      have h2 : 2 ^ (f.mBits + 2) = 2 ^ (f.mBits + 1) * 2 := by rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ (f.mBits + 1) := Nat.two_pow_pos _
      omega
    omega
  have hy : (BitVec.sshiftRight
      (if subtract then -BitVec.zeroExtend (f.mBits + 2) manY
       else BitVec.zeroExtend (f.mBits + 2) manY) d).toNat =
      (((if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) /
        ((2 ^ d : Nat) : Int)) % ((2 ^ (f.mBits + 2) : Nat) : Int)).toNat := by
    rw [bitvec_toNat_eq_mod_toInt]
    congr 1
    rw [FAddV3.sshiftRight_toInt, FAddV3.manYSigned_toInt]
  rw [hx, hy]
  simp


/-- Bounds for the signed quotient `±Y / 2^d` in the far path. -/
theorem FAddV3.far_q_bounds (f : Format)
    (manY : BitVec (f.mBits + 1)) (subtract : Bool) {d : Nat} (hd : 2 ≤ d) :
    -(((2 ^ (f.mBits - 1) : Nat) : Int)) ≤
        (if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) /
          ((2 ^ d : Nat) : Int)
      ∧ (if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) /
          ((2 ^ d : Nat) : Int) < ((2 ^ (f.mBits - 1) : Nat) : Int) := by
  let M : Int := ((2 ^ d : Nat) : Int)
  let B : Int := ((2 ^ (f.mBits - 1) : Nat) : Int)
  change -B ≤
      (if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) / M
    ∧ (if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) / M < B
  have hMpos : 0 < M := by
    dsimp [M]
    have := Nat.two_pow_pos d
    exact_mod_cast this
  have hBpos : 0 < B := by
    dsimp [B]
    have := Nat.two_pow_pos (f.mBits - 1)
    exact_mod_cast this
  have hBM : B * M = ((2 ^ (f.mBits - 1 + d) : Nat) : Int) := by
    dsimp [B, M]
    exact_mod_cast (by rw [← Nat.pow_add] : 2 ^ (f.mBits - 1) * 2 ^ d =
      2 ^ (f.mBits - 1 + d))
  have hBMpos : 0 < B * M := Int.mul_pos hBpos hMpos
  have hlePow : ((2 ^ (f.mBits + 1) : Nat) : Int) ≤ B * M := by
    rw [hBM]
    exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
      (by omega : f.mBits + 1 ≤ f.mBits - 1 + d)
  have hYlt : (manY.toNat : Int) < ((2 ^ (f.mBits + 1) : Nat) : Int) := by
    exact_mod_cast manY.isLt
  have hYleBM : (manY.toNat : Int) < B * M := by omega
  constructor
  · rw [Int.le_ediv_iff_mul_le hMpos]
    by_cases h : subtract <;> simp [h]
    · rw [show (-B) * M = -(B * M) by rw [Int.neg_mul]]
      have hYnonneg : (0 : Int) ≤ (manY.toNat : Int) := Int.natCast_nonneg _
      omega
    · rw [show (-B) * M = -(B * M) by rw [Int.neg_mul]]
      omega
  · rw [Int.ediv_lt_iff_lt_mul hMpos]
    by_cases h : subtract <;> simp [h]
    · omega
    · have hYnonneg : (0 : Int) ≤ (manY.toNat : Int) := Int.natCast_nonneg _
      omega


/-- In the far path, the width-`mBits+2` sum has the exact integer value
`X + (±Y) / 2^d`. -/
theorem FAddV3.far_sum_toInt (f : Format)
    (manX manY : BitVec (f.mBits + 1)) (subtract : Bool) {d : Nat}
    (hd : 2 ≤ d) (hX : 2 ^ f.mBits ≤ manX.toNat) :
    let w := f.mBits + 2
    let x := BitVec.zeroExtend w manX
    let y := BitVec.sshiftRight
      (if subtract then -BitVec.zeroExtend w manY else BitVec.zeroExtend w manY) d
    ((x + y).toNat : Int) =
      (manX.toNat : Int) +
        (if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) /
          ((2 ^ d : Nat) : Int) := by
  intro w x y
  let X := manX.toNat
  let Y := manY.toNat
  let Yint : Int := if subtract then -(Y : Int) else (Y : Int)
  let MD : Int := ((2 ^ d : Nat) : Int)
  let q : Int := Yint / MD
  let MW : Nat := 2 ^ (f.mBits + 2)
  let MWint : Int := ((MW : Nat) : Int)
  let r : Int := q % MWint
  have hq_bounds := FAddV3.far_q_bounds f manY subtract hd
  dsimp at hq_bounds
  have hq_lo : -((2 ^ (f.mBits - 1) : Nat) : Int) ≤ q := by
    dsimp [q, Yint, MD]
    exact hq_bounds.1
  have hq_hi : q < ((2 ^ (f.mBits - 1) : Nat) : Int) := by
    dsimp [q, Yint, MD]
    exact hq_bounds.2
  have hMDpos : 0 < MD := by
    dsimp [MD]
    have := Nat.two_pow_pos d
    exact_mod_cast this
  have hMWpos : (0 : Int) < MWint := by
    dsimp [MWint, MW]
    exact_mod_cast Nat.two_pow_pos (f.mBits + 2)
  have hr_nonneg : 0 ≤ r := by
    dsimp [r]
    exact Int.emod_nonneg q (by omega)
  have hr_lt : r < MWint := by
    dsimp [r]
    exact Int.emod_lt_of_pos q hMWpos
  have hr_cast : (r.toNat : Int) = r := Int.toNat_of_nonneg hr_nonneg
  have hX_lo : ((2 ^ f.mBits : Nat) : Int) ≤ (X : Int) := by
    dsimp [X]
    exact_mod_cast hX
  have hX_hi : (X : Int) < ((2 ^ (f.mBits + 1) : Nat) : Int) := by
    dsimp [X]
    exact_mod_cast manX.isLt
  let B : Int := ((2 ^ (f.mBits - 1) : Nat) : Int)
  have hBle2m : B ≤ ((2 ^ f.mBits : Nat) : Int) := by
    dsimp [B]
    by_cases hm0 : f.mBits = 0
    · rw [hm0]; simp
    · have hle : 2 ^ (f.mBits - 1) ≤ 2 ^ f.mBits :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.mBits - 1 ≤ f.mBits)
      exact_mod_cast hle
  have hBlt2p1 : B < ((2 ^ (f.mBits + 1) : Nat) : Int) := by
    dsimp [B]
    by_cases hm0 : f.mBits = 0
    · rw [hm0]; simp
    · have hlt : 2 ^ (f.mBits - 1) < 2 ^ (f.mBits + 1) :=
        Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : f.mBits - 1 < f.mBits + 1)
      exact_mod_cast hlt
  have hMW_pow : MWint = 2 * ((2 ^ (f.mBits + 1) : Nat) : Int) := by
    dsimp [MWint, MW]
    have hnat : 2 ^ (f.mBits + 2) = 2 * 2 ^ (f.mBits + 1) := by
      calc
        2 ^ (f.mBits + 2) = 2 ^ ((f.mBits + 1) + 1) := by
          rw [show (f.mBits + 1) + 1 = f.mBits + 2 by omega]
        _ = 2 ^ (f.mBits + 1) * 2 := by rw [Nat.pow_succ]
        _ = 2 * 2 ^ (f.mBits + 1) := by rw [Nat.mul_comm]
    exact_mod_cast hnat
  have hXq_nonneg : 0 ≤ (X : Int) + q := by
    have hqlo := hq_lo
    omega
  have hXq_lt : (X : Int) + q < MWint := by
    rw [hMW_pow]
    omega
  have hq_decomp : q = (q / MWint) * MWint + r := by
    dsimp [r]
    exact (Int.ediv_mul_add_emod q MWint).symm
  have hsumq : (X : Int) + q = ((X : Int) + r) + (q / MWint) * MWint := by omega
  have hmod_eq : ((X : Int) + r) % MWint = (X : Int) + q := by
    have h1 : (((X : Int) + r) + (q / MWint) * MWint) % MWint =
        ((X : Int) + r) % MWint :=
      Int.add_mul_emod_self_right ((X : Int) + r) (q / MWint) MWint
    rw [← hsumq] at h1
    rw [Int.emod_eq_of_lt hXq_nonneg hXq_lt] at h1
    exact h1.symm
  let N : Nat := X + r.toNat
  have hNint : (N : Int) = (X : Int) + r := by
    dsimp [N]
    rw [hr_cast]
  have hNmod : ((N % MW : Nat) : Int) = (X : Int) + q := by
    rw [Int.natCast_emod, hNint]
    exact hmod_eq
  have hsum := FAddV3.far_sum_mod f manX manY subtract d
  rw [hsum]
  dsimp [N, X, r, q, Yint, MD, MWint, MW]
  exact hNmod


/-- The actual exponent of a finite nonzero operand lies between `eMin` and
`eMax`. -/
theorem FAddV3.actualFieldExp_bounds (f : Format) (hf : f.Valid)
    (x : BitVec f.width) (hx : f.isFiniteNonzero x) :
    f.eMin ≤ FAddV3.actualFieldExp f (f.expField x) ∧
      FAddV3.actualFieldExp f (f.expField x) ≤ f.eMax := by
  have hw : 2 ≤ f.eBits := hf.1
  let e := f.expField x
  change f.eMin ≤ FAddV3.actualFieldExp f e ∧ FAddV3.actualFieldExp f e ≤ f.eMax
  have hene : e.toNat ≠ 2 ^ f.eBits - 1 := by simpa [e] using hx.1
  have hmax : e.toNat ≤ 2 ^ f.eBits - 1 := Nat.le_sub_one_of_lt e.isLt
  have hlt2 : e.toNat < 2 ^ f.eBits - 1 := Nat.lt_of_le_of_ne hmax hene
  have hpow2 : 2 ≤ 2 ^ f.eBits := pow_two_ge_two f.eBits hw
  have hele : e.toNat ≤ 2 ^ f.eBits - 2 := by
    have h1 := Nat.le_sub_one_of_lt hlt2
    have hsub : (2 ^ f.eBits - 1) - 1 = 2 ^ f.eBits - 2 := by omega
    rwa [hsub] at h1
  unfold FAddV3.actualFieldExp
  by_cases he0 : e.toNat = 0
  · simp [he0]
    have hpow : 2 ≤ 2 ^ (f.eBits - 1) := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
        (by omega : 1 ≤ f.eBits - 1)
      simpa using h
    have hbias : 1 ≤ f.bias := by
      unfold Format.bias
      omega
    unfold Format.eMin Format.eMax
    omega
  · have he1 : 1 ≤ e.toNat := by omega
    simp [he0]
    constructor
    · unfold Format.eMin
      omega
    · unfold Format.eMax
      have hpow : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) := by
        calc
          2 ^ f.eBits = 2 ^ ((f.eBits - 1) + 1) := by
            rw [show (f.eBits - 1) + 1 = f.eBits by omega]
          _ = 2 ^ (f.eBits - 1) * 2 := by rw [Nat.pow_succ]
          _ = 2 * 2 ^ (f.eBits - 1) := by rw [Nat.mul_comm]
      have hb : f.bias = 2 ^ (f.eBits - 1) - 1 := rfl
      have hbias2 : 2 * f.bias = 2 ^ f.eBits - 2 := by
        rw [hb, hpow]
        have hApos : 1 ≤ 2 ^ (f.eBits - 1) := Nat.one_le_two_pow
        omega
      omega


/-- Projection lemmas for the sorted operand bundle. -/
theorem FAddV3.sortOperands_signX (f : Format) (a b : BitVec f.width) :
    (FAddV3.sortOperands f a b).signX =
      (if f.expField a < f.expField b then (f.signField b).getLsbD 0
       else (f.signField a).getLsbD 0) := rfl

theorem FAddV3.sortOperands_subtract (f : Format) (a b : BitVec f.width) :
    (FAddV3.sortOperands f a b).subtract =
      ((f.signField a).getLsbD 0 != (f.signField b).getLsbD 0) := rfl

theorem FAddV3.sortOperands_expX (f : Format) (a b : BitVec f.width) :
    (FAddV3.sortOperands f a b).expX =
      (if f.expField a < f.expField b then
        FAddV3.expActualOf f (f.expField b) (f.manField b)
       else FAddV3.expActualOf f (f.expField a) (f.manField a)) := rfl

theorem FAddV3.sortOperands_expY (f : Format) (a b : BitVec f.width) :
    (FAddV3.sortOperands f a b).expY =
      (if f.expField a < f.expField b then
        FAddV3.expActualOf f (f.expField a) (f.manField a)
       else FAddV3.expActualOf f (f.expField b) (f.manField b)) := rfl

theorem FAddV3.sortOperands_manX (f : Format) (a b : BitVec f.width) :
    (FAddV3.sortOperands f a b).manX =
      (if f.expField a < f.expField b then
        FAddV3.manActualOf f (f.expField b) (f.manField b)
       else FAddV3.manActualOf f (f.expField a) (f.manField a)) := rfl

theorem FAddV3.sortOperands_manY (f : Format) (a b : BitVec f.width) :
    (FAddV3.sortOperands f a b).manY =
      (if f.expField a < f.expField b then
        FAddV3.manActualOf f (f.expField a) (f.manField a)
       else FAddV3.manActualOf f (f.expField b) (f.manField b)) := rfl

theorem FAddV3.sortOperands_d (f : Format) (a b : BitVec f.width) :
    (FAddV3.sortOperands f a b).d =
      ((FAddV3.sortOperands f a b).expX -
        (FAddV3.sortOperands f a b).expY).toNat := rfl


/-- The sorted operands have `expY ≤ expX` as signed actual exponents. -/
theorem FAddV3.sortOperands_exp_order (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FAddV3.sortOperands f a b).expY.toInt ≤
      (FAddV3.sortOperands f a b).expX.toInt := by
  by_cases hlt : f.expField a < f.expField b
  · have hle : (f.expField a).toNat ≤ (f.expField b).toNat :=
      Nat.le_of_lt (BitVec.lt_def.mp hlt)
    have hm := FAddV3.actualFieldExp_mono f (f.expField a) (f.expField b) hle
    rw [FAddV3.sortOperands_expX, FAddV3.sortOperands_expY]
    simp [hlt]
    rw [FAddV3.expActualOf_toInt_field f hf a ha,
      FAddV3.expActualOf_toInt_field f hf b hb]
    exact hm
  · have hnot : ¬ (f.expField a).toNat < (f.expField b).toNat := by
      intro h
      exact hlt (BitVec.lt_def.mpr h)
    have hle : (f.expField b).toNat ≤ (f.expField a).toNat := by omega
    have hm := FAddV3.actualFieldExp_mono f (f.expField b) (f.expField a) hle
    rw [FAddV3.sortOperands_expX, FAddV3.sortOperands_expY]
    simp [hlt]
    rw [FAddV3.expActualOf_toInt_field f hf b hb,
      FAddV3.expActualOf_toInt_field f hf a ha]
    exact hm

/-- The total span of finite nonzero actual exponents is below `2^eBits`. -/
theorem FAddV3.eMax_sub_eMin_lt (f : Format) (hf : f.Valid) :
    f.eMax - f.eMin < ((2 ^ f.eBits : Nat) : Int) := by
  have hw : 2 ≤ f.eBits := hf.1
  have hpow : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) := by
    calc
      2 ^ f.eBits = 2 ^ ((f.eBits - 1) + 1) := by
        rw [show (f.eBits - 1) + 1 = f.eBits by omega]
      _ = 2 ^ (f.eBits - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (f.eBits - 1) := by rw [Nat.mul_comm]
  have hb : f.bias = 2 ^ (f.eBits - 1) - 1 := rfl
  unfold Format.eMax Format.eMin
  omega


/-- The sorted exponent difference is the ordinary integer difference. -/
theorem FAddV3.sortOperands_d_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FAddV3.sortOperands f a b).d =
      ((FAddV3.sortOperands f a b).expX.toInt -
        (FAddV3.sortOperands f a b).expY.toInt).toNat := by
  let s := FAddV3.sortOperands f a b
  have hord : s.expY.toInt ≤ s.expX.toInt :=
    FAddV3.sortOperands_exp_order f hf a b ha hb
  have hspan := FAddV3.eMax_sub_eMin_lt f hf
  have hdiff_lt : s.expX.toInt - s.expY.toInt < ((2 ^ f.eBits : Nat) : Int) := by
    by_cases hlt : f.expField a < f.expField b
    · have hx : s.expX = FAddV3.expActualOf f (f.expField b) (f.manField b) := by
        dsimp [s]
        rw [FAddV3.sortOperands_expX]
        simp [hlt]
      have hy : s.expY = FAddV3.expActualOf f (f.expField a) (f.manField a) := by
        dsimp [s]
        rw [FAddV3.sortOperands_expY]
        simp [hlt]
      rw [hx, hy, FAddV3.expActualOf_toInt_field f hf b hb,
        FAddV3.expActualOf_toInt_field f hf a ha]
      have hbndb := FAddV3.actualFieldExp_bounds f hf b hb
      have hbnda := FAddV3.actualFieldExp_bounds f hf a ha
      omega
    · have hx : s.expX = FAddV3.expActualOf f (f.expField a) (f.manField a) := by
        dsimp [s]
        rw [FAddV3.sortOperands_expX]
        simp [hlt]
      have hy : s.expY = FAddV3.expActualOf f (f.expField b) (f.manField b) := by
        dsimp [s]
        rw [FAddV3.sortOperands_expY]
        simp [hlt]
      rw [hx, hy, FAddV3.expActualOf_toInt_field f hf a ha,
        FAddV3.expActualOf_toInt_field f hf b hb]
      have hbndb := FAddV3.actualFieldExp_bounds f hf b hb
      have hbnda := FAddV3.actualFieldExp_bounds f hf a ha
      omega
  have hsub := FAddV3.bitvec_sub_toNat_of_nonneg f.eBits s.expX s.expY
    s.expX.toInt s.expY.toInt rfl rfl hord hdiff_lt
  change s.d = (s.expX.toInt - s.expY.toInt).toNat
  rw [show s.d = (s.expX - s.expY).toNat by
    dsimp [s]
    exact FAddV3.sortOperands_d f a b]
  exact hsub

/-- The X scale is the Y scale plus the sorted exponent difference. -/
theorem FAddV3.sortOperands_scale_diff (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FAddV3.scaleActual f (FAddV3.sortOperands f a b).expX =
      FAddV3.scaleActual f (FAddV3.sortOperands f a b).expY +
        (FAddV3.sortOperands f a b).d := by
  let s := FAddV3.sortOperands f a b
  have hord : s.expY.toInt ≤ s.expX.toInt :=
    FAddV3.sortOperands_exp_order f hf a b ha hb
  have hd_eq : s.d = (s.expX.toInt - s.expY.toInt).toNat :=
    FAddV3.sortOperands_d_eq f hf a b ha hb
  have hYgeE : f.eMin ≤ s.expY.toInt := by
    by_cases hlt : f.expField a < f.expField b
    · have hy : s.expY = FAddV3.expActualOf f (f.expField a) (f.manField a) := by
        dsimp [s]
        rw [FAddV3.sortOperands_expY]
        simp [hlt]
      rw [hy, FAddV3.expActualOf_toInt_field f hf a ha]
      exact (FAddV3.actualFieldExp_bounds f hf a ha).1
    · have hy : s.expY = FAddV3.expActualOf f (f.expField b) (f.manField b) := by
        dsimp [s]
        rw [FAddV3.sortOperands_expY]
        simp [hlt]
      rw [hy, FAddV3.expActualOf_toInt_field f hf b hb]
      exact (FAddV3.actualFieldExp_bounds f hf b hb).1
  have h1 : 0 ≤ s.expY.toInt - f.eMin := by omega
  have h2 : 0 ≤ s.expX.toInt - s.expY.toInt := by omega
  have hXeq : s.expX.toInt - f.eMin =
      (s.expY.toInt - f.eMin) + (s.expX.toInt - s.expY.toInt) := by omega
  dsimp [FAddV3.scaleActual]
  rw [hd_eq, hXeq, Int.toNat_add h1 h2]


/-- Combining two signed magnitudes into the sorted-mixture form used by the
far and close paths. -/
theorem FAddV3.signed_sum_eq (sa sb : Bool) (Ua Ub : Int) :
    (if sa then -Ua else Ua) + (if sb then -Ub else Ub)
      = (if sa then (-1 : Int) else 1) *
          (Ua + (if sa != sb then -Ub else Ub)) := by
  cases sa <;> cases sb <;> simp <;> omega


/-- The exact signed sum, expressed in terms of the raw operand fields and the
field comparison used by step 1. -/
theorem FAddV3.exactSum_eq_if (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    let expA := f.expField a
    let expB := f.expField b
    let manA := f.manField a
    let manB := f.manField b
    let signA := (f.signField a).getLsbD 0
    let signB := (f.signField b).getLsbD 0
    let Ua : Int :=
      ((FAddV3.manActualOf f expA manA).toNat : Int) *
        ((2 ^ FAddV3.actualScale f expA manA : Nat) : Int)
    let Ub : Int :=
      ((FAddV3.manActualOf f expB manB).toNat : Int) *
        ((2 ^ FAddV3.actualScale f expB manB : Nat) : Int)
    FAddV3.exactSum f a b =
      if expA < expB then
        (if signB then (-1 : Int) else 1) *
          (Ub + if signA = signB then Ua else -Ua)
      else
        (if signA then (-1 : Int) else 1) *
          (Ua + if signA = signB then Ub else -Ub) := by
  intro expA expB manA manB signA signB Ua Ub
  have hexact : FAddV3.exactSum f a b =
      (if signA then -Ua else Ua) + (if signB then -Ub else Ub) := by
    dsimp [signA, signB, Ua, Ub, expA, manA, expB, manB]
    unfold FAddV3.exactSum FAddV3.signedUnits
    rw [FAddV3.magnitudeUnits_eq f hf a ha, FAddV3.magnitudeUnits_eq f hf b hb]
    simp [Int.natCast_mul]
  rw [hexact]
  by_cases hlt : expA < expB
  · simp only [hlt, ite_true]
    rw [Int.add_comm (if signA then (-Ua) else Ua) (if signB then (-Ub) else Ub)]
    rw [FAddV3.signed_sum_eq signB signA Ub Ua]
    have hcond : (if signB != signA then -Ua else Ua) =
        (if signA = signB then Ua else -Ua) := by
      cases signA <;> cases signB <;> simp
    rw [hcond]
  · simp only [hlt, ite_false]
    rw [FAddV3.signed_sum_eq signA signB Ua Ub]
    have hcond : (if signA != signB then -Ub else Ub) =
        (if signA = signB then Ub else -Ub) := by
      cases signA <;> cases signB <;> simp
    rw [hcond]


/-- The exact signed sum in terms of the sorted operand bundle. -/
theorem FAddV3.exactSum_eq_sorted (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    let s := FAddV3.sortOperands f a b
    FAddV3.exactSum f a b =
      (if s.signX then (-1 : Int) else 1) *
        (((s.manX.toNat : Int) *
            ((2 ^ FAddV3.scaleActual f s.expX : Nat) : Int)) +
          (if s.subtract then
            -((s.manY.toNat : Int) *
                ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int))
           else
            ((s.manY.toNat : Int) *
                ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int)))) := by
  intro s
  rw [FAddV3.exactSum_eq_if f hf a b ha hb]
  dsimp [s, FAddV3.sortOperands]
  by_cases hlt : f.expField a < f.expField b
  · simp [hlt, FAddV3.scaleActual_expActualOf]
  · simp [hlt, FAddV3.scaleActual_expActualOf]


/-- The far-path sum lies in `[2^(mBits-1), 2^(mBits+2))`. -/
theorem FAddV3.far_sum_bounds (f : Format) (hf : f.Valid)
    (manX manY : BitVec (f.mBits + 1)) (subtract : Bool) {d : Nat}
    (hd : 2 ≤ d) (hX : 2 ^ f.mBits ≤ manX.toNat) :
    let w := f.mBits + 2
    let x := BitVec.zeroExtend w manX
    let y := BitVec.sshiftRight
      (if subtract then -BitVec.zeroExtend w manY else BitVec.zeroExtend w manY) d
    2 ^ (f.mBits - 1) ≤ (x + y).toNat ∧ (x + y).toNat < 2 ^ (f.mBits + 2) := by
  intro w x y
  have hm1 : 1 ≤ f.mBits := hf.2
  have hsumInt := FAddV3.far_sum_toInt f manX manY subtract hd hX
  dsimp at hsumInt
  have hq := FAddV3.far_q_bounds f manY subtract hd
  dsimp at hq
  have hqlo : -((2 ^ (f.mBits - 1) : Nat) : Int) ≤
      (if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) /
        ((2 ^ d : Nat) : Int) := hq.1
  have hqhi : (if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) /
        ((2 ^ d : Nat) : Int) < ((2 ^ (f.mBits - 1) : Nat) : Int) := hq.2
  have hXlo : ((2 ^ f.mBits : Nat) : Int) ≤ (manX.toNat : Int) := by
    exact_mod_cast hX
  have hXhi : (manX.toNat : Int) < ((2 ^ (f.mBits + 1) : Nat) : Int) := by
    exact_mod_cast manX.isLt
  have hAcast : (((x + y).toNat) : Int) =
      (manX.toNat : Int) +
        (if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) /
          ((2 ^ d : Nat) : Int) := hsumInt
  have hAloInt : ((2 ^ (f.mBits - 1) : Nat) : Int) ≤ ((x + y).toNat : Int) := by
    rw [hAcast]
    have hX2B : ((2 ^ f.mBits : Nat) : Int) =
        2 * ((2 ^ (f.mBits - 1) : Nat) : Int) := by
      have hpow : 2 ^ f.mBits = 2 * 2 ^ (f.mBits - 1) := by
        calc
          2 ^ f.mBits = 2 ^ ((f.mBits - 1) + 1) := by
            rw [show (f.mBits - 1) + 1 = f.mBits by omega]
          _ = 2 ^ (f.mBits - 1) * 2 := by rw [Nat.pow_succ]
          _ = 2 * 2 ^ (f.mBits - 1) := by rw [Nat.mul_comm]
      exact_mod_cast hpow
    omega
  have hAhiInt : ((x + y).toNat : Int) < ((2 ^ (f.mBits + 2) : Nat) : Int) := by
    rw [hAcast]
    have hlePow : ((2 ^ (f.mBits - 1) : Nat) : Int) ≤
        ((2 ^ (f.mBits + 1) : Nat) : Int) := by
      exact_mod_cast Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2)
        (by omega : f.mBits - 1 ≤ f.mBits + 1)
    have hpow : ((2 ^ (f.mBits + 2) : Nat) : Int) =
        2 * ((2 ^ (f.mBits + 1) : Nat) : Int) := by
      have hnat : 2 ^ (f.mBits + 2) = 2 * 2 ^ (f.mBits + 1) := by
        calc
          2 ^ (f.mBits + 2) = 2 ^ ((f.mBits + 1) + 1) := by
            rw [show (f.mBits + 1) + 1 = f.mBits + 2 by omega]
          _ = 2 ^ (f.mBits + 1) * 2 := by rw [Nat.pow_succ]
          _ = 2 * 2 ^ (f.mBits + 1) := by rw [Nat.mul_comm]
      exact_mod_cast hnat
    rw [hpow]
    omega
  constructor
  · exact_mod_cast hAloInt
  · exact_mod_cast hAhiInt


/-- The signed alignment operand and its quotient/remainder decomposition. -/
theorem FAddV3.far_rem_decomp (f : Format) (manY : BitVec (f.mBits + 1))
    (subtract : Bool) (d : Nat) :
    let ySigned := if subtract then -BitVec.zeroExtend (f.mBits + 2) manY
      else BitVec.zeroExtend (f.mBits + 2) manY
    let Yint : Int := if subtract then -(manY.toNat : Int) else (manY.toNat : Int)
    Yint = (Yint / ((2 ^ d : Nat) : Int)) * ((2 ^ d : Nat) : Int) +
      (FAddV3.remOf ySigned d : Int) ∧
    FAddV3.remOf ySigned d < 2 ^ d := by
  intro ySigned Yint
  have hrem : ((FAddV3.remOf ySigned d : Nat) : Int) =
      Yint % ((2 ^ d : Nat) : Int) := by
    unfold FAddV3.remOf
    rw [FAddV3.manYSigned_toInt f manY subtract]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by
      have hpos := Nat.two_pow_pos d
      have : (0 : Int) < ((2 ^ d : Nat) : Int) := by exact_mod_cast hpos
      omega))
  have hdec := Int.ediv_mul_add_emod Yint ((2 ^ d : Nat) : Int)
  constructor
  · rw [hrem]
    exact hdec.symm
  · exact FAddV3.remOf_lt ySigned d


/-- The lower sorted actual exponent is never below `eMin`. -/
theorem FAddV3.sortOperands_expY_ge_eMin (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    f.eMin ≤ (FAddV3.sortOperands f a b).expY.toInt := by
  let s := FAddV3.sortOperands f a b
  change f.eMin ≤ s.expY.toInt
  by_cases hlt : f.expField a < f.expField b
  · have hy : s.expY = FAddV3.expActualOf f (f.expField a) (f.manField a) := by
      dsimp [s]
      rw [FAddV3.sortOperands_expY]
      simp [hlt]
    rw [hy, FAddV3.expActualOf_toInt_field f hf a ha]
    exact (FAddV3.actualFieldExp_bounds f hf a ha).1
  · have hy : s.expY = FAddV3.expActualOf f (f.expField b) (f.manField b) := by
      dsimp [s]
      rw [FAddV3.sortOperands_expY]
      simp [hlt]
    rw [hy, FAddV3.expActualOf_toInt_field f hf b hb]
    exact (FAddV3.actualFieldExp_bounds f hf b hb).1

/-- In the far case the larger-exponent significand is normal, so it has its
implicit leading one. -/
theorem FAddV3.sortOperands_far_X_normal (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) :
    2 ^ f.mBits ≤ (FAddV3.sortOperands f a b).manX.toNat := by
  let s := FAddV3.sortOperands f a b
  change 2 ^ f.mBits ≤ s.manX.toNat
  have hYge : f.eMin ≤ s.expY.toInt :=
    FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hord : s.expY.toInt ≤ s.expX.toInt :=
    FAddV3.sortOperands_exp_order f hf a b ha hb
  have hd_eq : s.d = (s.expX.toInt - s.expY.toInt).toNat :=
    FAddV3.sortOperands_d_eq f hf a b ha hb
  have hdiff_nonneg : 0 ≤ s.expX.toInt - s.expY.toInt := by omega
  have hdInt : s.expX.toInt - s.expY.toInt = (s.d : Int) := by
    have hcast := Int.toNat_of_nonneg hdiff_nonneg
    rw [← hd_eq] at hcast
    omega
  have hXge : f.eMin + 2 ≤ s.expX.toInt := by
    have hfarInt : (2 : Int) ≤ (s.d : Int) := by exact_mod_cast hfar
    have hY := hYge
    have hD := hdInt
    omega
  by_cases hlt : f.expField a < f.expField b
  · have hman : s.manX = FAddV3.manActualOf f (f.expField b) (f.manField b) := by
      dsimp [s]
      rw [FAddV3.sortOperands_manX]
      simp [hlt]
    have hexp : s.expX = FAddV3.expActualOf f (f.expField b) (f.manField b) := by
      dsimp [s]
      rw [FAddV3.sortOperands_expX]
      simp [hlt]
    have hnotSub : FAddV3.isSubnormalField f (f.expField b) (f.manField b) ≠ true := by
      intro hsub
      have hto := FAddV3.expActualOf_toInt_subnormal f hf (f.expField b) (f.manField b) hsub
      rw [hexp, hto] at hXge
      omega
    have hfalse : FAddV3.isSubnormalField f (f.expField b) (f.manField b) = false := by
      cases h : FAddV3.isSubnormalField f (f.expField b) (f.manField b) <;> simp_all
    rw [hman, FAddV3.manActualOf_toNat, hfalse]
    simp
  · have hman : s.manX = FAddV3.manActualOf f (f.expField a) (f.manField a) := by
      dsimp [s]
      rw [FAddV3.sortOperands_manX]
      simp [hlt]
    have hexp : s.expX = FAddV3.expActualOf f (f.expField a) (f.manField a) := by
      dsimp [s]
      rw [FAddV3.sortOperands_expX]
      simp [hlt]
    have hnotSub : FAddV3.isSubnormalField f (f.expField a) (f.manField a) ≠ true := by
      intro hsub
      have hto := FAddV3.expActualOf_toInt_subnormal f hf (f.expField a) (f.manField a) hsub
      rw [hexp, hto] at hXge
      omega
    have hfalse : FAddV3.isSubnormalField f (f.expField a) (f.manField a) = false := by
      cases h : FAddV3.isSubnormalField f (f.expField a) (f.manField a) <;> simp_all
    rw [hman, FAddV3.manActualOf_toNat, hfalse]
    simp


/-- Explicit-field form of `exactSum_eq_sorted`. -/
theorem FAddV3.exactSum_eq_sorted_explicit (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    FAddV3.exactSum f a b =
      (if (FAddV3.sortOperands f a b).signX then (-1 : Int) else 1) *
        ((((FAddV3.sortOperands f a b).manX.toNat : Int) *
            ((2 ^ FAddV3.scaleActual f (FAddV3.sortOperands f a b).expX : Nat) : Int)) +
          (if (FAddV3.sortOperands f a b).subtract then
            -(((FAddV3.sortOperands f a b).manY.toNat : Int) *
                ((2 ^ FAddV3.scaleActual f (FAddV3.sortOperands f a b).expY : Nat) : Int))
           else
            (((FAddV3.sortOperands f a b).manY.toNat : Int) *
                ((2 ^ FAddV3.scaleActual f (FAddV3.sortOperands f a b).expY : Nat) : Int)))) := by
  simpa using FAddV3.exactSum_eq_sorted f hf a b ha hb


/-- In the far path the rounded magnitude equals `A * 2^scaleX + rem *
2^scaleY`, where `A` is the width-`mBits+2` sum and `rem` is the discarded
tail of the shifted signed `Y`. -/
theorem FAddV3.far_magnitude_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) :
    let s := FAddV3.sortOperands f a b
    let A := FAddV3.farSum f s.manX s.manY s.subtract s.d
    let rem := FAddV3.remOf (FAddV3.manYSigned f s.manY s.subtract) s.d
    FAddV3.resultMagnitude f a b =
      A.toNat * 2 ^ FAddV3.scaleActual f s.expX +
        rem * 2 ^ FAddV3.scaleActual f s.expY := by
  intro s A rem
  let X := s.manX.toNat
  let Y := s.manY.toNat
  let Yint : Int := if s.subtract then -(Y : Int) else (Y : Int)
  let D : Int := ((2 ^ s.d : Nat) : Int)
  let q : Int := Yint / D
  let scaleX := FAddV3.scaleActual f s.expX
  let scaleY := FAddV3.scaleActual f s.expY
  let PX : Int := ((2 ^ scaleX : Nat) : Int)
  let PY : Int := ((2 ^ scaleY : Nat) : Int)
  let Pd : Int := ((2 ^ s.d : Nat) : Int)
  have hXnormal : 2 ^ f.mBits ≤ X :=
    FAddV3.sortOperands_far_X_normal f hf a b ha hb hfar
  have hsumInt : (A.toNat : Int) = (X : Int) + q := by
    have h := FAddV3.far_sum_toInt f s.manX s.manY s.subtract hfar hXnormal
    simpa [A, X, Yint, D, q, FAddV3.farSum, FAddV3.manYAfterShift,
      FAddV3.manYSigned] using h
  have hremDecomp : Yint = q * D + (rem : Int) := by
    have h := FAddV3.far_rem_decomp f s.manY s.subtract s.d
    dsimp at h
    simpa [Yint, D, q, Y, rem, FAddV3.manYSigned] using h.1
  have hscale : scaleX = scaleY + s.d := by
    dsimp [scaleX, scaleY]
    exact FAddV3.sortOperands_scale_diff f hf a b ha hb
  have hP : PX = PY * Pd := by
    dsimp [PX, PY, Pd]
    have hnat : 2 ^ scaleX = 2 ^ scaleY * 2 ^ s.d := by
      rw [hscale, Nat.pow_add]
    exact_mod_cast hnat
  let Vint : Int := (A.toNat : Int) * PX + (rem : Int) * PY
  let Vnat : Nat := A.toNat * 2 ^ scaleX + rem * 2 ^ scaleY
  have hVcast : Vint = (Vnat : Int) := by
    simp [Vint, Vnat, PX, PY]
  have hYterm : (if s.subtract then
        -((s.manY.toNat : Int) * ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int))
      else
        ((s.manY.toNat : Int) * ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int)))
      = Yint * PY := by
    dsimp [Yint, PY, scaleY, Y]
    cases s.subtract <;> simp [Int.neg_mul]
  have hs_eq : FAddV3.sortOperands f a b = s := rfl
  have hExact : FAddV3.exactSum f a b =
      (if s.signX then (-1 : Int) else 1) *
        ((X : Int) * PX + Yint * PY) := by
    have h := FAddV3.exactSum_eq_sorted_explicit f hf a b ha hb
    rw [hs_eq] at h
    rw [hYterm] at h
    simpa [X, PX, PY, scaleX, scaleY] using h
  have hExpr : (X : Int) * PX + Yint * PY = Vint := by
    dsimp [Vint]
    rw [hsumInt, hremDecomp]
    calc
      (X : Int) * PX + (q * D + (rem : Int)) * PY
          = (X : Int) * PX + (q * D * PY + (rem : Int) * PY) := by
            rw [Int.add_mul]
      _ = (X : Int) * PX + (q * (D * PY) + (rem : Int) * PY) := by
            rw [Int.mul_assoc]
      _ = (X : Int) * PX + (q * (PY * D) + (rem : Int) * PY) := by
            rw [Int.mul_comm D PY]
      _ = (X : Int) * PX + (q * PX + (rem : Int) * PY) := by
            rw [← hP]
      _ = ((X : Int) * PX + q * PX) + (rem : Int) * PY := by
            rw [Int.add_assoc]
      _ = ((X : Int) + q) * PX + (rem : Int) * PY := by
            rw [← Int.add_mul]
  have hMag : FAddV3.resultMagnitude f a b = Vnat := by
    unfold FAddV3.resultMagnitude
    rw [hExact, hExpr]
    by_cases hs : s.signX = true
    · rw [ite_eq_left hs]
      simp only [Int.neg_one_mul]
      rw [hVcast, Int.natAbs_neg, Int.natAbs_natCast]
    · rw [ite_eq_right hs]
      simp only [Int.one_mul]
      rw [hVcast, Int.natAbs_natCast]
  exact hMag


/-- The exact signed sum in the far path is the sign of the larger operand
times `V = A * 2^scaleX + rem * 2^scaleY`. -/
theorem FAddV3.far_exactSum_eq_signed (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) :
    let s := FAddV3.sortOperands f a b
    let A := FAddV3.farSum f s.manX s.manY s.subtract s.d
    let rem := FAddV3.remOf (FAddV3.manYSigned f s.manY s.subtract) s.d
    let scaleX := FAddV3.scaleActual f s.expX
    let scaleY := FAddV3.scaleActual f s.expY
    let V := A.toNat * 2 ^ scaleX + rem * 2 ^ scaleY
    FAddV3.exactSum f a b =
      (if s.signX then (-1 : Int) else 1) * (V : Int) := by
  intro s A rem scaleX scaleY V
  let X := s.manX.toNat
  let Y := s.manY.toNat
  let Yint : Int := if s.subtract then -(Y : Int) else (Y : Int)
  let D : Int := ((2 ^ s.d : Nat) : Int)
  let q : Int := Yint / D
  let PX : Int := ((2 ^ scaleX : Nat) : Int)
  let PY : Int := ((2 ^ scaleY : Nat) : Int)
  let Pd : Int := ((2 ^ s.d : Nat) : Int)
  have hXnormal : 2 ^ f.mBits ≤ X :=
    FAddV3.sortOperands_far_X_normal f hf a b ha hb hfar
  have hsumInt : (A.toNat : Int) = (X : Int) + q := by
    have h := FAddV3.far_sum_toInt f s.manX s.manY s.subtract hfar hXnormal
    simpa [A, X, Yint, D, q, FAddV3.farSum, FAddV3.manYAfterShift,
      FAddV3.manYSigned] using h
  have hremDecomp : Yint = q * D + (rem : Int) := by
    have h := FAddV3.far_rem_decomp f s.manY s.subtract s.d
    dsimp at h
    simpa [Yint, D, q, Y, rem, FAddV3.manYSigned] using h.1
  have hscale : scaleX = scaleY + s.d := by
    dsimp [scaleX, scaleY]
    exact FAddV3.sortOperands_scale_diff f hf a b ha hb
  have hP : PX = PY * Pd := by
    dsimp [PX, PY, Pd]
    have hnat : 2 ^ scaleX = 2 ^ scaleY * 2 ^ s.d := by
      rw [hscale, Nat.pow_add]
    exact_mod_cast hnat
  let Vint : Int := (A.toNat : Int) * PX + (rem : Int) * PY
  have hVcast : Vint = (V : Int) := by
    simp [Vint, V, PX, PY]
  have hYterm : (if s.subtract then
        -((s.manY.toNat : Int) * ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int))
      else
        ((s.manY.toNat : Int) * ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int)))
      = Yint * PY := by
    dsimp [Yint, PY, scaleY, Y]
    cases s.subtract <;> simp [Int.neg_mul]
  have hs_eq : FAddV3.sortOperands f a b = s := rfl
  have hExact : FAddV3.exactSum f a b =
      (if s.signX then (-1 : Int) else 1) *
        ((X : Int) * PX + Yint * PY) := by
    have h := FAddV3.exactSum_eq_sorted_explicit f hf a b ha hb
    rw [hs_eq] at h
    rw [hYterm] at h
    simpa [X, PX, PY, scaleX, scaleY] using h
  have hExpr : (X : Int) * PX + Yint * PY = Vint := by
    dsimp [Vint]
    rw [hsumInt, hremDecomp]
    calc
      (X : Int) * PX + (q * D + (rem : Int)) * PY
          = (X : Int) * PX + (q * D * PY + (rem : Int) * PY) := by
            rw [Int.add_mul]
      _ = (X : Int) * PX + (q * (D * PY) + (rem : Int) * PY) := by
            rw [Int.mul_assoc]
      _ = (X : Int) * PX + (q * (PY * D) + (rem : Int) * PY) := by
            rw [Int.mul_comm D PY]
      _ = (X : Int) * PX + (q * PX + (rem : Int) * PY) := by
            rw [← hP]
      _ = ((X : Int) * PX + q * PX) + (rem : Int) * PY := by
            rw [Int.add_assoc]
      _ = ((X : Int) + q) * PX + (rem : Int) * PY := by
            rw [← Int.add_mul]
  rw [hExact, hExpr, hVcast]


/-- The far-path result sign is the sign of the larger operand. -/
theorem FAddV3.far_resultSign_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode) :
    FAddV3.resultSign f a b rm = (FAddV3.sortOperands f a b).signX := by
  let s := FAddV3.sortOperands f a b
  let A := FAddV3.farSum f s.manX s.manY s.subtract s.d
  let rem := FAddV3.remOf (FAddV3.manYSigned f s.manY s.subtract) s.d
  let scaleX := FAddV3.scaleActual f s.expX
  let scaleY := FAddV3.scaleActual f s.expY
  let V := A.toNat * 2 ^ scaleX + rem * 2 ^ scaleY
  change FAddV3.resultSign f a b rm = s.signX
  let X := s.manX.toNat
  have hXnormal : 2 ^ f.mBits ≤ X :=
    FAddV3.sortOperands_far_X_normal f hf a b ha hb hfar
  have hsum := FAddV3.far_sum_bounds f hf s.manX s.manY s.subtract hfar hXnormal
  have hlow : 2 ^ (f.mBits - 1) ≤ A.toNat := by
    simpa [A, FAddV3.farSum, FAddV3.manYAfterShift, FAddV3.manYSigned] using hsum.1
  have hApos : 0 < A.toNat := by
    have hpow : 1 ≤ 2 ^ (f.mBits - 1) := Nat.one_le_two_pow
    omega
  have hVpos : 0 < V := by
    dsimp [V]
    have hp : 0 < 2 ^ scaleX := Nat.two_pow_pos _
    have h1 : 0 < A.toNat * 2 ^ scaleX := Nat.mul_pos hApos hp
    have h2 : 0 ≤ rem * 2 ^ scaleY := Nat.zero_le _
    omega
  have hVint : (0 : Int) < (V : Int) := by exact_mod_cast hVpos
  have hdec := FAddV3.far_exactSum_eq_signed f hf a b ha hb hfar
  dsimp at hdec
  have hdec' : FAddV3.exactSum f a b =
      (if s.signX then (-1 : Int) else 1) * (V : Int) := by
    simpa [s, A, rem, scaleX, scaleY, V] using hdec
  cases hs : s.signX
  · simp only [hs, Bool.false_eq_true, ite_false, Int.one_mul] at hdec'
    have hval : FAddV3.exactSum f a b = (V : Int) := hdec'
    have hne : FAddV3.exactSum f a b ≠ 0 := by omega
    have hnotneg : ¬ FAddV3.exactSum f a b < 0 := by omega
    rw [FAddV3.resultSign]
    simp [hne, hnotneg]
  · simp only [hs, ite_true, Int.neg_one_mul] at hdec'
    have hval : FAddV3.exactSum f a b = -(V : Int) := hdec'
    have hne : FAddV3.exactSum f a b ≠ 0 := by omega
    have hneg : FAddV3.exactSum f a b < 0 := by omega
    rw [FAddV3.resultSign]
    simp [hne, hneg]


/-- Recovering an actual exponent from its scale and `eMin`. -/
theorem FAddV3.expToInt_eq_scaleActual_add_eMin (f : Format)
    (x : BitVec f.eBits) (h : f.eMin ≤ x.toInt) :
    x.toInt = (FAddV3.scaleActual f x : Int) + f.eMin := by
  have hdiff : 0 ≤ x.toInt - f.eMin := by omega
  have hcast := Int.toNat_of_nonneg hdiff
  dsimp [FAddV3.scaleActual]
  omega

/-- Adding one to an actual exponent, under the no-overflow bound, adds one to
its integer value. -/
theorem FAddV3.actualExp_add_one_toInt (f : Format) (hf : f.Valid)
    (x : BitVec f.eBits) (hlo : f.eMin ≤ x.toInt)
    (hhi : x.toInt + 1 ≤ f.eMax) :
    (x + BitVec.ofNat f.eBits 1).toInt = x.toInt + 1 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hpow : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) := by
    calc
      2 ^ f.eBits = 2 ^ ((f.eBits - 1) + 1) := by
        rw [show (f.eBits - 1) + 1 = f.eBits by omega]
      _ = 2 ^ (f.eBits - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (f.eBits - 1) := by rw [Nat.mul_comm]
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) := by
    exact_mod_cast hpow
  have hbI : (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := bias_intCast f
  rw [BitVec.toInt_add, ofNat_one_toInt f hf]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ f.eBits)
  · have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    rw [hpowI]
    omega
  · have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    rw [hpowI]
    omega

/-- Subtracting one from an actual exponent, under the no-underflow bound,
subtracts one from its integer value. -/
theorem FAddV3.actualExp_sub_one_toInt (f : Format) (hf : f.Valid)
    (x : BitVec f.eBits) (hlo : f.eMin + 1 ≤ x.toInt) (hhi : x.toInt ≤ f.eMax) :
    (x - BitVec.ofNat f.eBits 1).toInt = x.toInt - 1 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hpow : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) := by
    calc
      2 ^ f.eBits = 2 ^ ((f.eBits - 1) + 1) := by
        rw [show (f.eBits - 1) + 1 = f.eBits by omega]
      _ = 2 ^ (f.eBits - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (f.eBits - 1) := by rw [Nat.mul_comm]
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) := by
    exact_mod_cast hpow
  have hbI : (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := bias_intCast f
  rw [BitVec.toInt_sub, ofNat_one_toInt f hf]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ f.eBits)
  · have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    rw [hpowI]
    omega
  · have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    rw [hpowI]
    omega

/-- The rounded exponent is at least the unrounded normalized exponent plus
one. -/
theorem FAddV3.roundExp_ge_of_log2 (f : Format) (V U : Nat) (sign : Bool)
    (rm : RoundingMode) (hVge : 2 ^ f.mBits ≤ V)
    (hlog : Nat.log2 V = f.mBits + U) :
    U + 1 ≤ FAddV3.roundExp f V sign rm := by
  unfold FAddV3.roundExp
  have hpow : 0 < 2 ^ f.mBits := Nat.two_pow_pos _
  have hVne : V ≠ 0 := by omega
  have hnotlt : ¬ V < 2 ^ f.mBits := by omega
  simp [hVne, hnotlt]
  have hsub : Nat.log2 V - f.mBits = U := by
    rw [hlog]
    omega
  rw [hsub]
  exact Nat.le_add_right _ _


/-- Sticky-or-round equals the nonzero test of the bit just below the guard
bit, and sticky-or-round-or-guard equals the nonzero test of the full
remainder. -/
theorem FAddV3.sticky_round_eq_decide (h r : Nat) (hpos : 0 < h) :
    (decide (r % h ≠ 0) || decide (h ≤ r % (2 * h))) =
      decide (r % (2 * h) ≠ 0) := by
  have h2pos : 0 < 2 * h := by omega
  have hr2lt : r % (2 * h) < 2 * h := Nat.mod_lt r h2pos
  have hmod : r % (2 * h) % h = r % h := by
    have hdvd : h ∣ 2 * h := ⟨2, by rw [Nat.mul_comm]⟩
    exact Nat.mod_mod_of_dvd r hdvd
  rw [or_decide_eq_decide_or]
  apply decide_eq_decide.mpr
  have hiff := half_le_or_mod_ne_iff_pos h (r % (2 * h)) hpos hr2lt
  constructor
  · rintro (hmodne | hle)
    · intro hzero
      apply hmodne
      rw [← hmod, hzero]
      simp
    · omega
  · intro hne
    have hposr : 0 < r % (2 * h) := Nat.pos_of_ne_zero hne
    rcases hiff.mpr hposr with hle | hmodne
    · exact Or.inr hle
    · exact Or.inl (by rw [← hmod]; exact hmodne)

theorem FAddV3.sticky_round_guard_eq_decide (h r : Nat) (hpos : 0 < h) :
    (decide (r % h ≠ 0) || decide (h ≤ r % (2 * h)) ||
        decide (2 * h ≤ r)) = decide (r ≠ 0) := by
  by_cases hg : 2 * h ≤ r
  · have hrpos : r ≠ 0 := by omega
    simp [hg, hrpos]
  · have hlen : r < 2 * h := by omega
    have hmod2 : r % (2 * h) = r := Nat.mod_eq_of_lt hlen
    have hguard : decide (2 * h ≤ r) = false := by simp [hg]
    rw [hguard, hmod2]
    simp only [Bool.or_false]
    rw [or_decide_eq_decide_or]
    apply decide_eq_decide.mpr
    have hiff := half_le_or_mod_ne_iff_pos h r hpos hlen
    have hiff' : (r % h ≠ 0 ∨ h ≤ r) ↔ r ≠ 0 := by
      rw [or_comm, hiff, Nat.pos_iff_ne_zero]
    exact hiff'


/-- Sorted actual exponents lie in `[eMin, eMax]`. -/
theorem FAddV3.sortOperands_expX_ge_eMin (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    f.eMin ≤ (FAddV3.sortOperands f a b).expX.toInt := by
  have hY := FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have ho := FAddV3.sortOperands_exp_order f hf a b ha hb
  omega

theorem FAddV3.sortOperands_expX_le_eMax (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FAddV3.sortOperands f a b).expX.toInt ≤ f.eMax := by
  by_cases hlt : f.expField a < f.expField b
  · rw [FAddV3.sortOperands_expX]
    simp only [hlt, ite_true]
    rw [FAddV3.expActualOf_toInt_field f hf b hb]
    exact (FAddV3.actualFieldExp_bounds f hf b hb).2
  · rw [FAddV3.sortOperands_expX]
    simp only [hlt, ite_false]
    rw [FAddV3.expActualOf_toInt_field f hf a ha]
    exact (FAddV3.actualFieldExp_bounds f hf a ha).2

theorem FAddV3.sortOperands_expY_le_eMax (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    (FAddV3.sortOperands f a b).expY.toInt ≤ f.eMax := by
  by_cases hlt : f.expField a < f.expField b
  · rw [FAddV3.sortOperands_expY]
    simp only [hlt, ite_true]
    rw [FAddV3.expActualOf_toInt_field f hf a ha]
    exact (FAddV3.actualFieldExp_bounds f hf a ha).2
  · rw [FAddV3.sortOperands_expY]
    simp only [hlt, ite_false]
    rw [FAddV3.expActualOf_toInt_field f hf b hb]
    exact (FAddV3.actualFieldExp_bounds f hf b hb).2

/-- In the far case the larger actual exponent is at least `eMin + 2`. -/
theorem FAddV3.sortOperands_far_expX_ge_eMin_two (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) :
    f.eMin + 2 ≤ (FAddV3.sortOperands f a b).expX.toInt := by
  let s := FAddV3.sortOperands f a b
  change f.eMin + 2 ≤ s.expX.toInt
  have hfar' : 2 ≤ s.d := hfar
  have hYge : f.eMin ≤ s.expY.toInt :=
    FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hord : s.expY.toInt ≤ s.expX.toInt :=
    FAddV3.sortOperands_exp_order f hf a b ha hb
  have hd_eq : s.d = (s.expX.toInt - s.expY.toInt).toNat :=
    FAddV3.sortOperands_d_eq f hf a b ha hb
  have hdiff_nonneg : 0 ≤ s.expX.toInt - s.expY.toInt := by omega
  have hdInt : s.expX.toInt - s.expY.toInt = (s.d : Int) := by
    have hcast := Int.toNat_of_nonneg hdiff_nonneg
    rw [← hd_eq] at hcast
    omega
  have hfarInt : (2 : Int) ≤ (s.d : Int) := by exact_mod_cast hfar'
  omega


/-- The total actual-exponent span is exactly `2^eBits - 3`. -/
theorem FAddV3.eMax_eq_eMin_add (f : Format) (hf : f.Valid) :
    f.eMax = f.eMin + ((2 ^ f.eBits - 3 : Nat) : Int) := by
  have hw : 2 ≤ f.eBits := hf.1
  have hpow : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) := by
    calc
      2 ^ f.eBits = 2 ^ ((f.eBits - 1) + 1) := by
        rw [show (f.eBits - 1) + 1 = f.eBits by omega]
      _ = 2 ^ (f.eBits - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (f.eBits - 1) := by rw [Nat.mul_comm]
  have hbI : (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := bias_intCast f
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) := by
    exact_mod_cast hpow
  have h3 : 3 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 2 ≤ f.eBits)
    omega
  have hcast : ((2 ^ f.eBits - 3 : Nat) : Int) =
      ((2 ^ f.eBits : Nat) : Int) - 3 := by
    have h := Int.natCast_sub (n := 3) (m := 2 ^ f.eBits) h3
    simpa using h
  unfold Format.eMin Format.eMax
  rw [hcast, hpowI]
  omega


/-- Splitting a scaled integer by its low bit. -/
theorem FAddV3.mul_two_pow_eq_div_two (A i : Nat) :
    A * 2 ^ i = (A / 2) * 2 ^ (i + 1) + (A % 2) * 2 ^ i := by
  have h : 2 * (A / 2) + A % 2 = A := Nat.div_add_mod A 2
  calc
    A * 2 ^ i = (2 * (A / 2) + A % 2) * 2 ^ i :=
      congrArg (fun x => x * 2 ^ i) h.symm
    _ = (2 * (A / 2)) * 2 ^ i + (A % 2) * 2 ^ i := by rw [Nat.add_mul]
    _ = (A / 2) * 2 ^ (i + 1) + (A % 2) * 2 ^ i := by
      rw [Nat.pow_succ]
      ac_rfl


/-- Below `2*H`, the guard bit and the remainder below it reconstruct the
remainder. -/
theorem FAddV3.guard_mul_add_mod (H r : Nat) (hr : r < 2 * H) :
    (if H ≤ r then 1 else 0) * H + r % H = r := by
  by_cases hle : H ≤ r
  · have hdiv : r / H = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using hle
      · exact hr
    have hmod : r % H = r - H := by
      rw [Nat.mod_eq_sub, hdiv, Nat.mul_one]
    simp [hle, hmod]
  · have hlt : r < H := by omega
    have hmod : r % H = r := Nat.mod_eq_of_lt hlt
    simp [hle, hmod]

theorem FAddV3.far_state_branch3 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d)
    (h1 : (FAddV3.farSum f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d).getLsbD (f.mBits + 1) = false)
    (h2 : (FAddV3.farSum f (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d).getLsbD f.mBits = false) :
    let s := FAddV3.sortOperands f a b
    let u := FAddV3.far f s.signX s.subtract s.expX s.manX s.manY s.d
    ∃ U R q : Nat,
      1 ≤ U ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + u.man.toNat ∧
      u.exp.toInt = (U : Int) + f.eMin ∧
      u.roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
  intro s u
  let sum := FAddV3.farSum f s.manX s.manY s.subtract s.d
  let A := sum.toNat
  let rem := FAddV3.remOf (FAddV3.manYSigned f s.manY s.subtract) s.d
  let scaleX := FAddV3.scaleActual f s.expX
  let scaleY := FAddV3.scaleActual f s.expY
  let V := A * 2 ^ scaleX + rem * 2 ^ scaleY
  have hfar' : 2 ≤ s.d := hfar
  have hm1 : 1 ≤ f.mBits := hf.2
  have hw : 2 ≤ f.eBits := hf.1
  have hXnormal : 2 ^ f.mBits ≤ s.manX.toNat := by
    have h := FAddV3.sortOperands_far_X_normal f hf a b ha hb hfar
    simpa [s] using h
  have hbounds0 := FAddV3.far_sum_bounds f hf s.manX s.manY s.subtract hfar hXnormal
  have hbounds : 2 ^ (f.mBits - 1) ≤ A ∧ A < 2 ^ (f.mBits + 2) := by
    simpa [A, sum, FAddV3.farSum, FAddV3.manYAfterShift, FAddV3.manYSigned] using hbounds0
  have hMag0 := FAddV3.far_magnitude_eq f hf a b ha hb hfar
  have hMagV : FAddV3.resultMagnitude f a b = V := by
    simpa [s, V, A, rem, scaleX, scaleY, sum, FAddV3.farSum, FAddV3.manYAfterShift,
      FAddV3.manYSigned] using hMag0
  have hremlt : rem < 2 ^ s.d := by
    dsimp [rem]
    exact FAddV3.remOf_lt (FAddV3.manYSigned f s.manY s.subtract) s.d
  have hscale : scaleX = scaleY + s.d := by
    dsimp [scaleX, scaleY]
    exact FAddV3.sortOperands_scale_diff f hf a b ha hb
  have hRsmall : rem * 2 ^ scaleY < 2 ^ scaleX := by
    have hmul := Nat.mul_lt_mul_of_pos_right hremlt (Nat.two_pow_pos scaleY)
    have hpow : 2 ^ s.d * 2 ^ scaleY = 2 ^ scaleX := by
      rw [hscale, Nat.pow_add, Nat.mul_comm]
    simpa [hpow] using hmul
  have hscaleXge2 : 2 ≤ scaleX := by omega
  have hXge : f.eMin ≤ s.expX.toInt := by
    have h := FAddV3.sortOperands_expX_ge_eMin f hf a b ha hb
    simpa [s] using h
  have hhTop : A < 2 ^ ((f.mBits + 1) + 1) := by
    simpa [show (f.mBits + 1) + 1 = f.mBits + 2 by omega] using hbounds.2
  have hbitTop : sum.getLsbD (f.mBits + 1) = true ↔ 2 ^ (f.mBits + 1) ≤ A := by
    simpa [A] using getLsbD_eq_true_iff_two_pow_le sum (f.mBits + 1) hhTop
  have h1f : sum.getLsbD (f.mBits + 1) = false := by simpa [sum] using h1
  have h2f : sum.getLsbD f.mBits = false := by simpa [sum] using h2
  have h1f' : (FAddV3.farSum f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 1) = false := by
    simpa [sum] using h1f
  have h2f' : (FAddV3.farSum f s.manX s.manY s.subtract s.d).getLsbD f.mBits = false := by
    simpa [sum] using h2f
  have hA_lt_m1 : A < 2 ^ (f.mBits + 1) := by
    have hnot : ¬ 2 ^ (f.mBits + 1) ≤ A := by
      intro hle
      have hb := hbitTop.mpr hle
      rw [h1f] at hb
      cases hb
    omega
  have hbitM : sum.getLsbD f.mBits = true ↔ 2 ^ f.mBits ≤ A := by
    simpa [A] using getLsbD_eq_true_iff_two_pow_le sum f.mBits hA_lt_m1
  have hA_lt_m : A < 2 ^ f.mBits := by
    have hnot : ¬ 2 ^ f.mBits ≤ A := by
      intro hle
      have hb := hbitM.mpr hle
      rw [h2f] at hb
      cases hb
    omega
  have hA_lo : 2 ^ (f.mBits - 1) ≤ A := hbounds.1
  let B := 2 ^ (f.mBits - 1)
  let gN : Nat := if FAddV3.farGuardBit f (FAddV3.manYSigned f s.manY s.subtract) s.d then 1 else 0
  have hu_man : u.man = BitVec.ofNat f.mBits ((A % B) * 2 + gN) := by
    dsimp only [u]
    unfold FAddV3.far
    simp only [h1f', h2f']
    dsimp [B, gN]
  have hu_exp : u.exp = s.expX - BitVec.ofNat f.eBits 1 := by
    dsimp only [u]
    unfold FAddV3.far
    simp only [h1f', h2f']
    dsimp
  have hu_round : u.roundBit =
      FAddV3.farRoundBit f (FAddV3.manYSigned f s.manY s.subtract) s.d := by
    dsimp only [u]
    unfold FAddV3.far
    simp only [h1f', h2f']
    dsimp
  have hu_sticky : u.stickyBit =
      FAddV3.farStickyBit f (FAddV3.manYSigned f s.manY s.subtract) s.d := by
    dsimp only [u]
    unfold FAddV3.far
    simp only [h1f', h2f']
    dsimp
  let H := 2 ^ (s.d - 1)
  let U := scaleX - 1
  let R := (rem % H) * 2 ^ scaleY
  let q := 2 * A + gN
  have hU : 1 ≤ U := by dsimp [U]; omega
  have hBpow : 2 ^ f.mBits = 2 * B := by
    dsimp [B]
    have hm : f.mBits = (f.mBits - 1) + 1 := by omega
    calc
      2 ^ f.mBits = 2 ^ ((f.mBits - 1) + 1) := congrArg (fun n => 2 ^ n) hm
      _ = 2 ^ (f.mBits - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (f.mBits - 1) := by rw [Nat.mul_comm]
  have hAdiv : A / B = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa [B] using hA_lo
    · have hlt : A < 2 * B := by rw [← hBpow]; exact hA_lt_m
      simpa using hlt
  have hAdecomp : A = B + A % B := by
    have h := Nat.div_add_mod A B
    rw [hAdiv, Nat.mul_one] at h
    exact h.symm
  have hg := FAddV3.farGuardBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
    (by omega : 1 ≤ s.d)
  have hg' : FAddV3.farGuardBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
      decide (H ≤ rem) := by simpa [H, rem] using hg
  have hgN : gN = if H ≤ rem then 1 else 0 := by
    dsimp [gN]
    rw [hg']
    by_cases h : H ≤ rem <;> simp [h]
  have hmodB_lt : A % B < B := Nat.mod_lt A (Nat.two_pow_pos _)
  have hgN_lt2 : gN < 2 := by dsimp [gN]; split <;> omega
  have hu_man_val_lt : (A % B) * 2 + gN < 2 ^ f.mBits := by
    rw [hBpow]
    omega
  have hu_man_toNat : u.man.toNat = (A % B) * 2 + gN := by
    rw [hu_man, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hu_man_val_lt
  have hq : q = 2 ^ f.mBits + u.man.toNat := by
    dsimp [q]
    rw [hu_man_toNat, hBpow]
    omega
  have hpow1 : 2 ^ scaleX = 2 * 2 ^ (scaleX - 1) := by
    have hsx : scaleX = (scaleX - 1) + 1 := by omega
    calc
      2 ^ scaleX = 2 ^ ((scaleX - 1) + 1) := congrArg (fun n => 2 ^ n) hsx
      _ = 2 ^ (scaleX - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (scaleX - 1) := by rw [Nat.mul_comm]
  have hpow2 : 2 ^ (scaleX - 1) = H * 2 ^ scaleY := by
    dsimp [H]
    have hsub : scaleX - 1 = (s.d - 1) + scaleY := by omega
    rw [hsub, Nat.pow_add]
  have hHpow : 2 ^ s.d = 2 * H := by
    dsimp [H]
    have hd1 : s.d = (s.d - 1) + 1 := by omega
    calc
      2 ^ s.d = 2 ^ ((s.d - 1) + 1) := congrArg (fun n => 2 ^ n) hd1
      _ = 2 ^ (s.d - 1) * 2 := by rw [Nat.pow_succ]
      _ = 2 * 2 ^ (s.d - 1) := by rw [Nat.mul_comm]
  have hrem2H : rem < 2 * H := by
    have h : rem < 2 ^ s.d := hremlt
    rw [hHpow] at h
    exact h
  have hguardadd : gN * H + rem % H = rem := by
    rw [hgN]
    exact FAddV3.guard_mul_add_mod H rem hrem2H
  have hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R := by
    rw [hMagV]
    dsimp [V, q, U, R]
    rw [hpow1, hpow2]
    calc
      A * (2 * (H * 2 ^ scaleY)) + rem * 2 ^ scaleY
          = A * (2 * (H * 2 ^ scaleY)) + (gN * H + rem % H) * 2 ^ scaleY := by
            rw [hguardadd]
      _ = (2 * A + gN) * (H * 2 ^ scaleY) + rem % H * 2 ^ scaleY := by
            rw [Nat.add_mul, Nat.add_mul]
            ac_rfl
  have hR : R < 2 ^ U := by
    dsimp [R, U]
    have hmodlt : rem % H < H := Nat.mod_lt rem (Nat.two_pow_pos _)
    have hmul := Nat.mul_lt_mul_of_pos_right hmodlt (Nat.two_pow_pos scaleY)
    rw [← hpow2] at hmul
    exact hmul
  have hlo : f.eMin + 1 ≤ s.expX.toInt := by
    have h : f.eMin + 2 ≤ s.expX.toInt := by
      have h0 := FAddV3.sortOperands_far_expX_ge_eMin_two f hf a b ha hb hfar
      simpa [s] using h0
    omega
  have hhi : s.expX.toInt ≤ f.eMax := by
    have h := FAddV3.sortOperands_expX_le_eMax f hf a b ha hb
    simpa [s] using h
  have hsubexp := FAddV3.actualExp_sub_one_toInt f hf s.expX hlo hhi
  have hXeq : s.expX.toInt = (scaleX : Int) + f.eMin := by
    have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expX hXge
    simpa [scaleX] using h
  have hXminus : s.expX.toInt - 1 = (U : Int) + f.eMin := by
    dsimp [U]
    omega
  have hexp : u.exp.toInt = (U : Int) + f.eMin := by
    rw [hu_exp, hsubexp]
    exact hXminus
  have hr := FAddV3.farRoundBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
    (by omega : 2 ≤ s.d)
  have hr' : FAddV3.farRoundBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
      decide (2 ^ (s.d - 2) ≤ rem % 2 ^ (s.d - 1)) := by
    simpa [rem] using hr
  have hpowUminus : 2 ^ (U - 1) = 2 ^ (s.d - 2) * 2 ^ scaleY := by
    have hsub : U - 1 = (s.d - 2) + scaleY := by dsimp [U]; omega
    rw [hsub, Nat.pow_add]
  have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by
    rw [hu_round, hr']
    apply decide_eq_decide.mpr
    dsimp [R]
    rw [hpowUminus]
    exact (mul_le_mul_iff_right (2 ^ (s.d - 2)) (rem % H) (2 ^ scaleY)
      (Nat.two_pow_pos _)).symm
  have hs := FAddV3.farStickyBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
    (by omega : 2 ≤ s.d)
  have hs' : FAddV3.farStickyBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
      decide (rem % 2 ^ (s.d - 2) ≠ 0) := by
    simpa [rem] using hs
  have hHpow2 : H = 2 ^ (s.d - 2) * 2 := by
    dsimp [H]
    have hd1 : s.d - 1 = (s.d - 2) + 1 := by omega
    rw [hd1, Nat.pow_succ]
  have hmodH : (rem % H) % 2 ^ (s.d - 2) = rem % 2 ^ (s.d - 2) := by
    rw [hHpow2, Nat.mod_mul_right_mod]
  have hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
    rw [hu_sticky, hs']
    apply decide_eq_decide.mpr
    dsimp [R]
    rw [hpowUminus]
    have hmul := mul_mod_mul_ne_zero_iff (rem % H) (2 ^ (s.d - 2)) (2 ^ scaleY)
      (Nat.two_pow_pos _)
    have hiff : ((rem % H) * 2 ^ scaleY % (2 ^ (s.d - 2) * 2 ^ scaleY) ≠ 0) ↔
        (rem % 2 ^ (s.d - 2) ≠ 0) := by
      rw [hmul, hmodH]
    exact hiff.symm
  exact ⟨U, R, q, hU, hV, hR, hq, hexp, hrb, hsb⟩

theorem FAddV3.far_state_exists (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode)
    (hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2) :
    let s := FAddV3.sortOperands f a b
    let u := FAddV3.far f s.signX s.subtract s.expX s.manX s.manY s.d
    ∃ U R q : Nat,
      1 ≤ U ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + u.man.toNat ∧
      u.exp.toInt = (U : Int) + f.eMin ∧
      u.roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
  intro s u
  let sum := FAddV3.farSum f s.manX s.manY s.subtract s.d
  let A := sum.toNat
  let rem := FAddV3.remOf (FAddV3.manYSigned f s.manY s.subtract) s.d
  let scaleX := FAddV3.scaleActual f s.expX
  let scaleY := FAddV3.scaleActual f s.expY
  let V := A * 2 ^ scaleX + rem * 2 ^ scaleY
  have hfar' : 2 ≤ s.d := hfar
  have hm1 : 1 ≤ f.mBits := hf.2
  have hw : 2 ≤ f.eBits := hf.1
  have hXnormal : 2 ^ f.mBits ≤ s.manX.toNat := by
    have h := FAddV3.sortOperands_far_X_normal f hf a b ha hb hfar
    simpa [s] using h
  have hbounds0 := FAddV3.far_sum_bounds f hf s.manX s.manY s.subtract hfar hXnormal
  have hbounds : 2 ^ (f.mBits - 1) ≤ A ∧ A < 2 ^ (f.mBits + 2) := by
    simpa [A, sum, FAddV3.farSum, FAddV3.manYAfterShift, FAddV3.manYSigned] using hbounds0
  have hMag0 := FAddV3.far_magnitude_eq f hf a b ha hb hfar
  have hMagV : FAddV3.resultMagnitude f a b = V := by
    simpa [s, V, A, rem, scaleX, scaleY, sum, FAddV3.farSum, FAddV3.manYAfterShift,
      FAddV3.manYSigned] using hMag0
  have hSign0 := FAddV3.far_resultSign_eq f hf a b ha hb hfar rm
  have hSignV : FAddV3.resultSign f a b rm = s.signX := by
    simpa [s] using hSign0
  have hremlt : rem < 2 ^ s.d := by
    dsimp [rem]
    exact FAddV3.remOf_lt (FAddV3.manYSigned f s.manY s.subtract) s.d
  have hscale : scaleX = scaleY + s.d := by
    dsimp [scaleX, scaleY]
    exact FAddV3.sortOperands_scale_diff f hf a b ha hb
  have hRsmall : rem * 2 ^ scaleY < 2 ^ scaleX := by
    have hmul := Nat.mul_lt_mul_of_pos_right hremlt (Nat.two_pow_pos scaleY)
    have hpow : 2 ^ s.d * 2 ^ scaleY = 2 ^ scaleX := by
      rw [hscale, Nat.pow_add, Nat.mul_comm]
    simpa [hpow] using hmul
  have hscaleXge2 : 2 ≤ scaleX := by omega
  have hXge : f.eMin ≤ s.expX.toInt := by
    have h := FAddV3.sortOperands_expX_ge_eMin f hf a b ha hb
    simpa [s] using h
  have hhTop : A < 2 ^ ((f.mBits + 1) + 1) := by
    simpa [show (f.mBits + 1) + 1 = f.mBits + 2 by omega] using hbounds.2
  have hbitTop : sum.getLsbD (f.mBits + 1) = true ↔ 2 ^ (f.mBits + 1) ≤ A := by
    simpa [A] using getLsbD_eq_true_iff_two_pow_le sum (f.mBits + 1) hhTop
  by_cases h1 : sum.getLsbD (f.mBits + 1) = true
  · have h1' : (FAddV3.farSum f s.manX s.manY s.subtract s.d).getLsbD
        (f.mBits + 1) = true := by
      simpa [sum] using h1
    have hAlo : 2 ^ (f.mBits + 1) ≤ A := hbitTop.mp h1
    have hAhi : A < 2 ^ (f.mBits + 2) := hbounds.2
    have hu_man : u.man = sum.extractLsb' 1 f.mBits := by
      dsimp only [u]
      unfold FAddV3.far
      simp only [h1'] <;> dsimp
    have hu_exp : u.exp = s.expX + BitVec.ofNat f.eBits 1 := by
      dsimp only [u]
      unfold FAddV3.far
      simp only [h1'] <;> dsimp
    have hu_round : u.roundBit = sum.getLsbD 0 := by
      dsimp only [u]
      unfold FAddV3.far
      simp only [h1'] <;> dsimp
    have hu_sticky : u.stickyBit =
        (FAddV3.farStickyBit f (FAddV3.manYSigned f s.manY s.subtract) s.d ||
          FAddV3.farRoundBit f (FAddV3.manYSigned f s.manY s.subtract) s.d ||
          FAddV3.farGuardBit f (FAddV3.manYSigned f s.manY s.subtract) s.d) := by
      dsimp only [u]
      unfold FAddV3.far
      simp only [h1'] <;> dsimp
    let U := scaleX + 1
    let R := (A % 2) * 2 ^ scaleX + rem * 2 ^ scaleY
    let q := A / 2
    have hU : 1 ≤ U := by dsimp [U]; omega
    have hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R := by
      rw [hMagV]
      dsimp [V, q, U, R]
      rw [FAddV3.mul_two_pow_eq_div_two A scaleX]
      ac_rfl
    have hparlt : A % 2 < 2 := Nat.mod_lt A (by omega)
    have hparle : A % 2 ≤ 1 := by omega
    have hparmul : (A % 2) * 2 ^ scaleX ≤ 2 ^ scaleX := by
      simpa using Nat.mul_le_mul_right (2 ^ scaleX) hparle
    have hRlt0 := Nat.add_lt_add_of_le_of_lt hparmul hRsmall
    have hR : R < 2 ^ U := by
      dsimp [R, U]
      simpa [Nat.pow_succ, Nat.mul_two] using hRlt0
    have hAm : 2 ^ f.mBits ≤ A := by
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < 2)
        (by omega : f.mBits ≤ f.mBits + 1)) hAlo
    have hres := resMan_extract_toNat f hf sum A rfl hAm hAhi
    simp only [h1, ite_true] at hres
    have hu_man_toNat : u.man.toNat = A / 2 - 2 ^ f.mBits := by
      rw [hu_man]
      exact hres
    have hdiv : 2 ^ f.mBits ≤ A / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
      have hp : 2 ^ f.mBits * 2 = 2 ^ (f.mBits + 1) := (Nat.pow_succ 2 f.mBits).symm
      rw [hp]
      exact hAlo
    have hq : q = 2 ^ f.mBits + u.man.toNat := by
      dsimp [q]
      rw [hu_man_toNat]
      omega
    have hnoRound : FAddV3.roundExp f V s.signX rm ≤ 2 ^ f.eBits - 2 := by
      simpa [FAddV3.specExp, hMagV, hSignV] using hno
    have hlog0 := log2_scaled A (rem * 2 ^ scaleY) scaleX (f.mBits + 1)
      hAlo hAhi hRsmall
    have hlog1 : Nat.log2 V = f.mBits + U := by
      dsimp [V, U]
      rw [hlog0]
      omega
    have hVge : 2 ^ f.mBits ≤ V := by
      have hpowle : 2 ^ f.mBits ≤ 2 ^ (f.mBits + 1) :=
        Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.mBits ≤ f.mBits + 1)
      have hAleV : A ≤ V := by
        dsimp [V]
        have h1A : A ≤ A * 2 ^ scaleX := by
          simpa using Nat.mul_le_mul_left A (Nat.one_le_two_pow (n := scaleX))
        exact Nat.le_trans h1A (Nat.le_add_right _ _)
      exact Nat.le_trans (Nat.le_trans hpowle hAlo) hAleV
    have hroundge := FAddV3.roundExp_ge_of_log2 f V U s.signX rm hVge hlog1
    have hUle : U + 1 ≤ 2 ^ f.eBits - 2 := Nat.le_trans hroundge hnoRound
    have hpow4 : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 2 ≤ f.eBits)
      simpa using h
    have hUleNat : U ≤ 2 ^ f.eBits - 3 := by omega
    have hUleInt : (U : Int) ≤ ((2 ^ f.eBits - 3 : Nat) : Int) := by
      exact_mod_cast hUleNat
    have hXeq : s.expX.toInt = (scaleX : Int) + f.eMin := by
      have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expX hXge
      simpa [scaleX] using h
    have hXplus : s.expX.toInt + 1 = (U : Int) + f.eMin := by
      dsimp [U]
      omega
    have hspan := FAddV3.eMax_eq_eMin_add f hf
    have hhi : s.expX.toInt + 1 ≤ f.eMax := by omega
    have hadd := FAddV3.actualExp_add_one_toInt f hf s.expX hXge hhi
    have hexp : u.exp.toInt = (U : Int) + f.eMin := by
      rw [hu_exp, hadd]
      exact hXplus
    have hbit0 : sum.getLsbD 0 = decide (A % 2 = 1) := by
      have h := getLsbD_zero_decide sum
      simpa [A] using h
    have hdec := decide_half_le_add (A % 2) (rem * 2 ^ scaleY) (2 ^ scaleX)
      hparlt hRsmall
    have hUminus : U - 1 = scaleX := by dsimp [U]
    have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by
      rw [hu_round, hbit0]
      rw [hUminus]
      dsimp [R]
      exact hdec.symm
    have hg := FAddV3.farGuardBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
      (by omega : 1 ≤ s.d)
    have hr := FAddV3.farRoundBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
      (by omega : 2 ≤ s.d)
    have hs := FAddV3.farStickyBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
      (by omega : 2 ≤ s.d)
    have hsg := FAddV3.sticky_round_guard_eq_decide (2 ^ (s.d - 2)) rem
      (Nat.two_pow_pos _)
    have hs' : FAddV3.farStickyBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
        decide (rem % 2 ^ (s.d - 2) ≠ 0) := by
      simpa [rem] using hs
    have hr' : FAddV3.farRoundBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
        decide (2 ^ (s.d - 2) ≤ rem % 2 ^ (s.d - 1)) := by
      simpa [rem] using hr
    have hg' : FAddV3.farGuardBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
        decide (2 ^ (s.d - 1) ≤ rem) := by
      simpa [rem] using hg
    have hsticky_guard : u.stickyBit = decide (rem ≠ 0) := by
      rw [hu_sticky, hs', hr', hg']
      simpa [show 2 * 2 ^ (s.d - 2) = 2 ^ (s.d - 1) by
        rw [show s.d - 1 = (s.d - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]] using hsg
    have hmodR : R % 2 ^ scaleX = rem * 2 ^ scaleY := by
      dsimp [R]
      rw [Nat.mul_add_mod_self_right]
      exact Nat.mod_eq_of_lt hRsmall
    have hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
      rw [hsticky_guard, hUminus, hmodR]
      apply decide_eq_decide.mpr
      exact (mul_ne_zero_iff_right rem (2 ^ scaleY) (Nat.two_pow_pos scaleY)).symm
    exact ⟨U, R, q, hU, hV, hR, hq, hexp, hrb, hsb⟩
  · have h1f : sum.getLsbD (f.mBits + 1) = false := by
      cases hc : sum.getLsbD (f.mBits + 1) with
      | false => rfl
      | true => exact absurd hc h1
    have h1f' : (FAddV3.farSum f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 1) = false := by
      simpa [sum] using h1f
    have hA_lt_m1 : A < 2 ^ (f.mBits + 1) := by
      have hnot : ¬ 2 ^ (f.mBits + 1) ≤ A := fun hle => h1 (hbitTop.mpr hle)
      omega
    have hbitM : sum.getLsbD f.mBits = true ↔ 2 ^ f.mBits ≤ A := by
      simpa [A] using getLsbD_eq_true_iff_two_pow_le sum f.mBits hA_lt_m1
    by_cases h2 : sum.getLsbD f.mBits = true
    · have h2' : (FAddV3.farSum f s.manX s.manY s.subtract s.d).getLsbD f.mBits = true := by
        simpa [sum] using h2
      have hAlo : 2 ^ f.mBits ≤ A := hbitM.mp h2
      have hu_man : u.man = sum.extractLsb' 0 f.mBits := by
        dsimp only [u]
        unfold FAddV3.far
        simp only [h1f', h2'] <;> dsimp
      have hu_exp : u.exp = s.expX := by
        dsimp only [u]
        unfold FAddV3.far
        simp only [h1f', h2'] <;> dsimp
      have hu_round : u.roundBit =
          FAddV3.farGuardBit f (FAddV3.manYSigned f s.manY s.subtract) s.d := by
        dsimp only [u]
        unfold FAddV3.far
        simp only [h1f', h2'] <;> dsimp
      have hu_sticky : u.stickyBit =
          (FAddV3.farStickyBit f (FAddV3.manYSigned f s.manY s.subtract) s.d ||
            FAddV3.farRoundBit f (FAddV3.manYSigned f s.manY s.subtract) s.d) := by
        dsimp only [u]
        unfold FAddV3.far
        simp only [h1f', h2'] <;> dsimp
      let U := scaleX
      let R := rem * 2 ^ scaleY
      let q := A
      have hU : 1 ≤ U := by dsimp [U]; omega
      have hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R := by
        simpa [V, q, U, R] using hMagV
      have hR : R < 2 ^ U := by
        dsimp [R, U]
        exact hRsmall
      have hres := resMan_extract_toNat f hf sum A rfl hAlo hbounds.2
      simp only [h1f, Bool.false_eq_true, ite_false] at hres
      have hu_man_toNat : u.man.toNat = A - 2 ^ f.mBits := by
        rw [hu_man]
        exact hres
      have hq : q = 2 ^ f.mBits + u.man.toNat := by
        dsimp [q]
        rw [hu_man_toNat]
        omega
      have hexp : u.exp.toInt = (U : Int) + f.eMin := by
        rw [hu_exp]
        have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expX hXge
        simpa [U, scaleX] using h
      have hg := FAddV3.farGuardBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
        (by omega : 1 ≤ s.d)
      have hr := FAddV3.farRoundBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
        (by omega : 2 ≤ s.d)
      have hs := FAddV3.farStickyBit_eq f (FAddV3.manYSigned f s.manY s.subtract)
        (by omega : 2 ≤ s.d)
      have hpowU : 2 ^ (U - 1) = 2 ^ (s.d - 1) * 2 ^ scaleY := by
        have hsub : U - 1 = (s.d - 1) + scaleY := by dsimp [U]; omega
        rw [hsub, Nat.pow_add]
      have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by
        rw [hu_round]
        have hg' : FAddV3.farGuardBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
            decide (2 ^ (s.d - 1) ≤ rem) := by
          simpa [rem] using hg
        rw [hg']
        apply decide_eq_decide.mpr
        dsimp [R]
        rw [hpowU]
        exact (mul_le_mul_iff_right (2 ^ (s.d - 1)) rem (2 ^ scaleY)
          (Nat.two_pow_pos _)).symm
      have hsround := FAddV3.sticky_round_eq_decide (2 ^ (s.d - 2)) rem
        (Nat.two_pow_pos _)
      have hsticky_eq : u.stickyBit = decide (rem % 2 ^ (s.d - 1) ≠ 0) := by
        rw [hu_sticky]
        have hs' : FAddV3.farStickyBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
            decide (rem % 2 ^ (s.d - 2) ≠ 0) := by
          simpa [rem] using hs
        have hr' : FAddV3.farRoundBit f (FAddV3.manYSigned f s.manY s.subtract) s.d =
            decide (2 ^ (s.d - 2) ≤ rem % 2 ^ (s.d - 1)) := by
          simpa [rem] using hr
        rw [hs', hr']
        simpa [show 2 * 2 ^ (s.d - 2) = 2 ^ (s.d - 1) by
          rw [show s.d - 1 = (s.d - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]] using hsround
      have hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
        rw [hsticky_eq]
        apply decide_eq_decide.mpr
        dsimp [R]
        rw [hpowU]
        exact (mul_mod_mul_ne_zero_iff rem (2 ^ (s.d - 1)) (2 ^ scaleY)
          (Nat.two_pow_pos _)).symm
      exact ⟨U, R, q, hU, hV, hR, hq, hexp, hrb, hsb⟩
    · have h2f : sum.getLsbD f.mBits = false := by
        cases hc : sum.getLsbD f.mBits with
        | false => rfl
        | true => exact absurd hc h2
      have h2f' : (FAddV3.farSum f s.manX s.manY s.subtract s.d).getLsbD f.mBits = false := by
        simpa [sum] using h2f
      exact FAddV3.far_state_branch3 f hf a b ha hb hfar h1f' h2f'

theorem FAddV3.far_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hfar : 2 ≤ (FAddV3.sortOperands f a b).d) (rm : RoundingMode)
    (hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2) :
    let s := FAddV3.sortOperands f a b
    FAddV3.roundPack f rm
        (FAddV3.far f s.signX s.subtract s.expX s.manX s.manY s.d) =
      FAddV3.spec f a b rm := by
  intro s
  let u := FAddV3.far f s.signX s.subtract s.expX s.manX s.manY s.d
  change FAddV3.roundPack f rm u = FAddV3.spec f a b rm
  have hstate : ∃ U R q : Nat,
      1 ≤ U ∧
      FAddV3.resultMagnitude f a b = q * 2 ^ U + R ∧
      R < 2 ^ U ∧
      q = 2 ^ f.mBits + u.man.toNat ∧
      u.exp.toInt = (U : Int) + f.eMin ∧
      u.roundBit = decide (2 ^ (U - 1) ≤ R) ∧
      u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
    simpa [s, u] using FAddV3.far_state_exists f hf a b ha hb hfar rm hno
  obtain ⟨U, R, q, _hU, hV, hR, hq, hexp, hrb, hsb⟩ := hstate
  have husign : u.sign = FAddV3.resultSign f a b rm := by
    dsimp [u, FAddV3.far]
    exact (FAddV3.far_resultSign_eq f hf a b ha hb hfar rm).symm
  have husign' : FAddV3.resultSign f a b rm = u.sign := husign.symm
  have hnoRound : FAddV3.roundExp f (FAddV3.resultMagnitude f a b) u.sign rm
      ≤ 2 ^ f.eBits - 2 := by
    simpa [FAddV3.specExp, husign'] using hno
  have hpack := FAddV3.roundPack_normal f hf u rm (FAddV3.resultMagnitude f a b)
    U R q hV hR hq hexp hrb hsb hnoRound
  simpa [FAddV3.spec, FAddV3.specExp, FAddV3.specMant, husign'] using hpack


/-- The close-path shifted significand equals `X * 2^d` for `d ≤ 1`. -/
theorem FAddV3.closeManXInner_toNat (f : Format) (manX : BitVec (f.mBits + 1))
    (d : Nat) (hd : d ≤ 1) :
    (FAddV3.closeManXInner f manX d).toNat = manX.toNat * 2 ^ d := by
  unfold FAddV3.closeManXInner
  by_cases hd0 : d = 0
  · simp only [hd0, ite_true]
    rw [Nat.pow_zero, Nat.mul_one, BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    have hlt := manX.isLt
    have hpow : 2 ^ (f.mBits + 1) < 2 ^ (f.mBits + 2) := by
      have h2 : 2 ^ (f.mBits + 2) = 2 * 2 ^ (f.mBits + 1) := by
        rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ (f.mBits + 1) := Nat.two_pow_pos _
      omega
    omega
  · have hd1 : d = 1 := by omega
    subst d
    have hne : ¬ (1 : Nat) = 0 := by omega
    rw [ite_eq_right hne]
    rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp only [Nat.pow_one]
    apply Nat.mod_eq_of_lt
    have hlt := manX.isLt
    have hpow : 2 ^ (f.mBits + 2) = 2 * 2 ^ (f.mBits + 1) := by
      rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega

theorem FAddV3.closeManXSigned_toInt (f : Format) (manX : BitVec (f.mBits + 1))
    (d : Nat) (hd : d ≤ 1) :
    (FAddV3.closeManXSigned f manX d).toInt = manX.toNat * 2 ^ d := by
  unfold FAddV3.closeManXSigned
  rw [zeroExtend_toInt_of_lt (by omega : f.mBits + 2 < f.mBits + 3)]
  exact_mod_cast FAddV3.closeManXInner_toNat f manX d hd

theorem FAddV3.closeManYSigned_toInt (f : Format) (manY : BitVec (f.mBits + 1))
    (subtract : Bool) :
    (FAddV3.closeManYSigned f manY subtract).toInt =
      (if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) := by
  unfold FAddV3.closeManYSigned
  have hz : (BitVec.zeroExtend (f.mBits + 3) manY).toInt = manY.toNat := by
    rw [zeroExtend_toInt_of_lt (by omega : f.mBits + 1 < f.mBits + 3)]
  by_cases hsub : subtract
  · simp only [hsub, ite_true]
    rw [BitVec.toInt_neg, hz]
    have hYle : (manY.toNat : Int) ≤ ((2 ^ (f.mBits + 1) : Nat) : Int) := by
      exact_mod_cast Nat.le_of_lt manY.isLt
    have hpow : ((2 ^ (f.mBits + 3) : Nat) : Int) =
        2 * ((2 ^ (f.mBits + 2) : Nat) : Int) := by
      rw [show f.mBits + 3 = (f.mBits + 2) + 1 by omega, Nat.pow_succ]
      rw [Nat.mul_comm]
      rw [Int.natCast_mul]
      simp
    have hpow2 : ((2 ^ (f.mBits + 2) : Nat) : Int) =
        2 * ((2 ^ (f.mBits + 1) : Nat) : Int) := by
      exact_mod_cast pow_two_eq_two_mul_pred (f.mBits + 2) (by omega)
    apply Int.bmod_eq_of_le_mul_two
    · rw [hpow, hpow2]
      omega
    · rw [hpow, hpow2]
      omega
  · have hfalse : subtract = false := by cases subtract <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ite_false]
    exact hz


/-- The close-path signed sum has the exact integer value `X*2^d + signedY`. -/
theorem FAddV3.closeSum_toInt (f : Format) (manX manY : BitVec (f.mBits + 1))
    (subtract : Bool) (d : Nat) (hd : d ≤ 1) :
    (FAddV3.closeSum f manX manY subtract d).toInt =
      (manX.toNat : Int) * 2 ^ d +
        (if subtract then -(manY.toNat : Int) else (manY.toNat : Int)) := by
  unfold FAddV3.closeSum
  rw [BitVec.toInt_add]
  have hx := toInt_signExtend_of_le (w := f.mBits + 3) (v := f.mBits + 4)
    (by omega) (by omega) (FAddV3.closeManXSigned f manX d)
  have hy := toInt_signExtend_of_le (w := f.mBits + 3) (v := f.mBits + 4)
    (by omega) (by omega) (FAddV3.closeManYSigned f manY subtract)
  rw [hx, hy, FAddV3.closeManXSigned_toInt f manX d hd,
    FAddV3.closeManYSigned_toInt f manY subtract]
  have hpow2 : (2 : Int) ^ (f.mBits + 2) = 2 * (2 : Int) ^ (f.mBits + 1) := by
    rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Int.pow_succ, Int.mul_comm]
  have hpow3 : (2 : Int) ^ (f.mBits + 3) = 2 * (2 : Int) ^ (f.mBits + 2) := by
    rw [show f.mBits + 3 = (f.mBits + 2) + 1 by omega, Int.pow_succ, Int.mul_comm]
  have hpow4 : (2 : Int) ^ (f.mBits + 4) = 2 * (2 : Int) ^ (f.mBits + 3) := by
    rw [show f.mBits + 4 = (f.mBits + 3) + 1 by omega, Int.pow_succ, Int.mul_comm]
  have hcast4 : ((2 ^ (f.mBits + 4) : Nat) : Int) = (2 : Int) ^ (f.mBits + 4) :=
    Int.natCast_pow 2 (f.mBits + 4)
  have hXlt : (manX.toNat : Int) < (2 : Int) ^ (f.mBits + 1) := by
    have hcast : ((2 ^ (f.mBits + 1) : Nat) : Int) = (2 : Int) ^ (f.mBits + 1) :=
      Int.natCast_pow 2 (f.mBits + 1)
    rw [← hcast]
    exact_mod_cast manX.isLt
  have hYlt : (manY.toNat : Int) < (2 : Int) ^ (f.mBits + 1) := by
    have hcast : ((2 ^ (f.mBits + 1) : Nat) : Int) = (2 : Int) ^ (f.mBits + 1) :=
      Int.natCast_pow 2 (f.mBits + 1)
    rw [← hcast]
    exact_mod_cast manY.isLt
  have hY0 : (0 : Int) ≤ (manY.toNat : Int) := Int.natCast_nonneg _
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ (f.mBits + 4))
  · rw [hcast4, hpow4, hpow3, hpow2]
    by_cases hd0 : d = 0
    · subst d
      by_cases hsub : subtract <;> simp [hsub] <;> omega
    · have hd1 : d = 1 := by omega
      subst d
      by_cases hsub : subtract <;> simp [hsub] <;> omega
  · rw [hcast4, hpow4, hpow3, hpow2]
    by_cases hd0 : d = 0
    · subst d
      by_cases hsub : subtract <;> simp [hsub] <;> omega
    · have hd1 : d = 1 := by omega
      subst d
      by_cases hsub : subtract <;> simp [hsub] <;> omega


/-- The close-path signed sum always fits strictly inside the signed
`mBits+4`-bit range. -/
theorem FAddV3.closeSum_bounds (f : Format) (manX manY : BitVec (f.mBits + 1))
    (subtract : Bool) (d : Nat) (hd : d ≤ 1) :
    -((2 ^ (f.mBits + 3) : Nat) : Int) <
        (FAddV3.closeSum f manX manY subtract d).toInt ∧
      (FAddV3.closeSum f manX manY subtract d).toInt <
        ((2 ^ (f.mBits + 3) : Nat) : Int) := by
  have hS := FAddV3.closeSum_toInt f manX manY subtract d hd
  rw [hS]
  have hpow2 : (2 : Int) ^ (f.mBits + 2) = 2 * (2 : Int) ^ (f.mBits + 1) := by
    rw [show f.mBits + 2 = (f.mBits + 1) + 1 by omega, Int.pow_succ, Int.mul_comm]
  have hpow3 : (2 : Int) ^ (f.mBits + 3) = 2 * (2 : Int) ^ (f.mBits + 2) := by
    rw [show f.mBits + 3 = (f.mBits + 2) + 1 by omega, Int.pow_succ, Int.mul_comm]
  have hcast3 : ((2 ^ (f.mBits + 3) : Nat) : Int) = (2 : Int) ^ (f.mBits + 3) :=
    Int.natCast_pow 2 (f.mBits + 3)
  have hXlt : (manX.toNat : Int) < (2 : Int) ^ (f.mBits + 1) := by
    have hcast : ((2 ^ (f.mBits + 1) : Nat) : Int) = (2 : Int) ^ (f.mBits + 1) :=
      Int.natCast_pow 2 (f.mBits + 1)
    rw [← hcast]
    exact_mod_cast manX.isLt
  have hYlt : (manY.toNat : Int) < (2 : Int) ^ (f.mBits + 1) := by
    have hcast : ((2 ^ (f.mBits + 1) : Nat) : Int) = (2 : Int) ^ (f.mBits + 1) :=
      Int.natCast_pow 2 (f.mBits + 1)
    rw [← hcast]
    exact_mod_cast manY.isLt
  have hY0 : (0 : Int) ≤ (manY.toNat : Int) := Int.natCast_nonneg _
  have hX0 : (0 : Int) ≤ (manX.toNat : Int) := Int.natCast_nonneg _
  have hd_pow_le : (2 : Int) ^ d ≤ 2 := by
    by_cases hd0 : d = 0
    · subst d; simp
    · have hd1 : d = 1 := by omega
      subst d; simp
  have hXmul_le : (manX.toNat : Int) * (2 : Int) ^ d ≤ (manX.toNat : Int) * 2 :=
    Int.mul_le_mul_of_nonneg_left hd_pow_le hX0
  have hX2 : (manX.toNat : Int) * 2 < (2 : Int) ^ (f.mBits + 2) := by omega
  have hXmul_lt : (manX.toNat : Int) * (2 : Int) ^ d < (2 : Int) ^ (f.mBits + 2) := by
    calc
      (manX.toNat : Int) * (2 : Int) ^ d ≤ (manX.toNat : Int) * 2 := hXmul_le
      _ < (2 : Int) ^ (f.mBits + 2) := hX2
  rw [hcast3, hpow3, hpow2]
  by_cases hd0 : d = 0
  · subst d
    by_cases hsub : subtract <;> simp [hsub] <;> constructor <;> omega
  · have hd1 : d = 1 := by omega
    subst d
    by_cases hsub : subtract <;> simp [hsub] <;> constructor <;> omega

/-- The close-path sign bit is the sign of the signed sum. -/
theorem FAddV3.closeSumNegative_eq (f : Format)
    (manX manY : BitVec (f.mBits + 1)) (subtract : Bool) (d : Nat) :
    FAddV3.closeSumNegative f manX manY subtract d =
      decide ((FAddV3.closeSum f manX manY subtract d).toInt < 0) := by
  unfold FAddV3.closeSumNegative
  have h := getLsbD_last_eq_decide_toInt_neg (f.mBits + 4) (by omega)
    (FAddV3.closeSum f manX manY subtract d)
  simpa [show f.mBits + 4 - 1 = f.mBits + 3 by omega] using h


/-- The close-path absolute sum is the unsigned magnitude of the signed sum. -/
theorem FAddV3.closeSumAbsolute_toNat (f : Format)
    (manX manY : BitVec (f.mBits + 1)) (subtract : Bool) (d : Nat) (hd : d ≤ 1) :
    (FAddV3.closeSumAbsolute f manX manY subtract d).toNat =
      (FAddV3.closeSum f manX manY subtract d).toInt.natAbs := by
  let S := FAddV3.closeSum f manX manY subtract d
  let N := FAddV3.closeSumNegative f manX manY subtract d
  have hbounds : -((2 ^ (f.mBits + 3) : Nat) : Int) < S.toInt ∧
      S.toInt < ((2 ^ (f.mBits + 3) : Nat) : Int) := by
    simpa [S] using FAddV3.closeSum_bounds f manX manY subtract d hd
  have hN : N = decide (S.toInt < 0) := by
    dsimp [N, S]
    exact FAddV3.closeSumNegative_eq f manX manY subtract d
  change ((if N then -S else S).extractLsb' 0 (f.mBits + 3)).toNat = S.toInt.natAbs
  by_cases hneg : S.toInt < 0
  · have hNtrue : N = true := by
      rw [hN]
      simp [hneg]
    rw [hNtrue]
    simp only [ite_true]
    rw [BitVec.extractLsb'_toNat]
    simp only [Nat.shiftRight_zero]
    have hnot : ¬ 2 * S.toNat < 2 ^ (f.mBits + 4) := by
      intro hlt
      have hto : S.toInt = (S.toNat : Int) := by
        unfold BitVec.toInt
        rw [ite_eq_left hlt]
      omega
    have hS_toInt : S.toInt = (S.toNat : Int) - ((2 ^ (f.mBits + 4) : Nat) : Int) := by
      unfold BitVec.toInt
      rw [ite_eq_right hnot]
    let D := 2 ^ (f.mBits + 4) - S.toNat
    have hDcast : (D : Int) = ((2 ^ (f.mBits + 4) : Nat) : Int) - (S.toNat : Int) := by
      dsimp [D]
      exact Int.natCast_sub (Nat.le_of_lt S.isLt)
    have hDint : (D : Int) = -S.toInt := by
      omega
    have hDlt : D < 2 ^ (f.mBits + 3) := by
      have hnegSlt : -S.toInt < ((2 ^ (f.mBits + 3) : Nat) : Int) := by
        simpa using (Int.neg_lt_neg_iff.mpr hbounds.1)
      have hDint' : (D : Int) < ((2 ^ (f.mBits + 3) : Nat) : Int) := by
        rw [hDint]
        exact hnegSlt
      exact_mod_cast hDint'
    have hpos : 0 < S.toNat := by
      by_cases h0 : S.toNat = 0
      · rw [h0] at hnot
        simp at hnot
      · omega
    have hneg_toNat : (-S).toNat = D := by
      rw [BitVec.toNat_neg]
      dsimp [D]
      apply Nat.mod_eq_of_lt
      omega
    rw [hneg_toNat, Nat.mod_eq_of_lt hDlt]
    have hnatAbs : S.toInt.natAbs = D := by
      calc
        S.toInt.natAbs = (-S.toInt).natAbs := (Int.natAbs_neg S.toInt).symm
        _ = D := by
          rw [← hDint]
          exact Int.natAbs_natCast D
    exact hnatAbs.symm
  · have hNfalse : N = false := by
      rw [hN]
      simp [hneg]
    rw [hNfalse]
    simp only [Bool.false_eq_true, ite_false]
    rw [BitVec.extractLsb'_toNat]
    simp only [Nat.shiftRight_zero]
    have hS_toNat : S.toInt = (S.toNat : Int) := by
      by_cases hlt : 2 * S.toNat < 2 ^ (f.mBits + 4)
      · unfold BitVec.toInt
        rw [ite_eq_left hlt]
      · exfalso
        apply hneg
        unfold BitVec.toInt
        rw [ite_eq_right hlt]
        have hltNat : (S.toNat : Int) < ((2 ^ (f.mBits + 4) : Nat) : Int) := by
          exact_mod_cast S.isLt
        omega
    have hSlt : S.toNat < 2 ^ (f.mBits + 3) := by
      have hSi : (S.toNat : Int) < ((2 ^ (f.mBits + 3) : Nat) : Int) := by
        have hb := hbounds.2
        omega
      exact_mod_cast hSi
    rw [Nat.mod_eq_of_lt hSlt]
    have hnatAbs : S.toInt.natAbs = S.toNat := by
      rw [hS_toNat]
      exact Int.natAbs_natCast S.toNat
    exact hnatAbs.symm


/-- In the close path the exact magnitude is the absolute close sum scaled by
the smaller exponent's scale. -/
theorem FAddV3.close_resultMagnitude_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) :
    let s := FAddV3.sortOperands f a b
    FAddV3.resultMagnitude f a b =
      (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat *
        2 ^ FAddV3.scaleActual f s.expY := by
  intro s
  have hle' : s.d ≤ 1 := hle
  let X := s.manX.toNat
  let Y := s.manY.toNat
  let Yint : Int := if s.subtract then -(Y : Int) else (Y : Int)
  let S := FAddV3.closeSum f s.manX s.manY s.subtract s.d
  let scaleX := FAddV3.scaleActual f s.expX
  let scaleY := FAddV3.scaleActual f s.expY
  let PX : Int := ((2 ^ scaleX : Nat) : Int)
  let PY : Int := ((2 ^ scaleY : Nat) : Int)
  let Pd : Int := ((2 ^ s.d : Nat) : Int)
  have hscale : scaleX = scaleY + s.d := by
    dsimp [scaleX, scaleY]
    exact FAddV3.sortOperands_scale_diff f hf a b ha hb
  have hP : PX = PY * Pd := by
    dsimp [PX, PY, Pd]
    have hnat : 2 ^ scaleX = 2 ^ scaleY * 2 ^ s.d := by
      rw [hscale, Nat.pow_add]
    exact_mod_cast hnat
  have hS := FAddV3.closeSum_toInt f s.manX s.manY s.subtract s.d hle'
  have hS' : S.toInt = (X : Int) * Pd + Yint := by
    dsimp [S, X, Yint, Pd]
    rw [hS]
  have hYterm : (if s.subtract then
        -((s.manY.toNat : Int) * ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int))
      else
        ((s.manY.toNat : Int) * ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int)))
      = Yint * PY := by
    dsimp [Yint, PY, scaleY, Y]
    cases s.subtract <;> simp [Int.neg_mul]
  have hs_eq : FAddV3.sortOperands f a b = s := rfl
  have hExact : FAddV3.exactSum f a b =
      (if s.signX then (-1 : Int) else 1) *
        ((X : Int) * PX + Yint * PY) := by
    have h := FAddV3.exactSum_eq_sorted_explicit f hf a b ha hb
    rw [hs_eq] at h
    rw [hYterm] at h
    simpa [X, PX, PY, scaleX, scaleY] using h
  have hExpr : (X : Int) * PX + Yint * PY = S.toInt * PY := by
    rw [hS', hP]
    rw [Int.add_mul]
    ac_rfl
  have hMag0 : FAddV3.resultMagnitude f a b =
      S.toInt.natAbs * ((2 ^ scaleY : Nat) : Int).natAbs := by
    unfold FAddV3.resultMagnitude
    rw [hExact, hExpr]
    cases s.signX
    · simp only [Bool.false_eq_true, ite_false, Int.one_mul]
      rw [Int.natAbs_mul]
    · simp only [ite_true, Int.neg_one_mul]
      rw [Int.natAbs_neg, Int.natAbs_mul]
  have hAbs : S.toInt.natAbs =
      (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat := by
    simpa [S] using
      (FAddV3.closeSumAbsolute_toNat f s.manX s.manY s.subtract s.d hle').symm
  rw [hAbs, Int.natAbs_natCast] at hMag0
  simpa [scaleY] using hMag0


/-- The exact signed sum in the close path is the signed close sum scaled by
the smaller exponent's scale. -/
theorem FAddV3.close_exactSum_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) :
    let s := FAddV3.sortOperands f a b
    FAddV3.exactSum f a b =
      (if s.signX then (-1 : Int) else 1) *
        ((FAddV3.closeSum f s.manX s.manY s.subtract s.d).toInt *
          ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int)) := by
  intro s
  have hle' : s.d ≤ 1 := hle
  let X := s.manX.toNat
  let Y := s.manY.toNat
  let Yint : Int := if s.subtract then -(Y : Int) else (Y : Int)
  let S := FAddV3.closeSum f s.manX s.manY s.subtract s.d
  let scaleX := FAddV3.scaleActual f s.expX
  let scaleY := FAddV3.scaleActual f s.expY
  let PX : Int := ((2 ^ scaleX : Nat) : Int)
  let PY : Int := ((2 ^ scaleY : Nat) : Int)
  let Pd : Int := ((2 ^ s.d : Nat) : Int)
  have hscale : scaleX = scaleY + s.d := by
    dsimp [scaleX, scaleY]
    exact FAddV3.sortOperands_scale_diff f hf a b ha hb
  have hP : PX = PY * Pd := by
    dsimp [PX, PY, Pd]
    have hnat : 2 ^ scaleX = 2 ^ scaleY * 2 ^ s.d := by
      rw [hscale, Nat.pow_add]
    exact_mod_cast hnat
  have hS := FAddV3.closeSum_toInt f s.manX s.manY s.subtract s.d hle'
  have hS' : S.toInt = (X : Int) * Pd + Yint := by
    dsimp [S, X, Yint, Pd]
    rw [hS]
  have hYterm : (if s.subtract then
        -((s.manY.toNat : Int) * ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int))
      else
        ((s.manY.toNat : Int) * ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int)))
      = Yint * PY := by
    dsimp [Yint, PY, scaleY, Y]
    cases s.subtract <;> simp [Int.neg_mul]
  have hs_eq : FAddV3.sortOperands f a b = s := rfl
  have hExact : FAddV3.exactSum f a b =
      (if s.signX then (-1 : Int) else 1) *
        ((X : Int) * PX + Yint * PY) := by
    have h := FAddV3.exactSum_eq_sorted_explicit f hf a b ha hb
    rw [hs_eq] at h
    rw [hYterm] at h
    simpa [X, PX, PY, scaleX, scaleY] using h
  have hExpr : (X : Int) * PX + Yint * PY = S.toInt * PY := by
    rw [hS', hP]
    rw [Int.add_mul]
    ac_rfl
  rw [hExact, hExpr]

theorem FAddV3.close_resultSign_eq (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode) :
    let s := FAddV3.sortOperands f a b
    FAddV3.resultSign f a b rm =
      if ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) then
        (s.subtract && decide (rm = RoundingMode.RDN))
      else
        (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) := by
  intro s
  let S := FAddV3.closeSum f s.manX s.manY s.subtract s.d
  let N := FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d
  let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
  let PY : Int := ((2 ^ FAddV3.scaleActual f s.expY : Nat) : Int)
  change FAddV3.resultSign f a b rm =
    if (sumAbs.toNat == 0) then
      (s.subtract && decide (rm = RoundingMode.RDN))
    else (s.signX != N)
  have hPYpos : 0 < PY := by
    dsimp [PY]
    have hpos := Nat.two_pow_pos (FAddV3.scaleActual f s.expY)
    exact_mod_cast hpos
  have hExact : FAddV3.exactSum f a b =
      (if s.signX then (-1 : Int) else 1) * (S.toInt * PY) := by
    simpa [S, PY] using FAddV3.close_exactSum_eq f hf a b ha hb hle
  have hAbs : sumAbs.toNat = S.toInt.natAbs := by
    simpa [sumAbs, S] using FAddV3.closeSumAbsolute_toNat f s.manX s.manY s.subtract s.d hle
  have hN : N = decide (S.toInt < 0) := by
    simpa [N, S] using FAddV3.closeSumNegative_eq f s.manX s.manY s.subtract s.d
  have hzero_iff : FAddV3.exactSum f a b = 0 ↔ sumAbs.toNat = 0 := by
    constructor
    · intro hE
      have hE0 : (if s.signX then (-1 : Int) else 1) * (S.toInt * PY) = 0 := by
        rw [← hExact]
        exact hE
      have hfac : (if s.signX then (-1 : Int) else 1) ≠ 0 := by
        cases s.signX <;> simp
      have hprod : S.toInt * PY = 0 :=
        (Int.mul_eq_zero.mp hE0).resolve_left hfac
      have hS0 : S.toInt = 0 :=
        (Int.mul_eq_zero.mp hprod).resolve_right (Int.ne_of_gt hPYpos)
      rw [hAbs, Int.natAbs_eq_zero.mpr hS0]
    · intro hsum0
      have hAbs0 : S.toInt.natAbs = 0 := by rwa [hAbs] at hsum0
      have hS0 : S.toInt = 0 := Int.natAbs_eq_zero.mp hAbs0
      rw [hExact, hS0]
      simp
  have hsub : s.subtract = (FAddV3.operandSign f a != FAddV3.operandSign f b) := by
    simpa [s, FAddV3.operandSign] using FAddV3.sortOperands_subtract f a b
  by_cases hzero : FAddV3.exactSum f a b = 0
  · have hsum0 : sumAbs.toNat = 0 := hzero_iff.mp hzero
    have hzbool : (sumAbs.toNat == 0) = true := by
      simp [hsum0]
    rw [FAddV3.resultSign, ite_eq_left hzero, FAddV3.resultZeroSign, hsub]
    simp only [hzbool, ite_true]
  · have hsumne : sumAbs.toNat ≠ 0 := by
      intro h0
      exact hzero (hzero_iff.mpr h0)
    have hzbool : (sumAbs.toNat == 0) = false := by
      cases hb : sumAbs.toNat == 0 with
      | false => rfl
      | true => exact absurd (by simpa using hb) hsumne
    have hSne : S.toInt ≠ 0 := by
      intro hS0
      apply hzero
      rw [hExact, hS0]
      simp
    have hsign : decide (FAddV3.exactSum f a b < 0) = (s.signX != N) := by
      rw [hN]
      by_cases hsx : s.signX = true
      · have hEq : FAddV3.exactSum f a b = -(S.toInt * PY) := by
          rw [hExact, hsx]
          simp
        by_cases hnegS : S.toInt < 0
        · have hprodneg : S.toInt * PY < 0 := Int.mul_neg_of_neg_of_pos hnegS hPYpos
          have hpos : 0 < FAddV3.exactSum f a b := by rw [hEq]; omega
          have hnotneg : ¬ FAddV3.exactSum f a b < 0 := by omega
          simp [hsx, hnegS, hnotneg]
        · have hSpos : 0 < S.toInt := by omega
          have hprodpos : 0 < S.toInt * PY := Int.mul_pos hSpos hPYpos
          have hneg : FAddV3.exactSum f a b < 0 := by rw [hEq]; omega
          simp [hsx, hnegS, hneg]
      · have hfalse : s.signX = false := by
          cases h : s.signX with
          | false => rfl
          | true => exact absurd h hsx
        have hEq : FAddV3.exactSum f a b = S.toInt * PY := by
          rw [hExact, hfalse]
          simp
        by_cases hnegS : S.toInt < 0
        · have hprodneg : S.toInt * PY < 0 := Int.mul_neg_of_neg_of_pos hnegS hPYpos
          have hneg : FAddV3.exactSum f a b < 0 := by rw [hEq]; exact hprodneg
          simp [hfalse, hnegS, hneg]
        · have hSpos : 0 < S.toInt := by omega
          have hprodpos : 0 < S.toInt * PY := Int.mul_pos hSpos hPYpos
          have hnotneg : ¬ FAddV3.exactSum f a b < 0 := by rw [hEq]; omega
          simp [hfalse, hnegS, hnotneg]
    rw [FAddV3.resultSign, ite_eq_right hzero]
    rw [hzbool]
    simp only [Bool.false_eq_true, ite_false]
    exact hsign


theorem FAddV3.mBits_lt_two_log2Ceil (f : Format) (hf : f.Valid) :
    f.mBits < 2 ^ (log2Ceil (f.mBits + 2)) := by
  have hm1 : 1 ≤ f.mBits := hf.2
  have hn : ¬ f.mBits + 2 ≤ 1 := by omega
  unfold log2Ceil
  rw [ite_eq_right hn]
  have hxne : f.mBits + 1 ≠ 0 := by omega
  have hlog : f.mBits + 1 < 2 ^ (Nat.log2 (f.mBits + 1) + 1) := by
    have h := Nat.log2_lt (n := f.mBits + 1) (k := Nat.log2 (f.mBits + 1) + 1) hxne
    exact h.mp (by omega)
  have hsub : f.mBits + 2 - 1 = f.mBits + 1 := by omega
  rw [hsub]
  omega

theorem FAddV3.closeLeadingZeros_le_mBits (f : Format) (x : BitVec (f.mBits + 3)) :
    FAddV3.closeLeadingZeros f x ≤ f.mBits := by
  unfold FAddV3.closeLeadingZeros
  omega

theorem FAddV3.closeLeadingZeros_eq (f : Format) (x : BitVec (f.mBits + 3))
    (hxlt : x.toNat < 2 ^ (f.mBits + 1)) :
    FAddV3.closeLeadingZeros f x = f.mBits - Nat.log2 x.toNat := by
  unfold FAddV3.closeLeadingZeros
  rw [Nat.mod_eq_of_lt hxlt]

theorem FAddV3.close_leftShift_toNat (f : Format) (hf : f.Valid)
    (expY : BitVec f.eBits) (hlo : f.eMin ≤ expY.toInt)
    (hhi : expY.toInt ≤ f.eMax) :
    (expY - BitVec.ofInt f.eBits f.eMin).toNat =
      (expY.toInt - f.eMin).toNat := by
  let scale := (expY.toInt - f.eMin).toNat
  have hdiffnonneg : 0 ≤ expY.toInt - f.eMin := by omega
  have hscaleInt : (scale : Int) = expY.toInt - f.eMin := Int.toNat_of_nonneg hdiffnonneg
  have hspan := FAddV3.eMax_eq_eMin_add f hf
  have hpowlt : ((2 ^ f.eBits - 3 : Nat) : Int) < ((2 ^ f.eBits : Nat) : Int) := by
    have hw : 2 ≤ f.eBits := hf.1
    have h4 : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 2 ≤ f.eBits)
      omega
    omega
  have hdiffLt : expY.toInt - f.eMin < ((2 ^ f.eBits : Nat) : Int) := by
    have hYhi := hhi
    omega
  have hscaleLt : scale < 2 ^ f.eBits := by
    have hscaleIntLt : (scale : Int) < ((2 ^ f.eBits : Nat) : Int) := by
      rw [hscaleInt]
      exact hdiffLt
    exact (Int.toNat_lt (n := 2 ^ f.eBits) hdiffnonneg).mpr hdiffLt
  have hsubInt : (expY - BitVec.ofInt f.eBits f.eMin).toInt =
      Int.bmod (scale : Int) (2 ^ f.eBits) := by
    rw [BitVec.toInt_sub, FAddV3.ofInt_eMin_toInt f hf, hscaleInt]
  exact toNat_eq_of_toInt_bmod (x := expY - BitVec.ofInt f.eBits f.eMin)
    (d := scale) hscaleLt hsubInt

theorem FAddV3.close_expNorm_toInt (f : Format) (hf : f.Valid) (expY : BitVec f.eBits)
    (leadingZeros : Nat) (hYlo : f.eMin ≤ expY.toInt)
    (hYhi : expY.toInt ≤ f.eMax) (hlz : leadingZeros ≤ f.mBits) :
    let L := log2Ceil (f.mBits + 2)
    let lzVec := BitVec.ofNat (L + 1) leadingZeros
    let w := Nat.max f.eBits (L + 1) + 1
    (BitVec.signExtend w expY - BitVec.signExtend w lzVec).toInt =
      expY.toInt - leadingZeros := by
  intro L lzVec w
  have hw : 2 ≤ f.eBits := hf.1
  have hmbL : f.mBits < 2 ^ L := by
    simpa [L] using FAddV3.mBits_lt_two_log2Ceil f hf
  have hlzlt : leadingZeros < 2 ^ L := by omega
  have hlzlt2 : leadingZeros < 2 ^ (L + 1) := by
    have h := pow_two_eq_two_mul_pred (L + 1) (by omega)
    omega
  have hlzvec_toNat : lzVec.toNat = leadingZeros := by
    dsimp [lzVec]
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlzlt2
  have hlzvec_toInt : lzVec.toInt = (leadingZeros : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (x := lzVec)]
    · exact_mod_cast hlzvec_toNat
    · rw [hlzvec_toNat]
      have h2 : 2 * leadingZeros < 2 ^ (L + 1) := by
        have h := pow_two_eq_two_mul_pred (L + 1) (by omega)
        omega
      exact h2
  have hwe : f.eBits ≤ w := by
    dsimp [w]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
  have hwL : L + 1 ≤ w := by
    dsimp [w]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
  have hYse : (BitVec.signExtend w expY).toInt = expY.toInt :=
    toInt_signExtend_of_le (by omega : 1 ≤ f.eBits) hwe expY
  have hLse : (BitVec.signExtend w lzVec).toInt = lzVec.toInt :=
    toInt_signExtend_of_le (by omega : 1 ≤ L + 1) hwL lzVec
  rw [BitVec.toInt_sub, hYse, hLse, hlzvec_toInt]
  have hw1 : w - 1 = Nat.max f.eBits (L + 1) := by dsimp [w]
  have hwe1 : f.eBits ≤ w - 1 := by rw [hw1]; exact Nat.le_max_left _ _
  have hwL1 : L + 1 ≤ w - 1 := by rw [hw1]; exact Nat.le_max_right _ _
  have hpowEw : (2 : Int) ^ f.eBits ≤ (2 : Int) ^ (w - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hwe1
  have hpowLw : (2 : Int) ^ (L + 1) ≤ (2 : Int) ^ (w - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hwL1
  have hwpos : 1 ≤ w := by dsimp [w]; omega
  have hpowWeq : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    calc
      (2 : Int) ^ w = (2 : Int) ^ ((w - 1) + 1) :=
        congrArg (fun n : Nat => (2 : Int) ^ n) (by omega)
      _ = (2 : Int) ^ (w - 1) * 2 := by rw [Int.pow_succ]
      _ = 2 * (2 : Int) ^ (w - 1) := by rw [Int.mul_comm]
  have hcastw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := Int.natCast_pow 2 w
  have hpowEeq : (2 : Int) ^ f.eBits = 2 * (2 : Int) ^ (f.eBits - 1) := by
    calc
      (2 : Int) ^ f.eBits = (2 : Int) ^ ((f.eBits - 1) + 1) :=
        congrArg (fun n : Nat => (2 : Int) ^ n) (by omega)
      _ = (2 : Int) ^ (f.eBits - 1) * 2 := by rw [Int.pow_succ]
      _ = 2 * (2 : Int) ^ (f.eBits - 1) := by rw [Int.mul_comm]
  have hpowL2 : (2 : Int) ^ (L + 1) = 2 * (2 : Int) ^ L := by
    rw [Int.pow_succ, Int.mul_comm]
  have hmbI : ((f.mBits : Nat) : Int) < (2 : Int) ^ L := by exact_mod_cast hmbL
  have hLhalf : 2 * ((f.mBits : Nat) : Int) < (2 : Int) ^ (w - 1) := by
    have h := hpowLw
    have h2 := hpowL2
    omega
  have hEhalf : 2 * (2 : Int) ^ (f.eBits - 1) ≤ (2 : Int) ^ (w - 1) := by
    have h := hpowEw
    have h2 := hpowEeq
    omega
  have heMaxEq : f.eMax = (2 : Int) ^ (f.eBits - 1) - 1 := by
    simpa [Format.eMax] using bias_intCast f
  have heMinEq : f.eMin = 2 - (2 : Int) ^ (f.eBits - 1) := by
    unfold Format.eMin
    have hb := bias_intCast f
    omega
  have hdiff_upper : expY.toInt - leadingZeros < (2 : Int) ^ (w - 1) := by
    have hYhi' := hYhi
    have hEpowle : (2 : Int) ^ (f.eBits - 1) ≤ (2 : Int) ^ (w - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : f.eBits - 1 ≤ w - 1)
    have hle0 : (0 : Int) ≤ (leadingZeros : Nat) := Int.natCast_nonneg _
    have hmaxlt : f.eMax < (2 : Int) ^ (f.eBits - 1) := by
      rw [heMaxEq]
      omega
    omega
  have hdiff_lower : -(2 : Int) ^ (w - 1) ≤ expY.toInt - leadingZeros := by
    have hleadle : ((leadingZeros : Nat) : Int) ≤ ((f.mBits : Nat) : Int) := by
      exact_mod_cast hlz
    have := hYlo
    have hspan := heMinEq
    omega
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ w)
  · rw [hcastw, hpowWeq]
    omega
  · rw [hcastw, hpowWeq]
    omega


/-- The close-path absolute sum lies below `2^(mBits+3)`. -/
theorem FAddV3.closeSumAbsolute_lt (f : Format)
    (manX manY : BitVec (f.mBits + 1)) (subtract : Bool) (d : Nat) (hd : d ≤ 1) :
    (FAddV3.closeSumAbsolute f manX manY subtract d).toNat < 2 ^ (f.mBits + 3) := by
  let S := FAddV3.closeSum f manX manY subtract d
  have hbounds : -((2 ^ (f.mBits + 3) : Nat) : Int) < S.toInt ∧
      S.toInt < ((2 ^ (f.mBits + 3) : Nat) : Int) := by
    simpa [S] using FAddV3.closeSum_bounds f manX manY subtract d hd
  have hAbs : (FAddV3.closeSumAbsolute f manX manY subtract d).toNat = S.toInt.natAbs := by
    simpa [S] using FAddV3.closeSumAbsolute_toNat f manX manY subtract d hd
  rw [hAbs]
  have hnatAbs : (S.toInt.natAbs : Int) < ((2 ^ (f.mBits + 3) : Nat) : Int) := by
    rcases Int.natAbs_eq S.toInt with h | h
    · have hnonneg : (S.toInt.natAbs : Int) = S.toInt := by rw [h]; simp
      rw [hnonneg]
      exact hbounds.2
    · have hnonneg : (S.toInt.natAbs : Int) = -S.toInt := by rw [h]; simp
      rw [hnonneg]
      have hneg : -S.toInt < ((2 ^ (f.mBits + 3) : Nat) : Int) := by
        simpa using (Int.neg_lt_neg_iff.mpr hbounds.1)
      exact hneg
  exact_mod_cast hnatAbs


/-- Adding two to an actual exponent under the no-overflow bound adds two to
its integer value. -/
theorem FAddV3.actualExp_add_two_toInt (f : Format) (hf : f.Valid)
    (x : BitVec f.eBits) (hlo : f.eMin ≤ x.toInt)
    (hhi : x.toInt + 2 ≤ f.eMax) :
    (x + BitVec.ofNat f.eBits 2).toInt = x.toInt + 2 := by
  have hw : 2 ≤ f.eBits := hf.1
  have hspan := FAddV3.eMax_eq_eMin_add f hf
  have h3 : 3 ≤ f.eBits := by
    by_cases h : 3 ≤ f.eBits
    · exact h
    · exfalso
      have he2 : f.eBits = 2 := by omega
      have hspan2 : f.eMax = f.eMin + ((2 ^ 2 - 3 : Nat) : Int) := by
        simpa [he2] using hspan
      have hnum : ((2 ^ 2 - 3 : Nat) : Int) = 1 := by omega
      omega
  have h8 : 8 ≤ 2 ^ f.eBits := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) h3
    simpa using h
  have h2nat : (BitVec.ofNat f.eBits 2).toNat = 2 := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have h2 : (BitVec.ofNat f.eBits 2).toInt = 2 := by
    rw [BitVec.toInt_eq_toNat_of_lt (x := BitVec.ofNat f.eBits 2)]
    · exact_mod_cast h2nat
    · rw [h2nat]
      omega
  have hpow : 2 ^ f.eBits = 2 * 2 ^ (f.eBits - 1) := pow_two_eq_two_mul_pred f.eBits (by omega)
  have hpowI : ((2 ^ f.eBits : Nat) : Int) = 2 * (2 : Int) ^ (f.eBits - 1) := by
    exact_mod_cast hpow
  have hbI : (f.bias : Int) = (2 : Int) ^ (f.eBits - 1) - 1 := bias_intCast f
  rw [BitVec.toInt_add, h2]
  apply Int.bmod_eq_of_le_mul_two (y := 2 ^ f.eBits)
  · have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    rw [hpowI]
    omega
  · have hemin : f.eMin = 1 - (f.bias : Int) := rfl
    have hem : f.eMax = (f.bias : Int) := rfl
    rw [hpowI]
    omega


theorem FAddV3.mul_two_pow_eq_div_four (A i : Nat) :
    A * 2 ^ i = (A / 4) * 2 ^ (i + 2) + (A % 4) * 2 ^ i := by
  have h : 4 * (A / 4) + A % 4 = A := Nat.div_add_mod A 4
  have hpow : 2 ^ (i + 2) = 2 ^ i * 4 := by
    calc
      2 ^ (i + 2) = 2 ^ ((i + 1) + 1) :=
        congrArg (fun n : Nat => 2 ^ n) (by omega)
      _ = 2 ^ (i + 1) * 2 := by rw [Nat.pow_succ]
      _ = (2 ^ i * 2) * 2 := by rw [Nat.pow_succ]
      _ = 2 ^ i * 4 := by
        rw [show (4 : Nat) = 2 * 2 by rfl]
        ac_rfl
  calc
    A * 2 ^ i = (4 * (A / 4) + A % 4) * 2 ^ i :=
      congrArg (fun x => x * 2 ^ i) h.symm
    _ = (4 * (A / 4)) * 2 ^ i + (A % 4) * 2 ^ i := by rw [Nat.add_mul]
    _ = (A / 4) * 2 ^ (i + 2) + (A % 4) * 2 ^ i := by
      rw [hpow]
      ac_rfl


/-- When the `mBits+2` bit is set, extracting `mBits` bits from position 2
yields `A/4 - 2^mBits`. -/
theorem FAddV3.close_extract_top2 (f : Format) (x : BitVec (f.mBits + 3))
    (A : Nat) (hA : x.toNat = A) (hbit : x.getLsbD (f.mBits + 2) = true)
    (hhi : A < 2 ^ (f.mBits + 3)) :
    (x.extractLsb' 2 f.mBits).toNat = A / 4 - 2 ^ f.mBits := by
  have hloA : 2 ^ (f.mBits + 2) ≤ A := by
    have h := getLsbD_eq_true_iff_two_pow_le x (f.mBits + 2) (by rw [hA]; exact hhi)
    have hb := h.mp hbit
    simpa [hA] using hb
  have hpow4 : 2 ^ f.mBits * 4 = 2 ^ (f.mBits + 2) := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
  have hpow8 : 2 ^ (f.mBits + 1) * 4 = 2 ^ (f.mBits + 3) := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
  have hqlo : 2 ^ f.mBits ≤ A / 4 := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 4)]
    rw [hpow4]
    exact hloA
  have hqhi : A / 4 < 2 ^ (f.mBits + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 4)]
    rw [hpow8]
    exact hhi
  rw [BitVec.extractLsb'_toNat, hA]
  rw [Nat.shiftRight_eq_div_pow]
  have h2 : 2 ^ 2 = 4 := by omega
  rw [h2]
  exact mod_eq_sub_of_half_le (A / 4) (2 ^ f.mBits) hqlo (by omega)

/-- When the `mBits+2` bit is clear and the `mBits+1` bit is set, extracting
`mBits` bits from position 1 yields `A/2 - 2^mBits`. -/
theorem FAddV3.close_extract_top1 (f : Format) (x : BitVec (f.mBits + 3))
    (A : Nat) (hA : x.toNat = A) (hbit2 : x.getLsbD (f.mBits + 2) = false)
    (hbit1 : x.getLsbD (f.mBits + 1) = true) (hhi : A < 2 ^ (f.mBits + 3)) :
    (x.extractLsb' 1 f.mBits).toNat = A / 2 - 2 ^ f.mBits := by
  have hlt2 : A < 2 ^ (f.mBits + 2) := by
    have h := getLsbD_eq_true_iff_two_pow_le x (f.mBits + 2) (by rw [hA]; exact hhi)
    have hn : ¬ 2 ^ (f.mBits + 2) ≤ A := by
      intro hle
      have hle' : 2 ^ (f.mBits + 2) ≤ x.toNat := by simpa [hA] using hle
      have hb := h.mpr hle'
      rw [hbit2] at hb
      cases hb
    omega
  have hloA : 2 ^ (f.mBits + 1) ≤ A := by
    have h := getLsbD_eq_true_iff_two_pow_le x (f.mBits + 1) (by rw [hA]; exact hlt2)
    have hb := h.mp hbit1
    simpa [hA] using hb
  have hpow2 : 2 ^ f.mBits * 2 = 2 ^ (f.mBits + 1) := by
    rw [show (2 : Nat) = 2 ^ 1 by rfl, ← Nat.pow_add]
  have hpow4 : 2 ^ (f.mBits + 1) * 2 = 2 ^ (f.mBits + 2) := by
    rw [show (2 : Nat) = 2 ^ 1 by rfl, ← Nat.pow_add]
  have hqlo : 2 ^ f.mBits ≤ A / 2 := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
    rw [hpow2]
    exact hloA
  have hqhi : A / 2 < 2 ^ (f.mBits + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
    rw [hpow4]
    exact hlt2
  rw [BitVec.extractLsb'_toNat, hA]
  rw [Nat.shiftRight_eq_div_pow]
  have h1 : 2 ^ 1 = 2 := rfl
  rw [h1]
  exact mod_eq_sub_of_half_le (A / 2) (2 ^ f.mBits) hqlo (by omega)


/-- Zero close-path result is the exact zero result. -/
theorem FAddV3.close_zero_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode)
    (hzero : (FAddV3.closeSumAbsolute f
        (FAddV3.sortOperands f a b).manX
        (FAddV3.sortOperands f a b).manY
        (FAddV3.sortOperands f a b).subtract
        (FAddV3.sortOperands f a b).d).toNat = 0) :
    let s := FAddV3.sortOperands f a b
    FAddV3.roundPack f rm (FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d) =
      FAddV3.spec f a b rm := by
  intro s
  let u := FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d
  change FAddV3.roundPack f rm u = FAddV3.spec f a b rm
  have hzeroS : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = 0 := by
    simpa [s] using hzero
  have hzbool : ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) = true := by
    rw [hzeroS]
    rfl
  have hfields : u.sign = (s.subtract && decide (rm = RoundingMode.RDN)) ∧
      u.exp = BitVec.ofInt f.eBits (-(f.bias : Int)) ∧
      u.man = BitVec.ofNat f.mBits 0 ∧
      u.roundBit = false ∧ u.stickyBit = false := by
    dsimp only [u]
    unfold FAddV3.close
    simp only [hzbool]
    dsimp
    simp
  rcases hfields with ⟨hu_sign, hu_exp, hu_man, hu_round, hu_sticky⟩
  have hSignSpec : FAddV3.resultSign f a b rm =
      (s.subtract && decide (rm = RoundingMode.RDN)) := by
    have h := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
    simpa [s, hzbool] using h
  have hsign : FAddV3.resultSign f a b rm = u.sign := hSignSpec.trans hu_sign.symm
  have hMag : FAddV3.resultMagnitude f a b =
      (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat *
        2 ^ FAddV3.scaleActual f s.expY := by
    simpa [s] using FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
  have hMag0 : FAddV3.resultMagnitude f a b = 0 := by
    rw [hMag, hzeroS, Nat.zero_mul]
  have hman : u.man.toNat = 0 := by
    rw [hu_man]
    simp
  have hpack := FAddV3.roundPack_exact f u rm 0 (Nat.two_pow_pos f.mBits)
    hman hu_exp hu_round hu_sticky
  simpa [FAddV3.spec, FAddV3.specExp, FAddV3.specMant, hMag0, hsign] using hpack


/-- Nonzero close result that normalizes into the subnormal range is the exact
subnormal result. -/
theorem FAddV3.close_subnormal_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode) :
    let s := FAddV3.sortOperands f a b
    let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
    sumAbs.toNat ≠ 0 →
    sumAbs.getLsbD (f.mBits + 2) = false →
    sumAbs.getLsbD (f.mBits + 1) = false →
    FAddV3.closeOutputSubnormal f s.expY (FAddV3.closeLeadingZeros f sumAbs) = true →
    FAddV3.roundPack f rm (FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d) =
      FAddV3.spec f a b rm := by
  intro s sumAbs hnonzero hbit2 hbit1 hout
  let u := FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d
  let A := sumAbs.toNat
  let leadingZeros := FAddV3.closeLeadingZeros f sumAbs
  let scaleY := FAddV3.scaleActual f s.expY
  change FAddV3.roundPack f rm u = FAddV3.spec f a b rm
  have hA_lt : A < 2 ^ (f.mBits + 3) := by
    dsimp [A, sumAbs]
    exact FAddV3.closeSumAbsolute_lt f s.manX s.manY s.subtract s.d hle
  have hA_lt2 : A < 2 ^ (f.mBits + 2) := by
    have hnot : ¬ 2 ^ (f.mBits + 2) ≤ A := by
      intro hge
      have hb := (getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 2)
        (by simpa [A] using hA_lt)).mpr (by simpa [A] using hge)
      rw [hbit2] at hb
      cases hb
    omega
  have hA_lt1 : A < 2 ^ (f.mBits + 1) := by
    have hnot : ¬ 2 ^ (f.mBits + 1) ≤ A := by
      intro hge
      have hb := (getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 1)
        (by simpa [A] using hA_lt2)).mpr (by simpa [A] using hge)
      rw [hbit1] at hb
      cases hb
    omega
  have hApos : 0 < A := by omega
  have hlead : leadingZeros = f.mBits - Nat.log2 A := by
    dsimp [leadingZeros, A]
    exact FAddV3.closeLeadingZeros_eq f sumAbs (by simpa [A] using hA_lt1)
  have hYlo : f.eMin ≤ s.expY.toInt := by
    simpa [s] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s.expY.toInt ≤ f.eMax := by
    simpa [s] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hleft : FAddV3.closeLeftShift f s.expY = scaleY := by
    dsimp [FAddV3.closeLeftShift, scaleY, FAddV3.scaleActual]
    exact FAddV3.close_leftShift_toNat f hf s.expY hYlo hYhi
  have hExpNorm : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt =
      s.expY.toInt - (leadingZeros : Int) := by
    simpa [FAddV3.closeExpNorm] using
      (FAddV3.close_expNorm_toInt f hf s.expY leadingZeros hYlo hYhi
        (FAddV3.closeLeadingZeros_le_mBits f sumAbs))
  have houtI : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt < f.eMin := by
    have hb := hout
    simp [FAddV3.closeOutputSubnormal] at hb
    exact hb
  have hscaleLt : scaleY < leadingZeros := by
    have hY := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expY hYlo
    have hEN := hExpNorm
    have hlt := houtI
    have hInt : (scaleY : Int) < (leadingZeros : Int) := by
      have hY' : s.expY.toInt = (scaleY : Int) + f.eMin := by simpa [scaleY] using hY
      omega
    exact_mod_cast hInt
  have hlogle : Nat.log2 A ≤ f.mBits := by
    have h := Nat.log2_lt (n := A) (k := f.mBits + 1) (by omega)
    exact Nat.lt_succ_iff.mp (h.mpr hA_lt1)
  have hlogscale : Nat.log2 A + scaleY < f.mBits := by
    omega
  have hAlog : A < 2 ^ (Nat.log2 A + 1) := by
    have h := Nat.log2_lt (n := A) (k := Nat.log2 A + 1) (by omega)
    exact h.mp (by omega)
  have hVlt : A * 2 ^ scaleY < 2 ^ f.mBits := by
    calc
      A * 2 ^ scaleY < 2 ^ (Nat.log2 A + 1) * 2 ^ scaleY :=
        Nat.mul_lt_mul_of_pos_right hAlog (Nat.two_pow_pos scaleY)
      _ = 2 ^ (Nat.log2 A + 1 + scaleY) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ f.mBits := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
  have hzfalse : ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) = false := by
    dsimp [A] at hnonzero
    cases h : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0 with
    | false => rfl
    | true =>
      have hz : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = 0 := by
        simpa using h
      exact absurd hz (by simpa [A, sumAbs] using hnonzero)
  have hbit2Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 2) = false := by
    simpa [sumAbs] using hbit2
  have hbit1Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 1) = false := by
    simpa [sumAbs] using hbit1
  have houtRaw : FAddV3.closeOutputSubnormal f s.expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d)) = true := by
    simpa [sumAbs] using hout
  have hfields : u.sign =
        (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) ∧
      u.exp = BitVec.ofInt f.eBits (-(f.bias : Int)) ∧
      u.man = FAddV3.closeSubnormalMan f
        (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat
        (FAddV3.closeLeftShift f s.expY) ∧
      u.roundBit = false ∧ u.stickyBit = false := by
    dsimp only [u]
    unfold FAddV3.close
    simp only [hzfalse, hbit2Raw, hbit1Raw, houtRaw]
    dsimp
    simp
  rcases hfields with ⟨hu_sign, hu_exp, hu_man, hu_round, hu_sticky⟩
  have hSignSpec : FAddV3.resultSign f a b rm =
      (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) := by
    have h := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
    simpa [s, hzfalse] using h
  have hsign : FAddV3.resultSign f a b rm = u.sign := hSignSpec.trans hu_sign.symm
  have hMag : FAddV3.resultMagnitude f a b = A * 2 ^ scaleY := by
    have h := FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
    simpa [s, sumAbs, A, scaleY] using h
  have hman : u.man.toNat = A * 2 ^ scaleY := by
    rw [hu_man]
    dsimp [FAddV3.closeSubnormalMan]
    rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hSum : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = A := by
      dsimp [A, sumAbs]
    rw [hSum, hleft]
    have hinner : A * 2 ^ scaleY % 2 ^ f.mBits < 2 ^ f.mBits :=
      Nat.mod_lt _ (Nat.two_pow_pos f.mBits)
    rw [Nat.mod_eq_of_lt hinner]
    exact Nat.mod_eq_of_lt hVlt
  have hpack := FAddV3.roundPack_exact f u rm (A * 2 ^ scaleY) hVlt
    hman hu_exp hu_round hu_sticky
  simpa [FAddV3.spec, FAddV3.specExp, FAddV3.specMant, hMag, hsign] using hpack

theorem FAddV3.close_top2_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode)
    (hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2) :
    let s := FAddV3.sortOperands f a b
    let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
    sumAbs.getLsbD (f.mBits + 2) = true →
    FAddV3.roundPack f rm (FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d) =
      FAddV3.spec f a b rm := by
  intro s sumAbs hbit2
  have hw : 2 ≤ f.eBits := hf.1
  let u := FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d
  let A := sumAbs.toNat
  let scaleY := FAddV3.scaleActual f s.expY
  change FAddV3.roundPack f rm u = FAddV3.spec f a b rm
  have hA_lt : A < 2 ^ (f.mBits + 3) := by
    dsimp [A, sumAbs]
    exact FAddV3.closeSumAbsolute_lt f s.manX s.manY s.subtract s.d hle
  have hAlo : 2 ^ (f.mBits + 2) ≤ A := by
    have h := getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 2)
      (by simpa [A] using hA_lt)
    have hb := h.mp hbit2
    simpa [A] using hb
  have hApos : 0 < A := by
    have h2 : 0 < 2 ^ (f.mBits + 2) := Nat.two_pow_pos _
    omega
  let U := scaleY + 2
  let R := (A % 4) * 2 ^ scaleY
  let q := A / 4
  have hYlo : f.eMin ≤ s.expY.toInt := by
    simpa [s] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s.expY.toInt ≤ f.eMax := by
    simpa [s] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hYeq : s.expY.toInt = (scaleY : Int) + f.eMin := by
    have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expY hYlo
    simpa [scaleY] using h
  have hAlo4 : 2 ^ f.mBits ≤ A / 4 := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 4)]
    have hpow4 : 2 ^ f.mBits * 4 = 2 ^ (f.mBits + 2) := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
    rw [hpow4]
    exact hAlo
  have hVge : 2 ^ f.mBits ≤ A * 2 ^ scaleY := by
    have hpowle : 2 ^ f.mBits ≤ 2 ^ (f.mBits + 2) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    have hAle : 2 ^ (f.mBits + 2) ≤ A := hAlo
    have hAtoV : A ≤ A * 2 ^ scaleY := by
      simpa using Nat.mul_le_mul_left A (Nat.one_le_two_pow (n := scaleY))
    exact Nat.le_trans (Nat.le_trans hpowle hAle) hAtoV
  have hlog : Nat.log2 (A * 2 ^ scaleY) = f.mBits + U := by
    have hlog0 : Nat.log2 (A * 2 ^ scaleY) = f.mBits + 2 + scaleY := by
      have h := log2_scaled A 0 scaleY (f.mBits + 2) hAlo hA_lt
        (Nat.two_pow_pos scaleY)
      simpa using h
    dsimp [U]
    omega
  have hzfalse : ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0 with
    | false => rfl
    | true =>
      have hz : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = 0 := by
        simpa using h
      have hzA : A = 0 := by simpa [A, sumAbs] using hz
      omega
  have hbit2Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 2) = true := by
    simpa [sumAbs] using hbit2
  have hfields : u.sign =
        (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) ∧
      u.exp = s.expY + BitVec.ofNat f.eBits 2 ∧
      u.man = sumAbs.extractLsb' 2 f.mBits ∧
      u.roundBit = sumAbs.getLsbD 1 ∧
      u.stickyBit = sumAbs.getLsbD 0 := by
    dsimp only [u]
    unfold FAddV3.close
    simp only [hzfalse, hbit2Raw]
    dsimp
    simp [sumAbs]
  rcases hfields with ⟨hu_sign, hu_exp, hu_man, hu_round, hu_sticky⟩
  have hSignSpec : FAddV3.resultSign f a b rm =
      (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) := by
    have h := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
    simpa [s, hzfalse] using h
  have hsign : FAddV3.resultSign f a b rm = u.sign := hSignSpec.trans hu_sign.symm
  have hMag : FAddV3.resultMagnitude f a b = A * 2 ^ scaleY := by
    have h := FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
    simpa [s, sumAbs, A, scaleY] using h
  have hman : u.man.toNat = A / 4 - 2 ^ f.mBits := by
    rw [hu_man]
    exact FAddV3.close_extract_top2 f sumAbs A (by dsimp [A]) hbit2 hA_lt
  have hq : q = 2 ^ f.mBits + u.man.toNat := by
    dsimp [q]
    rw [hman]
    omega
  have hV : A * 2 ^ scaleY = q * 2 ^ U + R := by
    dsimp [q, R, U]
    exact FAddV3.mul_two_pow_eq_div_four A scaleY
  have hRlt : R < 2 ^ U := by
    dsimp [R, U]
    have hmodlt : A % 4 < 4 := Nat.mod_lt _ (by omega : 0 < 4)
    have hmul := Nat.mul_lt_mul_of_pos_right hmodlt (Nat.two_pow_pos scaleY)
    have hpow : 2 ^ (scaleY + 2) = 4 * 2 ^ scaleY := by
      rw [Nat.pow_add]
      rw [show (2 : Nat) ^ 2 = 4 by rfl]
      ac_rfl
    rw [hpow]
    exact hmul
  have hnoRound : FAddV3.roundExp f (A * 2 ^ scaleY) u.sign rm ≤ 2 ^ f.eBits - 2 := by
    have h := hno
    have h' : FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
        (FAddV3.resultSign f a b rm) rm ≤ 2 ^ f.eBits - 2 := by
      simpa [FAddV3.specExp] using h
    simpa [hMag, hsign] using h'
  have hroundge := FAddV3.roundExp_ge_of_log2 f (A * 2 ^ scaleY) U u.sign rm hVge hlog
  have hUle : U + 1 ≤ 2 ^ f.eBits - 2 := Nat.le_trans hroundge hnoRound
  have hUleNat : U ≤ 2 ^ f.eBits - 3 := by
    have hpow4 : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 2 ≤ f.eBits)
      simpa using h
    omega
  have hUleInt : (U : Int) ≤ ((2 ^ f.eBits - 3 : Nat) : Int) := by
    exact_mod_cast hUleNat
  have hYplus : s.expY.toInt + 2 = (U : Int) + f.eMin := by
    dsimp [U]
    omega
  have hspan := FAddV3.eMax_eq_eMin_add f hf
  have hhi : s.expY.toInt + 2 ≤ f.eMax := by omega
  have hadd := FAddV3.actualExp_add_two_toInt f hf s.expY hYlo hhi
  have hexp : u.exp.toInt = (U : Int) + f.eMin := by
    rw [hu_exp, hadd]
    exact hYplus
  have hUminus : U - 1 = scaleY + 1 := by dsimp [U]
  have hbit1dec : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD 1 =
      decide (2 ≤ A % 4) := by
    have h := getLsbD_eq_decide_mod (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d) 1
    simpa [A, sumAbs] using h
  have hIff : (2 ^ (U - 1) ≤ R) ↔ (2 ≤ A % 4) := by
    rw [hUminus]
    have hpow2 : 2 ^ (scaleY + 1) = 2 * 2 ^ scaleY := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hpow2]
    dsimp [R]
    constructor
    · intro h
      exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos scaleY)
    · intro h
      exact Nat.mul_le_mul_right (2 ^ scaleY) h
  have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by
    rw [hu_round, hbit1dec]
    exact decide_eq_decide.mpr hIff.symm
  have hbit0 : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD 0 =
      decide (A % 2 = 1) := by
    have h := getLsbD_zero_decide (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d)
    simpa [A, sumAbs] using h
  have hRmod : R % 2 ^ (U - 1) = (A % 2) * 2 ^ scaleY := by
    rw [hUminus]
    have hpow2 : 2 ^ (scaleY + 1) = 2 * 2 ^ scaleY := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hpow2]
    dsimp [R]
    rw [Nat.mul_mod_mul_right]
    have hdvd : 2 ∣ 4 := ⟨2, by rfl⟩
    rw [Nat.mod_mod_of_dvd A hdvd]
  have hprodne : (A % 2) * 2 ^ scaleY ≠ 0 ↔ A % 2 = 1 := by
    have hlt : A % 2 < 2 := Nat.mod_lt _ (by omega : 0 < 2)
    have htpos : 0 < 2 ^ scaleY := Nat.two_pow_pos scaleY
    constructor
    · intro hne
      by_cases h0 : A % 2 = 0
      · rw [h0, Nat.zero_mul] at hne
        exact absurd rfl hne
      · omega
    · intro h1
      rw [h1]
      exact Nat.mul_ne_zero (by omega) (Nat.ne_of_gt htpos)
  have hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
    rw [hu_sticky, hbit0, hRmod]
    exact decide_eq_decide.mpr hprodne.symm
  have hpack := FAddV3.roundPack_normal f hf u rm (A * 2 ^ scaleY) U R q
    hV hRlt hq hexp hrb hsb hnoRound
  simpa [FAddV3.spec, FAddV3.specExp, FAddV3.specMant, hMag, hsign] using hpack

theorem FAddV3.close_top1_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode)
    (hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2) :
    let s := FAddV3.sortOperands f a b
    let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
    sumAbs.getLsbD (f.mBits + 2) = false →
    sumAbs.getLsbD (f.mBits + 1) = true →
    FAddV3.roundPack f rm (FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d) =
      FAddV3.spec f a b rm := by
  intro s sumAbs hbit2 hbit1
  have hw : 2 ≤ f.eBits := hf.1
  let u := FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d
  let A := sumAbs.toNat
  let scaleY := FAddV3.scaleActual f s.expY
  change FAddV3.roundPack f rm u = FAddV3.spec f a b rm
  have hA_lt : A < 2 ^ (f.mBits + 3) := by
    dsimp [A, sumAbs]
    exact FAddV3.closeSumAbsolute_lt f s.manX s.manY s.subtract s.d hle
  have hA_lt2 : A < 2 ^ (f.mBits + 2) := by
    have hnot : ¬ 2 ^ (f.mBits + 2) ≤ A := by
      intro hge
      have hb := (getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 2)
        (by simpa [A] using hA_lt)).mpr (by simpa [A] using hge)
      rw [hbit2] at hb
      cases hb
    omega
  have hAlo : 2 ^ (f.mBits + 1) ≤ A := by
    have h := getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 1)
      (by simpa [A] using hA_lt2)
    have hb := h.mp hbit1
    simpa [A] using hb
  have hApos : 0 < A := by
    have h2 : 0 < 2 ^ (f.mBits + 1) := Nat.two_pow_pos _
    omega
  let U := scaleY + 1
  let R := (A % 2) * 2 ^ scaleY
  let q := A / 2
  have hYlo : f.eMin ≤ s.expY.toInt := by
    simpa [s] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s.expY.toInt ≤ f.eMax := by
    simpa [s] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hYeq : s.expY.toInt = (scaleY : Int) + f.eMin := by
    have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expY hYlo
    simpa [scaleY] using h
  have hAlo2 : 2 ^ f.mBits ≤ A / 2 := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
    have hpow2 : 2 ^ f.mBits * 2 = 2 ^ (f.mBits + 1) := by
      rw [show (2 : Nat) = 2 ^ 1 by rfl, ← Nat.pow_add]
    rw [hpow2]
    exact hAlo
  have hVge : 2 ^ f.mBits ≤ A * 2 ^ scaleY := by
    have hpowle : 2 ^ f.mBits ≤ 2 ^ (f.mBits + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
    have hAtoV : A ≤ A * 2 ^ scaleY := by
      simpa using Nat.mul_le_mul_left A (Nat.one_le_two_pow (n := scaleY))
    exact Nat.le_trans (Nat.le_trans hpowle hAlo) hAtoV
  have hlog : Nat.log2 (A * 2 ^ scaleY) = f.mBits + U := by
    have hlog0 : Nat.log2 (A * 2 ^ scaleY) = f.mBits + 1 + scaleY := by
      have h := log2_scaled A 0 scaleY (f.mBits + 1) hAlo hA_lt2
        (Nat.two_pow_pos scaleY)
      simpa using h
    dsimp [U]
    omega
  have hzfalse : ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0 with
    | false => rfl
    | true =>
      have hz : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = 0 := by
        simpa using h
      have hzA : A = 0 := by simpa [A, sumAbs] using hz
      omega
  have hbit2Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 2) = false := by
    simpa [sumAbs] using hbit2
  have hbit1Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 1) = true := by
    simpa [sumAbs] using hbit1
  have hfields : u.sign =
        (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) ∧
      u.exp = s.expY + BitVec.ofNat f.eBits 1 ∧
      u.man = sumAbs.extractLsb' 1 f.mBits ∧
      u.roundBit = sumAbs.getLsbD 0 ∧
      u.stickyBit = false := by
    dsimp only [u]
    unfold FAddV3.close
    simp only [hzfalse, hbit2Raw, hbit1Raw]
    dsimp
    simp [sumAbs]
  rcases hfields with ⟨hu_sign, hu_exp, hu_man, hu_round, hu_sticky⟩
  have hSignSpec : FAddV3.resultSign f a b rm =
      (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) := by
    have h := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
    simpa [s, hzfalse] using h
  have hsign : FAddV3.resultSign f a b rm = u.sign := hSignSpec.trans hu_sign.symm
  have hMag : FAddV3.resultMagnitude f a b = A * 2 ^ scaleY := by
    have h := FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
    simpa [s, sumAbs, A, scaleY] using h
  have hman : u.man.toNat = A / 2 - 2 ^ f.mBits := by
    rw [hu_man]
    exact FAddV3.close_extract_top1 f sumAbs A (by dsimp [A]) hbit2 hbit1 hA_lt
  have hq : q = 2 ^ f.mBits + u.man.toNat := by
    dsimp [q]
    rw [hman]
    omega
  have hV : A * 2 ^ scaleY = q * 2 ^ U + R := by
    dsimp [q, R, U]
    exact FAddV3.mul_two_pow_eq_div_two A scaleY
  have hRlt : R < 2 ^ U := by
    dsimp [R, U]
    have hmodlt : A % 2 < 2 := Nat.mod_lt _ (by omega : 0 < 2)
    have hmul := Nat.mul_lt_mul_of_pos_right hmodlt (Nat.two_pow_pos scaleY)
    have hpow : 2 ^ (scaleY + 1) = 2 * 2 ^ scaleY := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hpow]
    exact hmul
  have hnoRound : FAddV3.roundExp f (A * 2 ^ scaleY) u.sign rm ≤ 2 ^ f.eBits - 2 := by
    have h := hno
    have h' : FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
        (FAddV3.resultSign f a b rm) rm ≤ 2 ^ f.eBits - 2 := by
      simpa [FAddV3.specExp] using h
    simpa [hMag, hsign] using h'
  have hroundge := FAddV3.roundExp_ge_of_log2 f (A * 2 ^ scaleY) U u.sign rm hVge hlog
  have hUle : U + 1 ≤ 2 ^ f.eBits - 2 := Nat.le_trans hroundge hnoRound
  have hUleNat : U ≤ 2 ^ f.eBits - 3 := by
    have hpow4 : 4 ≤ 2 ^ f.eBits := by
      have h := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) (by omega : 2 ≤ f.eBits)
      simpa using h
    omega
  have hUleInt : (U : Int) ≤ ((2 ^ f.eBits - 3 : Nat) : Int) := by
    exact_mod_cast hUleNat
  have hYplus : s.expY.toInt + 1 = (U : Int) + f.eMin := by
    dsimp [U]
    omega
  have hspan := FAddV3.eMax_eq_eMin_add f hf
  have hhi : s.expY.toInt + 1 ≤ f.eMax := by omega
  have hadd := FAddV3.actualExp_add_one_toInt f hf s.expY hYlo hhi
  have hexp : u.exp.toInt = (U : Int) + f.eMin := by
    rw [hu_exp, hadd]
    exact hYplus
  have hUminus : U - 1 = scaleY := by dsimp [U]
  have hbit0 : sumAbs.getLsbD 0 = decide (A % 2 = 1) := by
    have h := getLsbD_zero_decide sumAbs
    simpa [A] using h
  have hIff : (2 ^ (U - 1) ≤ R) ↔ (A % 2 = 1) := by
    rw [hUminus]
    dsimp [R]
    constructor
    · intro h
      have hle : 1 ≤ A % 2 := by
        rcases Nat.eq_zero_or_pos (A % 2) with h0 | hpos
        · rw [h0, Nat.zero_mul] at h
          have := Nat.two_pow_pos scaleY
          omega
        · omega
      have hlt : A % 2 < 2 := Nat.mod_lt _ (by omega : 0 < 2)
      omega
    · intro h
      rw [h]
      simp
  have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ R) := by
    rw [hu_round, hbit0]
    exact decide_eq_decide.mpr hIff.symm
  have hRmod : R % 2 ^ (U - 1) = 0 := by
    rw [hUminus]
    dsimp [R]
    rw [Nat.mul_comm]
    exact Nat.mul_mod_right (2 ^ scaleY) (A % 2)
  have hsb : u.stickyBit = decide (R % 2 ^ (U - 1) ≠ 0) := by
    rw [hu_sticky, hRmod]
    simp
  have hpack := FAddV3.roundPack_normal f hf u rm (A * 2 ^ scaleY) U R q
    hV hRlt hq hexp hrb hsb hnoRound
  simpa [FAddV3.spec, FAddV3.specExp, FAddV3.specMant, hMag, hsign] using hpack

theorem FAddV3.close_normal_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode)
    (hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2) :
    let s := FAddV3.sortOperands f a b
    let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
    sumAbs.toNat ≠ 0 →
    sumAbs.getLsbD (f.mBits + 2) = false →
    sumAbs.getLsbD (f.mBits + 1) = false →
    FAddV3.closeOutputSubnormal f s.expY (FAddV3.closeLeadingZeros f sumAbs) = false →
    FAddV3.roundPack f rm (FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d) =
      FAddV3.spec f a b rm := by
  intro s sumAbs hnonzero hbit2 hbit1 hnotsub
  have hw : 2 ≤ f.eBits := hf.1
  let u := FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d
  let A := sumAbs.toNat
  let leadingZeros := FAddV3.closeLeadingZeros f sumAbs
  let scaleY := FAddV3.scaleActual f s.expY
  change FAddV3.roundPack f rm u = FAddV3.spec f a b rm
  have hA_lt : A < 2 ^ (f.mBits + 3) := by
    dsimp [A, sumAbs]
    exact FAddV3.closeSumAbsolute_lt f s.manX s.manY s.subtract s.d hle
  have hA_lt2 : A < 2 ^ (f.mBits + 2) := by
    have hnot : ¬ 2 ^ (f.mBits + 2) ≤ A := by
      intro hge
      have hb := (getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 2)
        (by simpa [A] using hA_lt)).mpr (by simpa [A] using hge)
      rw [hbit2] at hb
      cases hb
    omega
  have hA_lt1 : A < 2 ^ (f.mBits + 1) := by
    have hnot : ¬ 2 ^ (f.mBits + 1) ≤ A := by
      intro hge
      have hb := (getLsbD_eq_true_iff_two_pow_le sumAbs (f.mBits + 1)
        (by simpa [A] using hA_lt2)).mpr (by simpa [A] using hge)
      rw [hbit1] at hb
      cases hb
    omega
  have hApos : 0 < A := by omega
  have hlead : leadingZeros = f.mBits - Nat.log2 A := by
    dsimp [leadingZeros, A]
    exact FAddV3.closeLeadingZeros_eq f sumAbs (by simpa [A] using hA_lt1)
  have hYlo : f.eMin ≤ s.expY.toInt := by
    simpa [s] using FAddV3.sortOperands_expY_ge_eMin f hf a b ha hb
  have hYhi : s.expY.toInt ≤ f.eMax := by
    simpa [s] using FAddV3.sortOperands_expY_le_eMax f hf a b ha hb
  have hYeq : s.expY.toInt = (scaleY : Int) + f.eMin := by
    have h := FAddV3.expToInt_eq_scaleActual_add_eMin f s.expY hYlo
    simpa [scaleY] using h
  have hExpNorm : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt =
      s.expY.toInt - (leadingZeros : Int) := by
    simpa [FAddV3.closeExpNorm] using
      (FAddV3.close_expNorm_toInt f hf s.expY leadingZeros hYlo hYhi
        (FAddV3.closeLeadingZeros_le_mBits f sumAbs))
  have hnotsubI : f.eMin ≤ (FAddV3.closeExpNorm f s.expY leadingZeros).toInt := by
    have hb := hnotsub
    simp [FAddV3.closeOutputSubnormal] at hb
    omega
  have hscaleGe : leadingZeros ≤ scaleY := by
    have hEN := hExpNorm
    have hlt := hnotsubI
    have hInt : (leadingZeros : Int) ≤ (scaleY : Int) := by
      have hY' : s.expY.toInt = (scaleY : Int) + f.eMin := hYeq
      omega
    exact_mod_cast hInt
  let U := scaleY - leadingZeros
  let q := A * 2 ^ leadingZeros
  have hAlog := (Nat.log2_eq_iff (n := A) (k := Nat.log2 A) (by omega)).mp rfl
  rcases hAlog with ⟨hAlogLo, hAlogHi⟩
  have hkle : Nat.log2 A ≤ f.mBits := by
    have h := Nat.log2_lt (n := A) (k := f.mBits + 1) (by omega)
    exact Nat.lt_succ_iff.mp (h.mpr hA_lt1)
  have hqlo : 2 ^ f.mBits ≤ q := by
    dsimp [q]
    rw [hlead]
    have hpowm : 2 ^ f.mBits = 2 ^ Nat.log2 A * 2 ^ (f.mBits - Nat.log2 A) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpowm]
    exact Nat.mul_le_mul_right (2 ^ (f.mBits - Nat.log2 A)) hAlogLo
  have hqhi : q < 2 ^ (f.mBits + 1) := by
    dsimp [q]
    rw [hlead]
    have hpowm : 2 ^ (f.mBits + 1) =
        2 ^ (Nat.log2 A + 1) * 2 ^ (f.mBits - Nat.log2 A) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    calc
      A * 2 ^ (f.mBits - Nat.log2 A) <
          2 ^ (Nat.log2 A + 1) * 2 ^ (f.mBits - Nat.log2 A) :=
        Nat.mul_lt_mul_of_pos_right hAlogHi (Nat.two_pow_pos (f.mBits - Nat.log2 A))
      _ = 2 ^ (f.mBits + 1) := hpowm.symm
  have hzfalse : ((FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0) = false := by
    cases h : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat == 0 with
    | false => rfl
    | true =>
      have hz : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).toNat = 0 := by
        simpa using h
      have hzA : A = 0 := by simpa [A, sumAbs] using hz
      omega
  have hbit2Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 2) = false := by
    simpa [sumAbs] using hbit2
  have hbit1Raw : (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d).getLsbD (f.mBits + 1) = false := by
    simpa [sumAbs] using hbit1
  have hnotsubRaw : FAddV3.closeOutputSubnormal f s.expY
      (FAddV3.closeLeadingZeros f (FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d)) = false := by
    simpa [sumAbs] using hnotsub
  have hfields : u.sign =
        (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) ∧
      u.exp = BitVec.setWidth f.eBits (FAddV3.closeExpNorm f s.expY leadingZeros) ∧
      u.man = FAddV3.closeNormalMan f A leadingZeros ∧
      u.roundBit = false ∧ u.stickyBit = false := by
    dsimp only [u]
    unfold FAddV3.close
    simp only [hzfalse, hbit2Raw, hbit1Raw, hnotsubRaw]
    dsimp
    simp [sumAbs, leadingZeros, A]
  rcases hfields with ⟨hu_sign, hu_exp, hu_man, hu_round, hu_sticky⟩
  have hSignSpec : FAddV3.resultSign f a b rm =
      (s.signX != FAddV3.closeSumNegative f s.manX s.manY s.subtract s.d) := by
    have h := FAddV3.close_resultSign_eq f hf a b ha hb hle rm
    simpa [s, hzfalse] using h
  have hsign : FAddV3.resultSign f a b rm = u.sign := hSignSpec.trans hu_sign.symm
  have hMag : FAddV3.resultMagnitude f a b = A * 2 ^ scaleY := by
    have h := FAddV3.close_resultMagnitude_eq f hf a b ha hb hle
    simpa [s, sumAbs, A, scaleY] using h
  have hman : u.man.toNat = q - 2 ^ f.mBits := by
    rw [hu_man]
    dsimp [FAddV3.closeNormalMan]
    rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hqhi2 : A * 2 ^ leadingZeros < 2 * 2 ^ f.mBits := by
      have h := hqhi
      have hp : 2 ^ (f.mBits + 1) = 2 * 2 ^ f.mBits := by
        rw [Nat.pow_succ]
        ac_rfl
      rw [hp] at h
      simpa [q] using h
    have hinner : A * 2 ^ leadingZeros % 2 ^ f.mBits = q - 2 ^ f.mBits := by
      exact mod_eq_sub_of_half_le (A * 2 ^ leadingZeros) (2 ^ f.mBits)
        (by simpa [q] using hqlo) hqhi2
    rw [hinner]
    have hlt : q - 2 ^ f.mBits < 2 ^ f.mBits := by omega
    rw [Nat.mod_eq_of_lt hlt]
  have hq : q = 2 ^ f.mBits + u.man.toNat := by
    rw [hman]
    omega
  have hV : A * 2 ^ scaleY = q * 2 ^ U + 0 := by
    dsimp [q, U]
    rw [Nat.mul_assoc, ← Nat.pow_add]
    have hsum : leadingZeros + (scaleY - leadingZeros) = scaleY :=
      Nat.add_sub_of_le hscaleGe
    simp [hsum]
  have hRlt : 0 < 2 ^ U := Nat.two_pow_pos U
  have hnoRound : FAddV3.roundExp f (A * 2 ^ scaleY) u.sign rm ≤ 2 ^ f.eBits - 2 := by
    have h := hno
    have h' : FAddV3.roundExp f (FAddV3.resultMagnitude f a b)
        (FAddV3.resultSign f a b rm) rm ≤ 2 ^ f.eBits - 2 := by
      simpa [FAddV3.specExp] using h
    simpa [hMag, hsign] using h'
  have hExpNormU : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt =
      (U : Int) + f.eMin := by
    have hUcast : (U : Int) = (scaleY : Int) - (leadingZeros : Int) := by
      dsimp [U]
      exact Int.natCast_sub hscaleGe
    have hEN := hExpNorm
    omega
  have heMaxEq : f.eMax = (2 : Int) ^ (f.eBits - 1) - 1 := by
    simpa [Format.eMax] using bias_intCast f
  have heMinEq : f.eMin = 2 - (2 : Int) ^ (f.eBits - 1) := by
    unfold Format.eMin
    have hb := bias_intCast f
    omega
  have hENle : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt ≤ f.eMax := by
    rw [hExpNorm]
    have hlead0 : (0 : Int) ≤ (leadingZeros : Int) := Int.natCast_nonneg _
    omega
  have hENge : -((2 ^ (f.eBits - 1) : Nat) : Int) ≤
      (FAddV3.closeExpNorm f s.expY leadingZeros).toInt := by
    have hpowcast : ((2 ^ (f.eBits - 1) : Nat) : Int) = (2 : Int) ^ (f.eBits - 1) :=
      Int.natCast_pow 2 (f.eBits - 1)
    have hminGe : -((2 ^ (f.eBits - 1) : Nat) : Int) ≤ f.eMin := by
      rw [heMinEq, hpowcast]
      omega
    omega
  have hENlt : (FAddV3.closeExpNorm f s.expY leadingZeros).toInt <
      ((2 ^ (f.eBits - 1) : Nat) : Int) := by
    have hpowcast : ((2 ^ (f.eBits - 1) : Nat) : Int) = (2 : Int) ^ (f.eBits - 1) :=
      Int.natCast_pow 2 (f.eBits - 1)
    have hmaxlt : f.eMax < ((2 ^ (f.eBits - 1) : Nat) : Int) := by
      rw [heMaxEq, hpowcast]
      omega
    omega
  have hset : (BitVec.setWidth f.eBits
      (FAddV3.closeExpNorm f s.expY leadingZeros)).toInt =
      (FAddV3.closeExpNorm f s.expY leadingZeros).toInt := by
    apply toInt_setWidth_eq (x := FAddV3.closeExpNorm f s.expY leadingZeros)
    · omega
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
    · exact hENge
    · exact hENlt
  have hexp : u.exp.toInt = (U : Int) + f.eMin := by
    rw [hu_exp, hset]
    exact hExpNormU
  have hrb : u.roundBit = decide (2 ^ (U - 1) ≤ 0) := by
    rw [hu_round]
    have hpos : 0 < 2 ^ (U - 1) := Nat.two_pow_pos _
    have hnotle : ¬ 2 ^ (U - 1) ≤ 0 := by omega
    simp [hnotle]
  have hsb : u.stickyBit = decide (0 % 2 ^ (U - 1) ≠ 0) := by
    rw [hu_sticky]
    simp
  have hpack := FAddV3.roundPack_normal f hf u rm (A * 2 ^ scaleY) U 0 q
    hV hRlt hq hexp hrb hsb hnoRound
  simpa [FAddV3.spec, FAddV3.specExp, FAddV3.specMant, hMag, hsign] using hpack


/-- Close-path correctness: combines the zero, subnormal, both top-bit normal,
and leading-zero-normal branches. -/
theorem FAddV3.close_correct (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (hle : (FAddV3.sortOperands f a b).d ≤ 1) (rm : RoundingMode)
    (hno : FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2) :
    let s := FAddV3.sortOperands f a b
    FAddV3.roundPack f rm (FAddV3.close f rm s.signX s.subtract s.expY s.manX s.manY s.d) =
      FAddV3.spec f a b rm := by
  intro s
  let sumAbs := FAddV3.closeSumAbsolute f s.manX s.manY s.subtract s.d
  by_cases hzero : sumAbs.toNat = 0
  · exact FAddV3.close_zero_correct f hf a b ha hb hle rm
      (by simpa [sumAbs, s] using hzero)
  · by_cases hbit2 : sumAbs.getLsbD (f.mBits + 2) = true
    · exact FAddV3.close_top2_correct f hf a b ha hb hle rm hno
        (by simpa [sumAbs, s] using hbit2)
    · have hbit2f : sumAbs.getLsbD (f.mBits + 2) = false := by
        cases h : sumAbs.getLsbD (f.mBits + 2) <;> simp_all
      by_cases hbit1 : sumAbs.getLsbD (f.mBits + 1) = true
      · exact FAddV3.close_top1_correct f hf a b ha hb hle rm hno
          (by simpa [sumAbs, s] using hbit2f)
          (by simpa [sumAbs, s] using hbit1)
      · have hbit1f : sumAbs.getLsbD (f.mBits + 1) = false := by
          cases h : sumAbs.getLsbD (f.mBits + 1) <;> simp_all
        by_cases hsub : FAddV3.closeOutputSubnormal f s.expY
            (FAddV3.closeLeadingZeros f sumAbs) = true
        · exact FAddV3.close_subnormal_correct f hf a b ha hb hle rm
            (by simpa [sumAbs] using hzero)
            (by simpa [sumAbs, s] using hbit2f)
            (by simpa [sumAbs, s] using hbit1f)
            (by simpa [sumAbs] using hsub)
        · have hsubf : FAddV3.closeOutputSubnormal f s.expY
              (FAddV3.closeLeadingZeros f sumAbs) = false := by
            cases h : FAddV3.closeOutputSubnormal f s.expY
                (FAddV3.closeLeadingZeros f sumAbs) <;> simp_all
          exact FAddV3.close_normal_correct f hf a b ha hb hle rm hno
            (by simpa [sumAbs] using hzero)
            (by simpa [sumAbs, s] using hbit2f)
            (by simpa [sumAbs, s] using hbit1f)
            (by simpa [sumAbs] using hsubf)

theorem FAddV3_correct : FAddV3_correct_statement := by
  unfold FAddV3_correct_statement
  intro f hf a b rm tm ha hb hno
  let s := FAddV3.sortOperands f a b
  have hround : FAddV3.roundPack f rm (FAddV3.unrounded f rm a b) =
      FAddV3.spec f a b rm := by
    by_cases hfar : 2 ≤ s.d
    · have hfarRaw : 2 ≤ (FAddV3.sortOperands f a b).d := by simpa [s] using hfar
      have hfarC := FAddV3.far_correct f hf a b ha hb hfarRaw rm hno
      simpa [FAddV3.unrounded, s, hfarRaw] using hfarC
    · have hle : s.d ≤ 1 := by omega
      have hleRaw : (FAddV3.sortOperands f a b).d ≤ 1 := by simpa [s] using hle
      have hfarRaw : ¬ 2 ≤ (FAddV3.sortOperands f a b).d := by simpa [s] using hfar
      have hcloseC := FAddV3.close_correct f hf a b ha hb hleRaw rm hno
      simpa [FAddV3.unrounded, s, hfarRaw] using hcloseC
  change (FAddV3.roundPack f rm (FAddV3.unrounded f rm a b), Flags.zero) =
    (FAddV3.spec f a b rm, Flags.zero)
  rw [hround]

/-- A magnitude below the smallest normal significand has exponent field zero. -/
theorem FAddV3.specExp_eq_zero_of_lt (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (h : FAddV3.resultMagnitude f a b < 2 ^ f.mBits) :
    FAddV3.specExp f a b rm = 0 := by
  dsimp [FAddV3.specExp, FAddV3.roundExp]
  by_cases h0 : FAddV3.resultMagnitude f a b = 0
  · simp [h0]
  · simp [h0, h]


/-- The remainder in the specification equals the normalization remainder. -/
theorem FAddV3.specR_eq_of_state (f : Format) (a b : BitVec f.width)
    (u : FAddV3.Unrounded f) (U R q : Nat)
    (hV : FAddV3.resultMagnitude f a b = q * 2 ^ U + R)
    (hR : R < 2 ^ U)
    (hq : q = 2 ^ f.mBits + u.man.toNat) :
    FAddV3.specR f a b = R := by
  let V := FAddV3.resultMagnitude f a b
  have hVV : V = q * 2 ^ U + R := hV
  have hman_lt : u.man.toNat < 2 ^ f.mBits := u.man.isLt
  have hqlo : 2 ^ f.mBits ≤ q := by rw [hq]; omega
  have hVlo : 2 ^ f.mBits ≤ V := by
    have hpowU : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    have hqpow : 2 ^ f.mBits ≤ 2 ^ f.mBits * 2 ^ U := by
      simpa using Nat.mul_le_mul_left (2 ^ f.mBits) hpowU
    have hqpow2 : 2 ^ f.mBits * 2 ^ U ≤ q * 2 ^ U :=
      Nat.mul_le_mul_right (2 ^ U) hqlo
    rw [hVV]
    omega
  have hVlt : V < 2 ^ (f.mBits + U + 1) := by
    have hqhi : q < 2 ^ (f.mBits + 1) := by
      rw [hq]
      have hp : 2 ^ (f.mBits + 1) = 2 ^ f.mBits * 2 := by rw [Nat.pow_succ]
      omega
    have h1 : q * 2 ^ U + R < (q + 1) * 2 ^ U := by
      calc
        q * 2 ^ U + R < q * 2 ^ U + 2 ^ U :=
          Nat.add_lt_add_left hR (q * 2 ^ U)
        _ = (q + 1) * 2 ^ U := by rw [Nat.succ_mul]
    have h2 : (q + 1) * 2 ^ U ≤ 2 ^ (f.mBits + 1) * 2 ^ U :=
      Nat.mul_le_mul_right (2 ^ U) (by omega)
    have h3 : 2 ^ (f.mBits + 1) * 2 ^ U = 2 ^ (f.mBits + U + 1) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hVV]
    omega
  have hVne : V ≠ 0 := by omega
  have hlog : Nat.log2 V = f.mBits + U := by
    apply (Nat.log2_eq_iff hVne).2
    constructor
    · rw [hVV]
      have hpow : 2 ^ (f.mBits + U) = 2 ^ f.mBits * 2 ^ U := Nat.pow_add 2 f.mBits U
      rw [hpow]
      have h1 : 2 ^ f.mBits * 2 ^ U ≤ q * 2 ^ U :=
        Nat.mul_le_mul_right (2 ^ U) hqlo
      omega
    · exact hVlt
  have hspecU : FAddV3.specU f a b = U := by
    dsimp [FAddV3.specU]
    have hlog' : Nat.log2 (FAddV3.resultMagnitude f a b) = f.mBits + U := by
      simpa [V] using hlog
    rw [hlog']
    omega
  dsimp [FAddV3.specR]
  rw [hspecU]
  rw [hV, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR]

/-- A magnitude below the smallest normal significand has no discarded bits. -/
theorem FAddV3.specR_eq_zero_of_lt (f : Format) (a b : BitVec f.width)
    (h : FAddV3.resultMagnitude f a b < 2 ^ f.mBits) :
    FAddV3.specR f a b = 0 := by
  dsimp [FAddV3.specR]
  have hU0 : FAddV3.specU f a b = 0 := by
    dsimp [FAddV3.specU]
    by_cases h0 : FAddV3.resultMagnitude f a b = 0
    · simp [h0]
    · have hlog : Nat.log2 (FAddV3.resultMagnitude f a b) < f.mBits :=
        (Nat.log2_lt h0).mpr h
      omega
  rw [hU0, Nat.pow_zero, Nat.mod_one]

end Fpu
