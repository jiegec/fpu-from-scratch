import Fpu.FDiv.Spec.FDivMultiCycleV1Spec
import Fpu.FDiv.Proof.FDivV7Proof
import Fpu.FDiv.Proof.FDivMultiCycleProof

/-!
# Correctness of FDivMultiCycleV1

The arithmetic result is inherited from the proven FDivV7 SRT step; the
multi-cycle protocol proof is in `FDivMultiCycleV1.lean`.
-/

namespace Fpu



namespace FDivMultiCycleV1

/-- Protocol correctness for V1. -/
theorem protocol (f : Format) (_hf : f.Valid)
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
    omega
  · rfl

end FDivMultiCycleV1

namespace FDivMultiCycleV1

/-- `getLsbD` of a `BitVec.ofNat` is the corresponding quotient-word bit. -/
theorem getLsbD_ofNat_eq_qBit (w q i : Nat) (hi : i < w) :
    (BitVec.ofNat w q).getLsbD i = qBit q i := by
  rw [getLsbD_eq_decide_mod, BitVec.toNat_ofNat]
  unfold qBit
  have hle : i + 1 ≤ w := by omega
  rw [Nat.mod_mod_of_dvd q (Nat.pow_dvd_pow 2 hle)]

/-- Extraction of a quotient bit range matches `qBits`. -/
theorem extractLsb'_ofNat_eq_qBits (w q low len : Nat) (h : low + len ≤ w) :
    (BitVec.ofNat w q).extractLsb' low len
      = BitVec.ofNat len (qBits q low len) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  unfold qBits
  have hw : 2 ^ w = 2 ^ low * 2 ^ (w - low) := by
    rw [← Nat.pow_add, show low + (w - low) = w by omega]
  rw [hw, Nat.mod_mul_right_div_self]
  have hdiv : 2 ^ len ∣ 2 ^ (w - low) :=
    Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd (q / 2 ^ low) hdiv]
  rw [Nat.mod_mod_of_dvd (q / 2 ^ low) (Nat.dvd_refl _)]

/-- `getElem` form of the quotient-word bit lemma. -/
theorem getElem_ofNat_eq_qBit (w q i : Nat) (hi : i < w) :
    (BitVec.ofNat w q)[i] = qBit q i := by
  rw [← BitVec.getLsbD_eq_getElem hi]
  exact getLsbD_ofNat_eq_qBit w q i hi

/-- At standard precision, the bit-vector word state and the extended-word
state agree. -/

@[ext] theorem QuotientState.ext {f : Format}
    {s t : FDivMultiCycleV1.QuotientState f}
    (hmsb : s.msb = t.msb)
    (hman : s.step3Man = t.step3Man)
    (hrnd : s.oldRoundBit = t.oldRoundBit)
    (hstk : s.oldStickyBit = t.oldStickyBit) : s = t := by
  cases s
  cases t
  simp_all

theorem stateFromWord_eq_stateFromExtended (f : Format) (q : Nat) (rem : Bool)
    (_hq : q < 2 ^ (f.mBits + 3)) :
    stateFromWord f q rem = stateFromExtended f q (f.mBits + 2) rem := by
  have hmsb := getLsbD_ofNat_eq_qBit (f.mBits + 3) q (f.mBits + 2) (by omega)
  have hmsbE := getElem_ofNat_eq_qBit (f.mBits + 3) q (f.mBits + 2) (by omega)
  have hbit0 := getLsbD_ofNat_eq_qBit (f.mBits + 3) q 0 (by omega)
  have hbit0E := getElem_ofNat_eq_qBit (f.mBits + 3) q 0 (by omega)
  have hbit1 := getLsbD_ofNat_eq_qBit (f.mBits + 3) q 1 (by omega)
  have hbit1E := getElem_ofNat_eq_qBit (f.mBits + 3) q 1 (by omega)
  have hmanT := extractLsb'_ofNat_eq_qBits (f.mBits + 3) q 2 f.mBits (by omega)
  have hmanF := extractLsb'_ofNat_eq_qBits (f.mBits + 3) q 1 f.mBits (by omega)
  have hsticky : decide (q % 2 ^ 1 ≠ 0) = qBit q 0 := by
    unfold qBit
    apply decide_eq_decide.mpr
    omega
  have hbit0dec : qBit q 0 = decide (q % 2 = 1) := by
    unfold qBit
    apply decide_eq_decide.mpr
    have hlt : q % 2 < 2 := Nat.mod_lt q (by omega)
    omega
  have hs1 : f.mBits + 2 - f.mBits = 2 := by omega
  have hs2 : f.mBits + 2 - f.mBits - 1 = 1 := by omega
  have hs3 : f.mBits + 2 - f.mBits - 2 = 0 := by omega
  apply QuotientState.ext
  · change (BitVec.ofNat (f.mBits + 3) q).getLsbD (f.mBits + 2)
      = qBit q (f.mBits + 2)
    exact hmsb
  · simp only [stateFromWord, stateFromExtended]
    by_cases hm : (BitVec.ofNat (f.mBits + 3) q).getLsbD (f.mBits + 2) = true
    · have hqbit : qBit q (f.mBits + 2) = true := by rw [← hmsb]; exact hm
      simp [hqbit, hmsbE, hmanT, hs1]
    · have hmf : (BitVec.ofNat (f.mBits + 3) q).getLsbD (f.mBits + 2) = false := by
        cases h : (BitVec.ofNat (f.mBits + 3) q).getLsbD (f.mBits + 2) <;> simp_all
      have hqbit : qBit q (f.mBits + 2) = false := by rw [← hmsb]; exact hmf
      simp [hqbit, hmsbE, hmanF]
  · simp only [stateFromWord, stateFromExtended]
    by_cases hm : (BitVec.ofNat (f.mBits + 3) q).getLsbD (f.mBits + 2) = true
    · have hqbit : qBit q (f.mBits + 2) = true := by rw [← hmsb]; exact hm
      simp [hqbit, hmsbE, hbit1E]
    · have hmf : (BitVec.ofNat (f.mBits + 3) q).getLsbD (f.mBits + 2) = false := by
        cases h : (BitVec.ofNat (f.mBits + 3) q).getLsbD (f.mBits + 2) <;> simp_all
      have hqbit : qBit q (f.mBits + 2) = false := by rw [← hmsb]; exact hmf
      simp [hqbit, hmsbE, hbit0E]
  · simp only [stateFromWord, stateFromExtended]
    by_cases hm : (BitVec.ofNat (f.mBits + 3) q).getLsbD (f.mBits + 2) = true
    · have hqbit : qBit q (f.mBits + 2) = true := by rw [← hmsb]; exact hm
      simp [hqbit, hmsbE, hbit0E, hbit0dec]
    · have hmf : (BitVec.ofNat (f.mBits + 3) q).getLsbD (f.mBits + 2) = false := by
        cases h : (BitVec.ofNat (f.mBits + 3) q).getLsbD (f.mBits + 2) <;> simp_all
      have hqbit : qBit q (f.mBits + 2) = false := by rw [← hmsb]; exact hmf
      simp [hqbit, hmsbE, Nat.mod_one]

theorem stateFromWord_fields_eq_v6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b) :
    let q := FDivV3.quotient f a b
    let rem := decide (FDivV3.manActual f a * 2 ^ (f.mBits + 2)
      % FDivV3.manActual f b ≠ 0)
    let s := stateFromWord f q rem
    s.msb = FDivV6.msb f a b
      ∧ s.step3Man = FDivV6.step3Man f a b
      ∧ s.oldRoundBit = FDivV6.oldRoundBit f a b
      ∧ s.oldStickyBit = FDivV6.oldStickyBit f a b := by
  intro q rem s
  have hword := FDivV6.word_eq_quotient f hf a b ha hb
  have hrem := (FDivV6.step2_eq f hf a b ha hb).2
  have hmsb_eq :
      (BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b)).getLsbD
        (f.mBits + 2) = FDivV6.msb f a b := by
    unfold FDivV6.msb
    rw [hword]
  dsimp only [q, rem, s, FDivMultiCycleV1.stateFromWord]
  unfold FDivV6.msb FDivV6.step3Man FDivV6.oldRoundBit FDivV6.oldStickyBit
  rw [hword, ← hmsb_eq, hrem]
  simp

/-- Generic finalization from a quotient state equals FDivV6 whenever its four
normalization fields equal the FDivV6 fields. -/
theorem finalize_eq_v6_of_fields (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) (s : FDivMultiCycleV1.QuotientState f)
    (hmsb : s.msb = FDivV6.msb f a b)
    (hman : s.step3Man = FDivV6.step3Man f a b)
    (hrnd : s.oldRoundBit = FDivV6.oldRoundBit f a b)
    (hstk : s.oldStickyBit = FDivV6.oldStickyBit f a b) :
    FDivMultiCycleV1.finalize f a b rm tm s = FDivV6 f a b rm tm := by
  let s6 : FDivMultiCycleV1.QuotientState f :=
    { msb := FDivV6.msb f a b
      step3Man := FDivV6.step3Man f a b
      oldRoundBit := FDivV6.oldRoundBit f a b
      oldStickyBit := FDivV6.oldStickyBit f a b }
  have hs : s = s6 := by
    cases s
    simp_all [s6]
  rw [hs]
  rfl

/-- Finalization from the standard restoring quotient word equals FDivV6. -/
theorem finalize_stateFromWord_eq_v6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (tm : TininessMode) :
    let q := FDivV3.quotient f a b
    let rem := decide (FDivV3.manActual f a * 2 ^ (f.mBits + 2)
      % FDivV3.manActual f b ≠ 0)
    FDivMultiCycleV1.finalize f a b rm tm (stateFromWord f q rem)
      = FDivV6 f a b rm tm := by
  intro q rem
  have h := stateFromWord_fields_eq_v6 f hf a b ha hb
  apply finalize_eq_v6_of_fields f a b rm tm
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2



/-- For non-finite inputs the selector ignores its finite fallback and the
flags are governed only by the input classifications. -/
theorem finalize_eq_v6_not_finite (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) (s : FDivMultiCycleV1.QuotientState f)
    (hfin : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = false) :
    FDivMultiCycleV1.finalize f a b rm tm s = FDivV6 f a b rm tm := by
  unfold FDivMultiCycleV1.finalize FDivV6
  have hsel :
      FDivV4.select f a b rm (FDivMultiCycleV1.finiteResult f a b rm s)
        = FDivV4.select f a b rm (FDivV6.finiteResult f a b rm) := by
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
                have hfin' : (f.isFiniteNonzeroB a && f.isFiniteNonzeroB b) = true := by
                  simp [Format.isFiniteNonzeroB, hzaf, hiaf, hnaf, hzbf, hibf, hnbf]
                rw [hfin'] at hfin
                cases hfin
  have hflags :
      FDivMultiCycleV1.flags f a b rm tm s = FDivV6.flags f a b rm tm := by
    unfold FDivMultiCycleV1.flags FDivV6.flags
    simp [hfin]
  rw [hsel, hflags]

/-- On finite nonzero inputs V1's SRT word and remainder state are exactly the
proven restoring quotient state. -/
theorem compute_eq_v6_finite (f : Format) (hf : f.Valid)
    (a b : BitVec f.width)
    (ha : f.isFiniteNonzero a) (hb : f.isFiniteNonzero b)
    (rm : RoundingMode) (tm : TininessMode) :
    FDivMultiCycleV1.compute f a b rm tm = FDivV6 f a b rm tm := by
  unfold FDivMultiCycleV1.compute FDivMultiCycleV1.quotientState
    FDivMultiCycleV1.srtWord FDivMultiCycleV1.srtRemainderNonZero
  have h1 := (FDivV7.hwComputed f hf a b ha hb).1
  have h2 := (FDivV7.hwComputed f hf a b ha hb).2
  rw [h1, h2]
  exact finalize_stateFromWord_eq_v6 f hf a b ha hb rm tm

/-- V1's arithmetic result equals FDivV6 on all inputs. -/
theorem compute_eq_v6 (f : Format) (hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode) :
    FDivMultiCycleV1.compute f a b rm tm = FDivV6 f a b rm tm := by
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
    unfold FDivMultiCycleV1.compute
    exact finalize_eq_v6_not_finite f a b rm tm
      (FDivMultiCycleV1.quotientState f a b) hfinFalse

end FDivMultiCycleV1

theorem FDivMultiCycleV1_correct : FDivMultiCycleV1_correct_statement := by
  unfold FDivMultiCycleV1_correct_statement
  intro f hf a b rm tm
  unfold FDivMultiCycleV1 FDivMultiCycleV1.spec
  rw [FDivMultiCycleV1.compute_eq_v6 f hf a b rm tm]
  exact FDivV6_correct f hf a b rm tm

namespace FDivMultiCycleV1

theorem decide_or_eq (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∨ q) = (decide p || decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem qBit_eq_decide_qBits (q i : Nat) :
    qBit q i = decide (qBits q i 1 = 1) := by
  unfold qBit qBits
  change decide (2 ^ i ≤ q % 2 ^ (i + 1)) = decide (q / 2 ^ i % 2 = 1)
  have hkpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hdiv : q % 2 ^ (i + 1) / 2 ^ i = q / 2 ^ i % 2 := by
    rw [hpow, Nat.mod_mul_right_div_self]
  have hxlt : q % 2 ^ (i + 1) < 2 * 2 ^ i := by
    have hlt := Nat.mod_lt q (Nat.two_pow_pos (i + 1))
    rw [hpow] at hlt
    omega
  apply decide_eq_decide.mpr
  have hsmall : (q % 2 ^ (i + 1)) / 2 ^ i < 2 := by
    apply Nat.div_lt_of_lt_mul
    simpa [Nat.mul_comm] using hxlt
  have hdm := Nat.div_add_mod (q % 2 ^ (i + 1)) (2 ^ i)
  have hmodlt := Nat.mod_lt (q % 2 ^ (i + 1)) hkpos
  constructor
  · intro hge
    have hne0 : (q % 2 ^ (i + 1)) / 2 ^ i ≠ 0 := by
      intro hz
      rw [hz] at hdm
      simp at hdm
      omega
    omega
  · intro hdiv1
    have hd' : (q % 2 ^ (i + 1)) / 2 ^ i = 1 := by
      rw [hdiv]; exact hdiv1
    rw [hd'] at hdm
    simp at hdm
    omega

theorem qBits_mul_pow_add (a b d i len : Nat) (hb : b < 2 ^ d) :
    qBits (a * 2 ^ d + b) (i + d) len = qBits a i len := by
  unfold qBits
  have hdiv : (a * 2 ^ d + b) / 2 ^ (i + d) = a / 2 ^ i := by
    have hpow : 2 ^ (i + d) = 2 ^ d * 2 ^ i := by
      rw [Nat.pow_add, Nat.mul_comm]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have h1 : (a * 2 ^ d + b) / 2 ^ d = a := by
      rw [Nat.add_comm]
      rw [Nat.add_mul_div_right b a (Nat.two_pow_pos d)]
      rw [Nat.div_eq_of_lt hb]
      simp
    rw [h1]
  rw [hdiv]

theorem qBit_mul_pow_add (a b d i : Nat) (hb : b < 2 ^ d) :
    qBit (a * 2 ^ d + b) (i + d) = qBit a i := by
  rw [qBit_eq_decide_qBits, qBit_eq_decide_qBits]
  rw [qBits_mul_pow_add a b d i 1 hb]

theorem mod_mul_pow_add_succ (a b d : Nat) (hb : b < 2 ^ d) :
    (a * 2 ^ d + b) % 2 ^ (d + 1) = (a % 2) * 2 ^ d + b := by
  have ha := Nat.div_add_mod a 2
  have hrepr : a * 2 ^ d + b
      = ((a / 2) * 2 ^ (d + 1)) + ((a % 2) * 2 ^ d + b) := by
    calc
      a * 2 ^ d + b
          = (2 * (a / 2) + a % 2) * 2 ^ d + b := by rw [ha]
      _ = (2 * (a / 2)) * 2 ^ d + (a % 2) * 2 ^ d + b := by
            rw [Nat.add_mul]
      _ = (a / 2) * (2 ^ d * 2) + ((a % 2) * 2 ^ d + b) := by
            ac_rfl
      _ = (a / 2) * 2 ^ (d + 1) + ((a % 2) * 2 ^ d + b) := by
            rw [Nat.pow_succ]
  have hmod2 : a % 2 ≤ 1 := by
    have := Nat.mod_lt a (by omega : 0 < 2)
    omega
  have hlt : (a % 2) * 2 ^ d + b < 2 ^ (d + 1) := by
    have h1 : (a % 2) * 2 ^ d ≤ 2 ^ d := by
      simpa using Nat.mul_le_mul_right (2 ^ d) hmod2
    have h2 : (a % 2) * 2 ^ d + b < 2 ^ d + 2 ^ d := by omega
    calc
      (a % 2) * 2 ^ d + b < 2 ^ d + 2 ^ d := h2
      _ = 2 ^ (d + 1) := by
        rw [Nat.pow_succ]
        omega
  rw [hrepr, Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hlt

theorem mod_mul_pow_add (a b d : Nat) (hb : b < 2 ^ d) :
    (a * 2 ^ d + b) % 2 ^ d = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem mul_pow_add_ne_zero (a b d : Nat) (_hb : b < 2 ^ d) :
    a * 2 ^ d + b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · by_cases hb0 : b = 0
      · exfalso
        apply h
        simp [ha, hb0]
      · exact Or.inr hb0
    · exact Or.inl ha
  · intro h
    rcases h with ha | hb0
    · have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      have hapos : 0 < a := Nat.pos_of_ne_zero ha
      have : 0 < a * 2 ^ d := Nat.mul_pos hapos hpos
      omega
    · have : 0 < b := Nat.pos_of_ne_zero hb0
      omega

theorem stateFromExtended_shift (f : Format) (q0 h r0 R d B : Nat)
    (hB : 0 < B) (hh : h < 2 ^ d)
    (hdecomp : r0 * 2 ^ d = h * B + R) :
    stateFromExtended f (q0 * 2 ^ d + h) (f.mBits + 2 + d)
        (decide (R ≠ 0))
      = stateFromExtended f q0 (f.mBits + 2) (decide (r0 ≠ 0)) := by
  have hzero : (h ≠ 0 ∨ R ≠ 0) ↔ r0 ≠ 0 := by
    constructor
    · intro hhr hr0
      have hz : h * B + R = 0 := by
        rw [← hdecomp, hr0]
        simp
      rcases hhr with hh0 | hR0
      · have : 0 < h * B := Nat.mul_pos (Nat.pos_of_ne_zero hh0) hB
        omega
      · have : 0 < R := Nat.pos_of_ne_zero hR0
        omega
    · intro hr
      by_cases hh0 : h = 0
      · by_cases hR0 : R = 0
        · exfalso
          apply hr
          have hz : r0 * 2 ^ d = 0 := by rw [hdecomp, hh0, hR0]; simp
          have hpos : 0 < r0 * 2 ^ d :=
            Nat.mul_pos (Nat.pos_of_ne_zero hr) (Nat.two_pow_pos d)
          omega
        · exact Or.inr hR0
      · exact Or.inl hh0
  apply QuotientState.ext
  · change qBit (q0 * 2 ^ d + h) (f.mBits + 2 + d)
      = qBit q0 (f.mBits + 2)
    rw [show f.mBits + 2 + d = (f.mBits + 2) + d by omega]
    rw [qBit_mul_pow_add q0 h d (f.mBits + 2) hh]
  · simp only [stateFromExtended]
    have hbit : qBit (q0 * 2 ^ d + h) (f.mBits + 2 + d)
        = qBit q0 (f.mBits + 2) := by
      rw [show f.mBits + 2 + d = (f.mBits + 2) + d by omega]
      rw [qBit_mul_pow_add q0 h d (f.mBits + 2) hh]
    rw [hbit]
    by_cases hm : qBit q0 (f.mBits + 2) = true
    · simp [hm]
      rw [show f.mBits + 2 + d - f.mBits = 2 + d by omega]
      rw [qBits_mul_pow_add q0 h d 2 f.mBits hh]
    · have hmf : qBit q0 (f.mBits + 2) = false := by
        cases h : qBit q0 (f.mBits + 2) <;> simp_all
      simp [hmf]
      rw [show f.mBits + 2 + d - f.mBits - 1 = 1 + d by omega]
      rw [qBits_mul_pow_add q0 h d 1 f.mBits hh]
  · simp only [stateFromExtended]
    have hbit : qBit (q0 * 2 ^ d + h) (f.mBits + 2 + d)
        = qBit q0 (f.mBits + 2) := by
      rw [show f.mBits + 2 + d = (f.mBits + 2) + d by omega]
      rw [qBit_mul_pow_add q0 h d (f.mBits + 2) hh]
    rw [hbit]
    by_cases hm : qBit q0 (f.mBits + 2) = true
    · simp [hm]
      rw [show f.mBits + 2 + d - f.mBits - 1 = 1 + d by omega]
      rw [qBit_mul_pow_add q0 h d 1 hh]
    · have hmf : qBit q0 (f.mBits + 2) = false := by
        cases h : qBit q0 (f.mBits + 2) <;> simp_all
      simp [hmf]
      rw [show f.mBits + 2 + d - f.mBits - 2 = d by omega]
      simpa using qBit_mul_pow_add q0 h d 0 hh
  · simp only [stateFromExtended]
    have hbit : qBit (q0 * 2 ^ d + h) (f.mBits + 2 + d)
        = qBit q0 (f.mBits + 2) := by
      rw [show f.mBits + 2 + d = (f.mBits + 2) + d by omega]
      rw [qBit_mul_pow_add q0 h d (f.mBits + 2) hh]
    rw [hbit]
    by_cases hm : qBit q0 (f.mBits + 2) = true
    · simp [hm]
      rw [show f.mBits + 2 + d - f.mBits - 1 = d + 1 by omega]
      have hmod := mod_mul_pow_add_succ q0 h d hh
      have hne := mul_pow_add_ne_zero (q0 % 2) h d hh
      rw [hmod]
      change (decide (((q0 % 2) * 2 ^ d + h) ≠ 0) || decide (R ≠ 0))
        = (decide (q0 % 2 = 1) || decide (r0 ≠ 0))
      have hleft : decide (((q0 % 2) * 2 ^ d + h) ≠ 0)
          = (decide (q0 % 2 = 1) || decide (h ≠ 0)) := by
        have hq2 : q0 % 2 ≠ 0 ↔ q0 % 2 = 1 := by
          have hlt := Nat.mod_lt q0 (by omega : 0 < 2)
          omega
        have hbool : (((q0 % 2) * 2 ^ d + h) ≠ 0)
            ↔ (q0 % 2 = 1 ∨ h ≠ 0) := by
          constructor
          · intro h
            rcases hne.mp h with hq | hh0
            · exact Or.inl (hq2.mp hq)
            · exact Or.inr hh0
          · intro h
            apply hne.mpr
            rcases h with hq | hh0
            · exact Or.inl (hq2.mpr hq)
            · exact Or.inr hh0
        calc
          decide (((q0 % 2) * 2 ^ d + h) ≠ 0)
              = decide (q0 % 2 = 1 ∨ h ≠ 0) := by
                apply decide_eq_decide.mpr
                exact hbool
          _ = (decide (q0 % 2 = 1) || decide (h ≠ 0)) :=
                decide_or_eq (q0 % 2 = 1) (h ≠ 0)
      rw [hleft, Bool.or_assoc]
      have hmid : (decide (h ≠ 0) || decide (R ≠ 0))
          = decide (r0 ≠ 0) := by
        calc
          (decide (h ≠ 0) || decide (R ≠ 0))
              = decide (h ≠ 0 ∨ R ≠ 0) :=
                (decide_or_eq (h ≠ 0) (R ≠ 0)).symm
          _ = decide (r0 ≠ 0) := by
                apply decide_eq_decide.mpr
                exact hzero
      rw [hmid]
    · have hmf : qBit q0 (f.mBits + 2) = false := by
        cases h : qBit q0 (f.mBits + 2) <;> simp_all
      simp [hmf]
      rw [show f.mBits + 2 + d - f.mBits - 2 = d by omega]
      have hmod := mod_mul_pow_add q0 h d hh
      rw [hmod]
      change (!decide (h = 0) || !decide (R = 0)) = (!decide (q0 % 1 = 0) || !decide (r0 = 0))
      have hq1 : q0 % 1 = 0 := Nat.mod_one q0
      simp only [hq1, decide_true, Bool.not_true, Bool.false_or]
      rw [← decide_not, ← decide_not, ← decide_not]
      have hmid : (decide (h ≠ 0) || decide (R ≠ 0))
          = decide (r0 ≠ 0) := by
        calc
          (decide (h ≠ 0) || decide (R ≠ 0))
              = decide (h ≠ 0 ∨ R ≠ 0) :=
                (decide_or_eq (h ≠ 0) (R ≠ 0)).symm
          _ = decide (r0 ≠ 0) := by
                apply decide_eq_decide.mpr
                exact hzero
      rw [hmid]


end FDivMultiCycleV1



end Fpu
