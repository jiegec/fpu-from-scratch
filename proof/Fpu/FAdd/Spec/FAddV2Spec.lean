import Fpu.Format
import Fpu.FAdd.Spec.FAddV1Spec
import Fpu.FAdd.Impl.FAddV2

/-!
# FAddV2 specification

The exact-sum rounding specification for FAddV2: positive normal operands and
normal, non-overflowing results, with five rounding modes.
-/

namespace Fpu

/-- Leading-bit position of the exact sum, relative to the smallest
subnormal quantum. -/
def FAddV2.specUXY (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) : Nat :=
  Nat.log2 (FAddV1.exactSumXY f ex ey mx my) - f.mBits

/-- Truncated significand and remainder at position `specUXY`. -/
def FAddV2.specQXY (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) : Nat :=
  FAddV1.exactSumXY f ex ey mx my / 2 ^ FAddV2.specUXY f ex ey mx my

def FAddV2.specRXY (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) : Nat :=
  FAddV1.exactSumXY f ex ey mx my % 2 ^ FAddV2.specUXY f ex ey mx my

/-- The rounding decision for positive operands, written directly in terms
of the exact remainder instead of the hardware's guard/sticky representation. -/
def FAddV2.roundIncrementBool (rm : RoundingMode) (q r u : Nat) : Bool :=
  let half := 2 ^ (u - 1)
  match rm with
  | .RNE => decide (half < r ∨ (r = half ∧ q % 2 = 1))
  | .RNA => decide (half ≤ r)
  | .RUP => decide (0 < r)
  | .RTZ => false
  | .RDN => false

/-- The rounding increment as an integer 0 or 1. -/
def FAddV2.roundIncrement (rm : RoundingMode) (q r u : Nat) : Nat :=
  if FAddV2.roundIncrementBool rm q r u then 1 else 0

/-- The rounded significand, normalized back to `mBits + 1` bits. -/
def FAddV2.specMantXY (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) (rm : RoundingMode) : Nat :=
  let q := FAddV2.specQXY f ex ey mx my
  let r := FAddV2.specRXY f ex ey mx my
  let u := FAddV2.specUXY f ex ey mx my
  let q' := q + FAddV2.roundIncrement rm q r u
  if q' = 2 ^ (f.mBits + 1) then 0 else q' - 2 ^ f.mBits

/-- The biased exponent field of the rounded result. -/
def FAddV2.specExpXY (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) (rm : RoundingMode) : Nat :=
  let q := FAddV2.specQXY f ex ey mx my
  let r := FAddV2.specRXY f ex ey mx my
  let u := FAddV2.specUXY f ex ey mx my
  let q' := q + FAddV2.roundIncrement rm q r u
  u + 1 + (if q' = 2 ^ (f.mBits + 1) then 1 else 0)

/-- The mathematical specification on the unpacked fields. -/
def FAddV2.specXY (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) (rm : RoundingMode) : BitVec f.width :=
  f.pack (BitVec.ofNat 1 0)
    (BitVec.ofNat f.eBits (FAddV2.specExpXY f ex ey mx my rm))
    (BitVec.ofNat f.mBits (FAddV2.specMantXY f ex ey mx my rm))

/-- Specification on raw input encodings. -/
def FAddV2.specExp (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Nat :=
  FAddV2.specExpXY f (f.expField a) (f.expField b)
    (f.manField a) (f.manField b) rm

def FAddV2.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FAddV2.specXY f (f.expField a) (f.expField b)
    (f.manField a) (f.manField b) rm


theorem FAddV2.specExpXY_swap (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) (rm : RoundingMode) :
    FAddV2.specExpXY f ex ey mx my rm = FAddV2.specExpXY f ey ex my mx rm := by
  have hV : FAddV1.exactSumXY f ey ex my mx =
      FAddV1.exactSumXY f ex ey mx my := (exactSumXY_swap f ex ey mx my).symm
  unfold FAddV2.specExpXY FAddV2.specQXY FAddV2.specRXY FAddV2.specUXY
  rw [hV]

theorem FAddV2.specMantXY_swap (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) (rm : RoundingMode) :
    FAddV2.specMantXY f ex ey mx my rm = FAddV2.specMantXY f ey ex my mx rm := by
  have hV : FAddV1.exactSumXY f ey ex my mx =
      FAddV1.exactSumXY f ex ey mx my := (exactSumXY_swap f ex ey mx my).symm
  unfold FAddV2.specMantXY FAddV2.specQXY FAddV2.specRXY FAddV2.specUXY
  rw [hV]

theorem FAddV2.specXY_swap (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) (rm : RoundingMode) :
    FAddV2.specXY f ex ey mx my rm = FAddV2.specXY f ey ex my mx rm := by
  unfold FAddV2.specXY
  have hE : FAddV2.specExpXY f ey ex my mx rm =
      FAddV2.specExpXY f ex ey mx my rm :=
    (FAddV2.specExpXY_swap f ex ey mx my rm).symm
  have hM : FAddV2.specMantXY f ey ex my mx rm =
      FAddV2.specMantXY f ex ey mx my rm :=
    (FAddV2.specMantXY_swap f ex ey mx my rm).symm
  rw [hE, hM]

/-- The correctness statement of FAddV2, separated from its proof. -/
def FAddV2_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    f.isPosNormal a →
    f.isPosNormal b →
    FAddV2.specExp f a b rm ≤ 2 ^ f.eBits - 2 →
    FAddV2 f a b rm tm = (FAddV2.spec f a b rm, Flags.zero)

end Fpu
