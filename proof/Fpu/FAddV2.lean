import Fpu.FAddV1
import Fpu.BasicLemmas

/-!
# FAddV2 algorithm model

FAddV2 adds five rounding modes to FAddV1.  Its documented domain is still
positive normal operands with normal results; it does not implement exception
flags and it does not handle overflow.

The bit-level model follows `fpu/src/fpu/FAddV2.scala` and
`Common.roundingLogic`.
-/

namespace Fpu

/-- The first discarded bit of Y's significand after an unsigned right shift
by `d`.  For `d = 0` there are no discarded bits, so the result is false. -/
def FAddV2.roundBitOf (f : Format) (my : BitVec f.mBits)
    (d : BitVec f.eBits) : Bool :=
  let y := (f.manWithOne my).toNat
  let dn := d.toNat
  if dn = 0 then false else (y / 2 ^ (dn - 1)) % 2 = 1

/-- The OR of Y's significand bits strictly below the first discarded bit.
For `d = 0` or `d = 1` this is false. -/
def FAddV2.stickyBitOf (f : Format) (my : BitVec f.mBits)
    (d : BitVec f.eBits) : Bool :=
  let y := (f.manWithOne my).toNat
  let k := min (f.mBits + 1) (d.toNat - 1)
  decide (y % 2 ^ k ≠ 0)

/-- Bit-accurate transcription of `Common.roundingLogic`.

`sign` is true for a negative result.  `roundBit` is the first discarded bit,
`stickyBit` is the OR of the remaining discarded bits, and `lsb` is the least
significant bit of the truncated mantissa. -/
def FAddV2.roundingLogic (rm : RoundingMode) (sign : Bool)
    (roundBit stickyBit lsb : Bool) : Bool :=
  match rm with
  | .RDN => if sign then (roundBit || stickyBit) else false
  | .RUP => if sign then false else (roundBit || stickyBit)
  | .RTZ => false
  | .RNA => if roundBit then true else false
  | .RNE =>
      if !roundBit then false
      else if (roundBit && !stickyBit) then lsb else true

/-- The post-alignment part of FAddV2: normalization, rounding, and packing.
`sign` is the sign bit passed to `roundingLogic` (A's sign in the RTL). -/
def FAddV2.finish (f : Format) (sign : Bool) (expX expY : BitVec f.eBits)
    (manX manY : BitVec f.mBits) (rm : RoundingMode) : BitVec f.width :=
  let rightShift := f.expActual expX - f.expActual expY
  let sum := FAddV1.align f expX expY manX manY
  let carry := sum.getLsbD (f.mBits + 1)
  let resMan := FAddV1.resManOf f sum
  let alignRound := FAddV2.roundBitOf f manY rightShift
  let alignSticky := FAddV2.stickyBitOf f manY rightShift
  let roundBit := if carry then sum.getLsbD 0 else alignRound
  let stickyBit :=
    if carry then (alignSticky || alignRound) else alignSticky
  let increment := FAddV2.roundingLogic rm sign
    roundBit stickyBit (resMan.getLsbD 0)
  let resManAfterPlus :=
    BitVec.zeroExtend (f.mBits + 1) resMan
      + BitVec.ofNat (f.mBits + 1) (if increment then 1 else 0)
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  let expAdj :=
    if carry || carryAfterPlus then
      f.expActual expX + BitVec.ofNat f.eBits 1
    else f.expActual expX
  let resExp := expAdj + BitVec.ofNat f.eBits f.bias
  f.pack (BitVec.ofNat 1 0) resExp resManFinal

/-- Bit-accurate model of FAddV2. -/
def FAddV2 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (_tm : TininessMode) : BitVec f.width × Flags :=
  let signA := f.signField a
  let expA := f.expField a
  let expB := f.expField b
  let manA := f.manField a
  let manB := f.manField b

  let swap := expA < expB
  let expX := if swap then expB else expA
  let manX := if swap then manB else manA
  let expY := if swap then expA else expB
  let manY := if swap then manA else manB

  (FAddV2.finish f (signA.getLsbD 0) expX expY manX manY rm, Flags.zero)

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

end Fpu

namespace Fpu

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

end Fpu
