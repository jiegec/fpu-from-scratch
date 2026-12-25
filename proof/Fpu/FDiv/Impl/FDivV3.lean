import Fpu.FDiv.Impl.FDivV2

/-!
# FDivV3 algorithm model

This models `fpu/src/fpu/FDivV3.scala`, which extends FDivV2 to subnormal
operands and normal, subnormal, or zero results.  Finite nonzero operands of
either sign are supported; overflow is outside the supported domain and the
exception flags are clear.

Subnormal operands are normalized by shifting the mantissa left and lowering
the unbiased exponent.  After restoring division, a quotient below the normal
range is aligned to the subnormal quantum; the shifted-out bits become new
round/sticky bits, and rounding can promote a subnormal result to the smallest
normal value.

The restoring-division loop and quotient-word extraction are shared with
FDivV2.  Exponents are represented as mathematical integers: under the
`formatFits` side condition of the correctness theorem, the intermediate
Chisel `SInt(eBits+1)`/`SInt(eBits+2)` values fit exactly and this model is a
bit-accurate transcription of the RTL.
-/

namespace Fpu

/-- Whether the raw encoding is a nonzero subnormal. -/
def FDivV3.isSubnormalField (f : Format) (x : BitVec f.width) : Bool :=
  decide ((f.expField x).toNat = 0)
    && decide ((f.manField x).toNat ≠ 0)

/-- Left shift used to normalize a subnormal mantissa so that its highest set
bit reaches bit `mBits`. -/
def FDivV3.subnormalShift (f : Format) (man : BitVec f.mBits) : Nat :=
  if man.toNat = 0 then 0 else f.mBits - Nat.log2 man.toNat

/-- The normalized `(mBits + 1)`-bit significand as a natural number:
`man << shift` for subnormals, and `2^mBits + man` for normals. -/
def FDivV3.manActual (f : Format) (x : BitVec f.width) : Nat :=
  let man := f.manField x
  if FDivV3.isSubnormalField f x then
    man.toNat * 2 ^ FDivV3.subnormalShift f man
  else
    2 ^ f.mBits + man.toNat

/-- The unbiased exponent as a mathematical integer. -/
def FDivV3.expActual (f : Format) (x : BitVec f.width) : Int :=
  let man := f.manField x
  if FDivV3.isSubnormalField f x then
    (f.eMin : Int) - (FDivV3.subnormalShift f man : Int)
  else
    ((f.expField x).toNat : Int) - (f.bias : Int)

/-- Operand sign as a Boolean (`true` is negative). -/
def FDivV3.signOf (f : Format) (x : BitVec f.width) : Bool :=
  (f.signField x).getLsbD 0

/-- Result sign: XOR of the operand signs. -/
def FDivV3.resSignOf (f : Format) (a b : BitVec f.width) : Bool :=
  FDivV3.signOf f a != FDivV3.signOf f b

/-- The `(mBits + 3)`-bit quotient word `q0..q(mBits+2)`:
`floor (A * 2^(mBits+2) / B)`. -/
def FDivV3.quotient (f : Format) (a b : BitVec f.width) : Nat :=
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let first := if B ≤ A then (A - B, true) else (A, false)
  (FDivV1.divLoop B (f.mBits + 2) first.1
    (if first.2 then 1 else 0)).2

/-- The high quotient bit `q0`. -/
def FDivV3.msb (f : Format) (a b : BitVec f.width) : Bool :=
  (BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b)).getLsbD (f.mBits + 2)

/-- The truncated normalized mantissa field after step 3. -/
def FDivV3.step3Man (f : Format) (a b : BitVec f.width) : BitVec f.mBits :=
  let q := BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b)
  if q.getLsbD (f.mBits + 2)
    then q.extractLsb' 2 f.mBits
    else q.extractLsb' 1 f.mBits

/-- The normalized significand with its implicit leading one. -/
def FDivV3.normalizedQ (f : Format) (a b : BitVec f.width) : Nat :=
  2 ^ f.mBits + (FDivV3.step3Man f a b).toNat

/-- The round bit of the normalized quotient (step 4 before subnormal shift). -/
def FDivV3.oldRoundBit (f : Format) (a b : BitVec f.width) : Bool :=
  let q := BitVec.ofNat (f.mBits + 3) (FDivV3.quotient f a b)
  if q.getLsbD (f.mBits + 2) then q.getLsbD 1 else q.getLsbD 0

/-- The sticky bit of the normalized quotient (step 4 before subnormal shift). -/
def FDivV3.oldStickyBit (f : Format) (a b : BitVec f.width) : Bool :=
  let A := FDivV3.manActual f a
  let B := FDivV3.manActual f b
  let first := if B ≤ A then (A - B, true) else (A, false)
  let n := if B ≤ A then f.mBits + 1 else f.mBits + 2
  decide ((FDivV1.divLoop B n first.1 (if first.2 then 1 else 0)).1 ≠ 0)

/-- The normalized quotient exponent before subnormal alignment. -/
def FDivV3.expAdj (f : Format) (a b : BitVec f.width) : Int :=
  let diff := FDivV3.expActual f a - FDivV3.expActual f b
  if FDivV3.msb f a b then diff else diff - 1

/-- Whether the exact quotient is below the normal range. -/
def FDivV3.outputSubnormal (f : Format) (a b : BitVec f.width) : Bool :=
  decide (FDivV3.expAdj f a b < (f.eMin : Int))

/-- Right shift used to align a subnormal result. -/
def FDivV3.rightShift (f : Format) (a b : BitVec f.width) : Nat :=
  if FDivV3.outputSubnormal f a b then
    ((f.eMin : Int) - FDivV3.expAdj f a b).toNat
  else
    0

/-- The mantissa after any subnormal alignment (step 4). -/
def FDivV3.resManAfterShift (f : Format) (a b : BitVec f.width) :
    BitVec f.mBits :=
  if FDivV3.outputSubnormal f a b then
    BitVec.ofNat f.mBits
      (FDivV3.normalizedQ f a b / 2 ^ FDivV3.rightShift f a b)
  else
    FDivV3.step3Man f a b

/-- The round bit after subnormal alignment (step 4). -/
def FDivV3.roundBitAfterShift (f : Format) (a b : BitVec f.width) : Bool :=
  if FDivV3.outputSubnormal f a b then
    decide ((FDivV3.normalizedQ f a b
      / 2 ^ (FDivV3.rightShift f a b - 1)) % 2 = 1)
  else
    FDivV3.oldRoundBit f a b

/-- The sticky bit after subnormal alignment (step 4). -/
def FDivV3.stickyBitAfterShift (f : Format) (a b : BitVec f.width) : Bool :=
  if FDivV3.outputSubnormal f a b then
    FDivV3.oldStickyBit f a b || FDivV3.oldRoundBit f a b
      || decide (FDivV3.normalizedQ f a b
        % 2 ^ (FDivV3.rightShift f a b - 1) ≠ 0)
  else
    FDivV3.oldStickyBit f a b

/-- The adjusted exponent stored after step 4.  Subnormal results use field
zero, represented here as `-bias` before the final bias is added. -/
def FDivV3.expDivAdjAfterShift (f : Format) (a b : BitVec f.width) : Int :=
  if FDivV3.outputSubnormal f a b then
    -(f.bias : Int)
  else
    FDivV3.expAdj f a b

/-- The rounding increment Boolean of step 5. -/
def FDivV3.incrementOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  FDivV2.roundingLogic rm (FDivV3.resSignOf f a b)
    (FDivV3.roundBitAfterShift f a b)
    (FDivV3.stickyBitAfterShift f a b)
    ((FDivV3.resManAfterShift f a b).getLsbD 0)

/-- Carry out of the mantissa after adding the rounding increment. -/
def FDivV3.carryAfterPlusOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide ((FDivV3.resManAfterShift f a b).toNat
    + (if FDivV3.incrementOf f a b rm then 1 else 0)
    = 2 ^ f.mBits)

/-- The final mantissa field after rounding. -/
def FDivV3.resManFinalOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.mBits :=
  if FDivV3.carryAfterPlusOf f a b rm then
    BitVec.ofNat f.mBits 0
  else
    BitVec.ofNat f.mBits
      ((FDivV3.resManAfterShift f a b).toNat
        + (if FDivV3.incrementOf f a b rm then 1 else 0))

/-- The adjusted exponent after the rounding carry. -/
def FDivV3.expDivAdjAfterPlus (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Int :=
  FDivV3.expDivAdjAfterShift f a b
    + (if FDivV3.carryAfterPlusOf f a b rm then 1 else 0)

/-- The biased exponent field of the result. -/
def FDivV3.resExpOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.eBits :=
  BitVec.ofNat f.eBits
    ((FDivV3.expDivAdjAfterPlus f a b rm + (f.bias : Int)).toNat)

/-- Model of FDivV3.  The result sign is the XOR of the operand signs and all
exception flags are clear. -/
def FDivV3 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (_tm : TininessMode) : BitVec f.width × Flags :=
  (f.pack (BitVec.ofBool (FDivV3.resSignOf f a b))
    (FDivV3.resExpOf f a b rm) (FDivV3.resManFinalOf f a b rm), Flags.zero)

end Fpu
