import Fpu.Format
import Fpu.FAdd.Impl.FAddV1

/-!
# FAddV1 specification

The mathematical behavior expected of FAddV1: positive normal operands with
normal results, rounding toward zero, and no raised exception flags.
-/

namespace Fpu

/-- The exact sum of two significands, expressed in units of
`2^(eMin - mBits)`. -/
def FAddV1.exactSumXY (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) : Nat :=
  (2 ^ f.mBits + mx.toNat) * 2 ^ (ex.toNat - 1)
    + (2 ^ f.mBits + my.toNat) * 2 ^ (ey.toNat - 1)

theorem exactSumXY_swap (f : Format) (ex ey : BitVec f.eBits)
    (mx my : BitVec f.mBits) :
    FAddV1.exactSumXY f ex ey mx my = FAddV1.exactSumXY f ey ex my mx := by
  unfold FAddV1.exactSumXY
  rw [Nat.add_comm]


/-- The exact sum of two positive normal operands, expressed as an integer
number of units of `2^(eMin - mBits)`, the smallest subnormal quantum. -/
def FAddV1.exactSum (f : Format) (a b : BitVec f.width) : Nat :=
  FAddV1.exactSumXY f (f.expField a) (f.expField b)
    (f.manField a) (f.manField b)

/-- The specification: round the exact sum toward zero to a normal result.

If the exact sum is `V * 2^(eMin - mBits)`, then `u = floor(log2 V) - mBits`
is the position of its leading bit relative to the smallest subnormal quantum.
The result has exponent field `u + 1` and significand `V / 2^u`.  The
hypotheses of the correctness theorem ensure that this is a normal number and
that no overflow occurs. -/
def FAddV1.spec (f : Format) (a b : BitVec f.width) : BitVec f.width :=
  let v := FAddV1.exactSum f a b
  let u := Nat.log2 v - f.mBits
  let significand := v / 2 ^ u
  f.pack (BitVec.ofNat 1 0)
    (BitVec.ofNat f.eBits (u + 1))
    (BitVec.ofNat f.mBits (significand - 2 ^ f.mBits))

/-- The correctness statement of FAddV1, separated from its proof. -/
def FAddV1_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    f.isPosNormal a →
    f.isPosNormal b →
    (let v := FAddV1.exactSum f a b
     Nat.log2 v - f.mBits + 1 ≤ 2 ^ f.eBits - 2) →
    FAddV1 f a b rm tm = (FAddV1.spec f a b, Flags.zero)

end Fpu
