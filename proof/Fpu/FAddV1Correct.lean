import Fpu.FAddV1

/-!
# Correctness of FAddV1

The main theorem is a universal statement over all positive normal input
encodings and all supported formats.  It is not a bounded-model-checking
query: the inputs are symbolic bit vectors.

At this point the proof is intentionally left as `sorry`; the theorem
statement is the contract that the subsequent proof will discharge.
-/


namespace Fpu

/-- FAddV1 computes the correctly rounded (toward zero) exact sum of two
positive normal operands, provided the rounded result does not overflow.

`exactSum` is in units of the smallest subnormal quantum.  The last hypothesis
says the result exponent field fits in the normal range; equivalently, the
exact sum is below the overflow threshold.  This is exactly the domain in
which FAddV1 is documented to be correct. -/
theorem FAddV1_correct (f : Format) (hf : f.Valid) :
    ∀ a b : BitVec f.width,
      f.isPosNormal a →
      f.isPosNormal b →
      (let v := FAddV1.exactSum f a b
       Nat.log2 v - f.mBits + 1 ≤ 2 ^ f.eBits - 2) →
      FAddV1 f a b = (FAddV1.spec f a b, Flags.zero) := by
  sorry

end Fpu
