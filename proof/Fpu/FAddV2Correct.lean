import Fpu.FAddV2

/-!
# Correctness of FAddV2

The theorem below is the contract for the FAddV2 proof.  It states that the
bit-accurate model agrees with the mathematical exact-sum rounding
specification for all positive normal inputs, all formats, all five rounding
modes, and all non-overflowing rounded results.
-/

namespace Fpu

theorem FAddV2_correct (f : Format) (hf : f.Valid) :
    ∀ (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
      f.isPosNormal a →
      f.isPosNormal b →
      FAddV2.specExp f a b rm ≤ 2 ^ f.eBits - 2 →
      FAddV2 f a b rm tm = (FAddV2.spec f a b rm, Flags.zero) := by
  sorry

end Fpu
