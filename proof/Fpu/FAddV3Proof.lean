import Fpu.FAddV3
import Fpu.FAddV3Spec
import Fpu.BasicLemmas

/-!
# FAddV3 correctness

The theorem states that the bit-accurate FAddV3 model agrees with the exact
signed-sum rounding specification for finite nonzero normal/subnormal inputs,
all five rounding modes, and non-overflowing results.
-/

namespace Fpu

theorem FAddV3_correct (f : Format) (hf : f.Valid) :
    ∀ (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
      f.isFiniteNonzero a →
      f.isFiniteNonzero b →
      FAddV3.specExp f a b rm ≤ 2 ^ f.eBits - 2 →
      FAddV3 f a b rm tm = (FAddV3.spec f a b rm, Flags.zero) := by
  sorry

end Fpu
