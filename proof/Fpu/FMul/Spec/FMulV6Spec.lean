import Fpu.FMul.Spec.FMulV5Spec
import Fpu.FMul.Impl.FMulV6

/-!
# FMulV6 specification

FMulV6 has the same externally visible result and flags as FMulV5.  The
correctness statement keeps the additional format condition `mBits + 2 ≤ bias`,
which makes the rounded magnitude of a product of two subnormals always either
zero or the smallest subnormal for the formats supported by the V6 timing
optimization.
-/

namespace Fpu

/-- The V6 result and flag specification. -/
def FMulV6.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FMulV5.spec f a b rm tm

/-- The correctness statement of FMulV6, separated from its proof. -/
def FMulV6_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid) (_hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FMulV6 f a b rm tm = FMulV6.spec f a b rm tm

end Fpu
