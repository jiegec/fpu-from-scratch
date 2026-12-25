import Fpu.FMul.Impl.FMulV9
import Fpu.FMul.Spec.FMulV6Spec

/-!
# FMulV9 specification

FMulV9 has the same externally visible result and flags as FMulV6, hence as
FMulV5.  The correctness statement keeps the additional format condition
`mBits + 2 ≤ bias`, which ensures that the product of two subnormal operands
rounds to zero or the smallest subnormal.
-/

namespace Fpu

/-- The V9 result and flag specification: identical to FMulV6/FMulV5. -/
def FMulV9.spec := FMulV6.spec

/-- The correctness statement of FMulV9, separated from its proof. -/
def FMulV9_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid) (_hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FMulV9 f a b rm tm = FMulV9.spec f a b rm tm

end Fpu
