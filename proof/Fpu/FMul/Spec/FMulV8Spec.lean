import Fpu.FMul.Spec.FMulV6Spec
import Fpu.FMul.Impl.FMulV8

/-!
# FMulV8 specification

FMulV8 has the same externally visible result and flags as FMulV6, hence as
FMulV5.  The correctness statement keeps the format condition
`mBits + 2 ≤ bias`; it ensures that the product of two subnormal operands can
only be zero or the smallest subnormal, which is what allows the V6/V8
datapath to normalize only one of the two subnormal mantissas.
-/

namespace Fpu

/-- The V8 result and flag specification. -/
def FMulV8.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FMulV6.spec f a b rm tm

/-- The correctness statement of FMulV8, separated from its proof. -/
def FMulV8_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid) (_hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FMulV8 f a b rm tm = FMulV8.spec f a b rm tm

end Fpu
