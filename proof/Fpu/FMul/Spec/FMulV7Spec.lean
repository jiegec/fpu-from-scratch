import Fpu.FMul.Spec.FMulV6Spec
import Fpu.FMul.Impl.FMulV7

/-!
# FMulV7 specification

FMulV7 has the same externally visible result and flags as FMulV6.  The
correctness statement keeps the same format condition `mBits + 2 ≤ bias` used
for FMulV6.
-/

namespace Fpu

/-- The V7 result and flag specification. -/
def FMulV7.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FMulV6.spec f a b rm tm

/-- The correctness statement of FMulV7, separated from its proof. -/
def FMulV7_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid) (_hm : f.mBits + 2 ≤ f.bias)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FMulV7 f a b rm tm = FMulV7.spec f a b rm tm

end Fpu
