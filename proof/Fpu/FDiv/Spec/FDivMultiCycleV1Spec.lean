import Fpu.FDiv.Spec.FDivV5Spec
import Fpu.FDiv.Impl.FDivMultiCycleV1

/-!
# FDivMultiCycleV1 specification

All multi-cycle FDiv versions implement the same externally visible result and
flag specification as FDivV5/V6/V7.
-/

namespace Fpu

/-- The V1 result and flag specification. -/
def FDivMultiCycleV1.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivV5.spec f a b rm tm

/-- The correctness statement of FDivMultiCycleV1. -/
def FDivMultiCycleV1_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivMultiCycleV1 f a b rm tm = FDivMultiCycleV1.spec f a b rm tm

end Fpu
