import Fpu.FDiv.Spec.FDivV5Spec
import Fpu.FDiv.Impl.FDivMultiCycleV2

/-!
# FDivMultiCycleV2 specification

FDivMultiCycleV2 implements the same externally visible result and flags as
FDivV5.
-/

namespace Fpu

/-- The V2 result and flag specification. -/
def FDivMultiCycleV2.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivV5.spec f a b rm tm

/-- The correctness statement of FDivMultiCycleV2. -/
def FDivMultiCycleV2_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivMultiCycleV2 f a b rm tm = FDivMultiCycleV2.spec f a b rm tm

end Fpu
