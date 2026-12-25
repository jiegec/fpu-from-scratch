import Fpu.FDiv.Spec.FDivV5Spec
import Fpu.FDiv.Impl.FDivMultiCycleV5

/-!
# FDivMultiCycleV5 specification

FDivMultiCycleV5 implements the same externally visible result and flags as
FDivV5.
-/

namespace Fpu

/-- The V5 result and flag specification. -/
def FDivMultiCycleV5.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivV5.spec f a b rm tm

/-- The correctness statement of FDivMultiCycleV5. -/
def FDivMultiCycleV5_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivMultiCycleV5 f a b rm tm = FDivMultiCycleV5.spec f a b rm tm

end Fpu
