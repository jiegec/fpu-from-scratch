import Fpu.FDiv.Spec.FDivV5Spec
import Fpu.FDiv.Impl.FDivMultiCycleV4

/-!
# FDivMultiCycleV4 specification

FDivMultiCycleV4 implements the same externally visible result and flags as
FDivV5.
-/

namespace Fpu

/-- The V4 result and flag specification. -/
def FDivMultiCycleV4.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivV5.spec f a b rm tm

/-- The correctness statement of FDivMultiCycleV4. -/
def FDivMultiCycleV4_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivMultiCycleV4 f a b rm tm = FDivMultiCycleV4.spec f a b rm tm

end Fpu
