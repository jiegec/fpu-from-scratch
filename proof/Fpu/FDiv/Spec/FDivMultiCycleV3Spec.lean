import Fpu.FDiv.Spec.FDivV5Spec
import Fpu.FDiv.Impl.FDivMultiCycleV3

/-!
# FDivMultiCycleV3 specification

FDivMultiCycleV3 implements the same externally visible result and flags as
FDivV5.
-/

namespace Fpu

/-- The V3 result and flag specification. -/
def FDivMultiCycleV3.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivV5.spec f a b rm tm

/-- The correctness statement of FDivMultiCycleV3. -/
def FDivMultiCycleV3_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivMultiCycleV3 f a b rm tm = FDivMultiCycleV3.spec f a b rm tm

end Fpu
