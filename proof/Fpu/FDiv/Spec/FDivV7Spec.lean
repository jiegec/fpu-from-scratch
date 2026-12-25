import Fpu.FDiv.Spec.FDivV6Spec
import Fpu.FDiv.Impl.FDivV7

/-!
# FDivV7 specification

FDivV7 has the same result and exception-flag specification as FDivV5/V6; only
the internal SRT division algorithm differs.
-/

namespace Fpu

/-- The V7 result and flag specification. -/
def FDivV7.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivV5.spec f a b rm tm

/-- The correctness statement of FDivV7, separated from its proof. -/
def FDivV7_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivV7 f a b rm tm = FDivV7.spec f a b rm tm

end Fpu
