import Fpu.FDiv.Spec.FDivV5Spec
import Fpu.FDiv.Impl.FDivV6

/-!
# FDivV6 specification

FDivV6 has the same externally visible specification as FDivV5: the V4
result selection and the V5 exception flags.  Only the internal division
algorithm changed.
-/

namespace Fpu

/-- The V6 result and flag specification. -/
def FDivV6.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : BitVec f.width × Flags :=
  FDivV5.spec f a b rm tm

/-- The correctness statement of FDivV6, separated from its proof. -/
def FDivV6_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivV6 f a b rm tm = FDivV6.spec f a b rm tm

end Fpu
