import Fpu.FDiv.Spec.FDivV3Spec
import Fpu.FDiv.Impl.FDivV4

/-!
# FDivV4 specification

The finite nonzero path uses the V3 specification, with overflow selecting
infinity or the largest finite value according to rounding mode and sign.
Special operands are handled by the canonical division rules shared with the
implementation's selector.
-/

namespace Fpu

/-- Finite-path specification: V3 rounding, with overflow selection. -/
def FDivV4.finiteSpec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  let sign := FDivV3.specSignOf f a b
  if FDivV3.specExp f a b rm > 2 ^ f.eBits - 2 then
    FDivV4.overflowResult f sign rm
  else
    FDivV3.spec f a b rm

/-- The mathematical specification on raw input encodings. -/
def FDivV4.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FDivV4.select f a b rm (FDivV4.finiteSpec f a b rm)

/-- The correctness statement of FDivV4, separated from its proof. -/
def FDivV4_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FDivV4 f a b rm tm = (FDivV4.spec f a b rm, Flags.zero)

end Fpu
