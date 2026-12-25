import Fpu.Format
import Fpu.FAdd.Impl.FAddV3
import Fpu.FAdd.Spec.FAddV3Spec
import Fpu.FAdd.Impl.FAddV4

/-!
# FAddV4 specification

The specification has canonical special-value behavior and uses the V3
exact-sum rounding specification for finite nonzero operands.  When the V3
rounding result would overflow, the specification selects infinity or the
largest finite value according to the rounding mode and result sign.
-/

namespace Fpu

/-- Finite-path specification: exact V3 rounding, with overflow selection. -/
def FAddV4.finiteSpec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  let e := FAddV3.specExp f a b rm
  if e > 2 ^ f.eBits - 2 then
    FAddV4.overflowResult f (FAddV3.resultSign f a b rm) rm
  else
    FAddV3.spec f a b rm

/-- The mathematical specification on raw input encodings. -/
def FAddV4.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FAddV4.select f a b rm (FAddV4.finiteSpec f a b rm)

/-- The correctness statement of FAddV4, separated from its proof. -/
def FAddV4_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FAddV4 f a b rm tm = (FAddV4.spec f a b rm, Flags.zero)

end Fpu
