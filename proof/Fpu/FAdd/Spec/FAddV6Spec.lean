import Fpu.Format
import Fpu.BasicLemmas
import Fpu.FAdd.Spec.FAddV5Spec
import Fpu.FAdd.Impl.FAddV6

/-!
# FAddV6 specification

FAddV6 has the same result and flag specification as FAddV5.  Its architecture
moves effective addition to the far path and rounds inside each path, while the
observable result and IEEE-754 flags are unchanged.
-/

namespace Fpu

/-- V6 result specification. -/
def FAddV6.specResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FAddV5.specResult f a b rm

/-- V6 exception-flag specification. -/
def FAddV6.specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Flags :=
  FAddV5.specFlags f a b rm

/-- The mathematical V6 specification. -/
def FAddV6.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  (FAddV6.specResult f a b rm, FAddV6.specFlags f a b rm)

/-- The correctness statement of FAddV6, separated from its proof. -/
def FAddV6_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FAddV6 f a b rm tm = FAddV6.spec f a b rm

end Fpu
