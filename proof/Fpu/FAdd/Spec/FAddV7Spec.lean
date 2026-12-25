import Fpu.Format
import Fpu.BasicLemmas
import Fpu.FAdd.Spec.FAddV6Spec
import Fpu.FAdd.Impl.FAddV7

/-!
# FAddV7 specification

FAddV7 has the same result and flag specification as FAddV6 (and V5).  It only
changes the internal subnormal-or-zero classification and the close-path
expDiff check, which do not alter the observable result on non-special inputs
and are masked by the special-value selection otherwise.
-/

namespace Fpu

/-- V7 result specification. -/
def FAddV7.specResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FAddV6.specResult f a b rm

/-- V7 exception-flag specification. -/
def FAddV7.specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Flags :=
  FAddV6.specFlags f a b rm

/-- The mathematical V7 specification. -/
def FAddV7.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  (FAddV7.specResult f a b rm, FAddV7.specFlags f a b rm)

/-- The correctness statement of FAddV7, separated from its proof. -/
def FAddV7_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FAddV7 f a b rm tm = FAddV7.spec f a b rm

end Fpu
