import Fpu.Format
import Fpu.BasicLemmas
import Fpu.FAdd.Spec.FAddV9Spec
import Fpu.FAdd.Impl.FAddV10

/-!
# FAddV10 specification

FAddV10 keeps the observable result and flags of FAddV9.  It keeps biased
exponents through the far and close paths, and detects overflow before step 4.
-/

namespace Fpu

/-- V10 result specification. -/
def FAddV10.specResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FAddV9.specResult f a b rm

/-- V10 exception-flag specification. -/
def FAddV10.specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Flags :=
  FAddV9.specFlags f a b rm

/-- The mathematical V10 specification. -/
def FAddV10.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  (FAddV10.specResult f a b rm, FAddV10.specFlags f a b rm)

/-- The correctness statement of FAddV10, separated from its proof. -/
def FAddV10_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FAddV10 f a b rm tm = FAddV10.spec f a b rm

end Fpu
