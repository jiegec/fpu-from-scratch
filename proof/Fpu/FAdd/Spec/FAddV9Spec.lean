import Fpu.Format
import Fpu.BasicLemmas
import Fpu.FAdd.Spec.FAddV8Spec
import Fpu.FAdd.Impl.FAddV9

/-!
# FAddV9 specification

FAddV9 keeps the observable result and flags of FAddV8.  Its far path is a
different implementation of the same fixed-point alignment and rounding.
-/

namespace Fpu

/-- V9 result specification. -/
def FAddV9.specResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FAddV8.specResult f a b rm

/-- V9 exception-flag specification. -/
def FAddV9.specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Flags :=
  FAddV8.specFlags f a b rm

/-- The mathematical V9 specification. -/
def FAddV9.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  (FAddV9.specResult f a b rm, FAddV9.specFlags f a b rm)

/-- The correctness statement of FAddV9, separated from its proof. -/
def FAddV9_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FAddV9 f a b rm tm = FAddV9.spec f a b rm

end Fpu
