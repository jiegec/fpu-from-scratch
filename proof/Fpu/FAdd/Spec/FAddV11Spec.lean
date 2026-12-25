import Fpu.FAdd.Spec.FAddV10Spec
import Fpu.FAdd.Impl.FAddV11

/-!
# FAddV11 specification

FAddV11 keeps the observable result and flags of FAddV10.  Its far and close
paths round by injecting a mode-dependent constant instead of applying a
rounding-logic increment directly.
-/

namespace Fpu

/-- V11 result specification. -/
def FAddV11.specResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FAddV10.specResult f a b rm

/-- V11 exception-flag specification. -/
def FAddV11.specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Flags :=
  FAddV10.specFlags f a b rm

/-- The mathematical V11 specification. -/
def FAddV11.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  (FAddV11.specResult f a b rm, FAddV11.specFlags f a b rm)

/-- The correctness statement of FAddV11, separated from its proof. -/
def FAddV11_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FAddV11 f a b rm tm = FAddV11.spec f a b rm

end Fpu
