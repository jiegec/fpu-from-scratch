import Fpu.Format
import Fpu.BasicLemmas
import Fpu.FAdd.Spec.FAddV7Spec
import Fpu.FAdd.Impl.FAddV8

/-!
# FAddV8 specification

FAddV8 has the same result and flag specification as FAddV7 (and V6/V5).  The
new far path is an implementation-level reformulation; the observable result
and IEEE-754 flags are unchanged.
-/

namespace Fpu

/-- V8 result specification. -/
def FAddV8.specResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FAddV7.specResult f a b rm

/-- V8 exception-flag specification. -/
def FAddV8.specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Flags :=
  FAddV7.specFlags f a b rm

/-- The mathematical V8 specification. -/
def FAddV8.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  (FAddV8.specResult f a b rm, FAddV8.specFlags f a b rm)

/-- The correctness statement of FAddV8, separated from its proof. -/
def FAddV8_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FAddV8 f a b rm tm = FAddV8.spec f a b rm

end Fpu
