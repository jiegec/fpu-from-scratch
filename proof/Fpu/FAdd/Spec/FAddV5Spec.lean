import Fpu.Format
import Fpu.BasicLemmas
import Fpu.FAdd.Spec.FAddV3Spec
import Fpu.FAdd.Spec.FAddV4Spec
import Fpu.FAdd.Impl.FAddV5

/-!
# FAddV5 specification

The result specification is the V4 specification.  The flag specification uses
the mathematical rounding specification from V3:

* `invalid` is raised by a signaling NaN input or by adding opposite-signed
  infinities.
* `overflow` is raised on the finite nonzero path when the rounded exponent
  exceeds `eMax`.
* `inexact` is raised when the finite result overflows or when the exact
  magnitude has a nonzero discarded remainder at the result precision.
* `underflow` and `divideByZero` are never raised for addition.
-/

namespace Fpu

/-- V5 result specification. -/
def FAddV5.specResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  FAddV4.spec f a b rm

/-- V5 exception-flag specification. -/
def FAddV5.specFlags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Flags :=
  let signA := (f.signField a).getLsbD 0
  let signB := (f.signField b).getLsbD 0
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow :=
    finite && decide (FAddV3.specExp f a b rm > 2 ^ f.eBits - 2)
  let inexact :=
    finite && (decide (FAddV3.specR f a b ≠ 0) || overflow)
  let invalid := (f.isSNaN a || f.isSNaN b) ||
    (f.isInf a && f.isInf b && signA != signB)
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := false
    inexact := inexact }

/-- The mathematical V5 specification: V4 result plus V5 flags. -/
def FAddV5.spec (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width × Flags :=
  (FAddV5.specResult f a b rm, FAddV5.specFlags f a b rm)

/-- The correctness statement of FAddV5, separated from its proof. -/
def FAddV5_correct_statement : Prop :=
  ∀ (f : Format) (_hf : f.Valid)
    (a b : BitVec f.width) (rm : RoundingMode) (tm : TininessMode),
    FAddV5 f a b rm tm = FAddV5.spec f a b rm

end Fpu
