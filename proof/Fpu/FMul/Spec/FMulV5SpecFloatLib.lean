import Fpu.FAdd.Spec.FAddV5SpecFloatLib

/-!
# FMulV5 specification against FloatLib

This file fixes the FloatLib-side vocabulary used by the FMulV5 conformance
proof (`FMulV5ProofFloatLib`).  The value/format/status mapping is the same as
for FAddV5, so it is re-exported from `FAddV5IEEE`; the multiplication-specific
statements are stated over the same `Model.mul` API:

```lean
let ours := FMulV5 f a b rm tm
let ref := FloatLib...Model.mul (toModel f hf a) (toModel f hf b)
             (mode := toIEEEMode rm) (status := true)
-- result words agree (NaNs are allowed to differ), and all flags agree
```
-/

namespace FMulV5IEEE

open Fpu
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The IEEE `FloatFormat` corresponding to an Fpu format, ignoring padding bits. -/
abbrev toFloatFormat (f : Format) (hf : f.Valid) : FloatFormat :=
  FAddV5IEEE.toFloatFormat f hf

/-- Map an Fpu word to FloatLib's model by its logical fields. -/
abbrev toModel (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    Model (toFloatFormat f hf) :=
  FAddV5IEEE.toModel f hf x

/-- The five IEEE rounding directions used by FMulV5. -/
abbrev toIEEEMode : Fpu.RoundingMode → Model.IEEERoundingMode :=
  FAddV5IEEE.toIEEEMode

/-- Convert FMulV5's flags to FloatLib's IEEE status record. -/
abbrev toIEEEStatus : Fpu.Flags → FloatLib.Numerics.IEEEStatus :=
  FAddV5IEEE.toIEEEStatus

/-- Signed integer value of a dyadic in units of `2^c`. -/
abbrev dyadicUnits := FAddV5IEEE.dyadicUnits

/-- IEEE result agreement: equal words unless both results are NaN. -/
abbrev resultAgrees := FAddV5IEEE.resultAgrees

/-- Canonical dyadic at the smallest subnormal exponent. -/
abbrev canonicalDyadic := FAddV5IEEE.canonicalDyadic

/-- The same format with its padding removed. -/
abbrev stripPadFormat := FAddV5IEEE.stripPadFormat

/-- The padding-free word carrying the logical fields of `x`. -/
abbrev stripPadWord := FAddV5IEEE.stripPadWord

/-- Bit agreement allowing zero padding on the Fpu side. -/
abbrev resultAgreesPad := FAddV5IEEE.resultAgreesPad

end FMulV5IEEE
