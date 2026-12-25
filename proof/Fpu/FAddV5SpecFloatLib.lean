import Fpu.Format
import Lean.Elab.Tactic.Omega
import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
import FloatLib.Floats.Formats.BinaryInterchange.Model.Lean
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Runtime
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.Proof
import FloatLib.Floats.Formats.BinaryInterchange.Status.Proof
import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Classification
import FloatLib.Floats.Formats.BinaryInterchange.Dyadic.Rounding
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Directed.Dyadic
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Directed.Runtime
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Proof
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Reference
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.OperationStatus
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Round
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Sum
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Comparison.Overflow
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rounded
import FloatLib.Floats.Formats.BinaryInterchange.Algebraic.Rounding.DirectedProof

/-!
# FAddV5 specification against FloatLib

This file defines the mapping from Fpu values and flags to FloatLib models and statuses,
and the result-agreement relations used by the FAddV5 conformance proof.
-/

namespace FAddV5IEEE

open Fpu
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The IEEE `FloatFormat` corresponding to an Fpu format, ignoring padding bits. -/
def toFloatFormat (f : Format) (hf : f.Valid) : FloatFormat :=
  FloatFormat.ieee f.eBits f.mBits hf.1 (by
    have h : 1 ≤ f.mBits := hf.2
    omega)

/-- Map an Fpu word to FloatLib's model by its logical sign, exponent and fraction fields. -/
def toModel (f : Format) (hf : f.Valid) (x : BitVec f.width) :
    Model (toFloatFormat f hf) :=
  Model.ofFields (toFloatFormat f hf)
    ((f.signField x).getLsbD 0)
    (f.expField x).toNat
    (f.manField x).toNat

/-- The five IEEE rounding directions used by FAddV5. -/
def toIEEEMode : Fpu.RoundingMode → Model.IEEERoundingMode
  | .RNE => .nearest
  | .RTZ => .towardZero
  | .RUP => .up
  | .RDN => .down
  | .RNA => .nearestAway

/-- Convert FAddV5's flags to FloatLib's IEEE status record. -/
def toIEEEStatus (flags : Fpu.Flags) : FloatLib.Numerics.IEEEStatus :=
  { invalid := flags.invalid
    divideByZero := flags.divideByZero
    overflow := flags.overflow
    underflow := flags.underflow
    inexact := flags.inexact }

/-- Signed integer value of a dyadic in units of `2^c`. -/
def dyadicUnits (d : FloatLib.Numerics.Dyadic) (c : Int) : Int :=
  d.signedSignificand * 2 ^ (d.exponent - c).toNat

/-- IEEE result agreement: equal words unless both results are NaN. -/
def resultAgrees (f : Format) (fl : FloatFormat) (ours : BitVec f.width) (ref : Model fl) : Prop :=
  (f.isNaN ours = true ∧ Model.isNaN ref = true) ∨
    (f.isNaN ours = false ∧ Model.isNaN ref = false ∧ ours.toNat = ref.toNatBits)

/-- The canonical dyadic with sign `sign`, magnitude `V`, at the smallest
subnormal exponent of `f`. -/
def canonicalDyadic (f : Format) (hf : f.Valid) (V : Nat) (sign : Bool) :
    FloatLib.Numerics.Dyadic :=
  { negative := sign, significand := V,
    exponent := (toFloatFormat f hf).minSubnormalExponent }

/-- The same format with its padding removed. -/
def stripPadFormat (f : Format) : Format :=
  { f with pad := 0 }

/-- The padding-free word carrying the logical fields of `x`. -/
def stripPadWord (f : Format) (x : BitVec f.width) :
    BitVec (stripPadFormat f).width :=
  (stripPadFormat f).pack (f.signField x) (f.expField x) (f.manField x)

/-- Bit agreement allowing zero padding on the Fpu side. -/
def resultAgreesPad (f : Format) (fl : FloatFormat) (ours : BitVec f.width)
    (ref : Model fl) : Prop :=
  (f.isNaN ours = true ∧ Model.isNaN ref = true) ∨
  (f.isNaN ours = false ∧ Model.isNaN ref = false ∧
    ours.toNat = ref.toNatBits * 2 ^ f.pad)

end FAddV5IEEE
