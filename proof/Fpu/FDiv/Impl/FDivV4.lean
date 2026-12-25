import Fpu.FDiv.Impl.FDivV3

/-!
# FDivV4 algorithm model

FDivV4 extends FDivV3 with the full input domain (zero, infinity, and NaN)
and with rounding overflow.  NaNs are canonicalized to a positive quiet NaN.
The finite nonzero arithmetic and rounding path is shared with FDivV3; only
the overflow selection and the special-value selector are added.
-/

namespace Fpu

/-- Positive canonical quiet NaN. -/
def FDivV4.qNaN (f : Format) : BitVec f.width :=
  f.pack (BitVec.ofBool false)
    (BitVec.ofNat f.eBits (2 ^ f.eBits - 1))
    (BitVec.ofNat f.mBits (2 ^ (f.mBits - 1)))

/-- Infinity with the given sign. -/
def FDivV4.inf (f : Format) (sign : Bool) : BitVec f.width :=
  f.pack (BitVec.ofBool sign)
    (BitVec.ofNat f.eBits (2 ^ f.eBits - 1))
    (BitVec.ofNat f.mBits 0)

/-- Zero with the given sign. -/
def FDivV4.zero (f : Format) (sign : Bool) : BitVec f.width :=
  f.pack (BitVec.ofBool sign)
    (BitVec.ofNat f.eBits 0)
    (BitVec.ofNat f.mBits 0)

/-- Largest finite magnitude with the given sign. -/
def FDivV4.maxFinite (f : Format) (sign : Bool) : BitVec f.width :=
  f.pack (BitVec.ofBool sign)
    (BitVec.ofNat f.eBits (2 ^ f.eBits - 2))
    (BitVec.ofNat f.mBits (2 ^ f.mBits - 1))

/-- Result selected when the rounded quotient overflows. -/
def FDivV4.overflowResult (f : Format) (sign : Bool)
    (rm : RoundingMode) : BitVec f.width :=
  if rm = RoundingMode.RDN then
    if sign then FDivV4.inf f true else FDivV4.maxFinite f false
  else if rm = RoundingMode.RUP then
    if sign then FDivV4.maxFinite f true else FDivV4.inf f false
  else if rm = RoundingMode.RTZ then
    FDivV4.maxFinite f sign
  else
    FDivV4.inf f sign

/-- Result sign (XOR of operand signs). -/
def FDivV4.resSignOf (f : Format) (a b : BitVec f.width) : Bool :=
  FDivV3.resSignOf f a b

/-- Whether the rounded finite-path exponent exceeds `eMax`. -/
def FDivV4.overflowOf (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  decide (FDivV3.expDivAdjAfterPlus f a b rm > (f.eMax : Int))

/-- Finite-nonzero result, including overflow selection. -/
def FDivV4.finiteResult (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : BitVec f.width :=
  let sign := FDivV4.resSignOf f a b
  if FDivV4.overflowOf f a b rm then
    FDivV4.overflowResult f sign rm
  else
    f.pack (BitVec.ofBool sign)
      (FDivV3.resExpOf f a b rm) (FDivV3.resManFinalOf f a b rm)

/-- Select a special-value result, or fall back to the finite path. -/
def FDivV4.select (f : Format) (a b : BitVec f.width)
    (_rm : RoundingMode) (finite : BitVec f.width) : BitVec f.width :=
  let sign := FDivV4.resSignOf f a b
  if f.isZero a then
    if f.isZero b || f.isNaN b then FDivV4.qNaN f
    else FDivV4.zero f sign
  else if f.isInf a then
    if f.isInf b || f.isNaN b then FDivV4.qNaN f
    else FDivV4.inf f sign
  else if f.isNaN a then FDivV4.qNaN f
  else
    if f.isZero b then FDivV4.inf f sign
    else if f.isInf b then FDivV4.zero f sign
    else if f.isNaN b then FDivV4.qNaN f
    else finite

/-- Bit-accurate model of FDivV4.  Exception flags are not computed. -/
def FDivV4 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (_tm : TininessMode) : BitVec f.width × Flags :=
  (FDivV4.select f a b rm (FDivV4.finiteResult f a b rm), Flags.zero)

end Fpu
