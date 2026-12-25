import Fpu.FAdd.Impl.FAddV4

/-!
# FAddV5 algorithm model

FAddV5 keeps the full finite and special-value result path of FAddV4 and adds
the IEEE-754 exception flags.  The flag inequalities and the result selection
are written with the same bit-vector expressions as `FAddV5.scala`.
-/

namespace Fpu

/-- Whether the finite path's rounded exponent exceeds `eMax`. -/
def FAddV5.finiteOverflow (f : Format) (rm : RoundingMode)
    (u : FAddV3.Unrounded f) (w : FAddV4.Unrounded f) : Bool :=
  let carry := FAddV4.roundCarry f rm u
  let expAdj :=
    if carry then w.exp + BitVec.ofNat (f.eBits + 1) 1 else w.exp
  decide (f.eMax < expAdj.toInt)

/-- Exception flags raised by FAddV5. -/
def FAddV5.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Flags :=
  let signA := (f.signField a).getLsbD 0
  let signB := (f.signField b).getLsbD 0
  let u := FAddV3.unrounded f rm a b
  let w := FAddV4.unrounded f rm a b
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FAddV5.finiteOverflow f rm u w
  let inexact := finite && (u.roundBit || u.stickyBit || overflow)
  let invalid := (f.isSNaN a || f.isSNaN b) ||
    (f.isInf a && f.isInf b && signA != signB)
  { invalid := invalid
    divideByZero := false
    overflow := overflow
    underflow := false
    inexact := inexact }

/-- Bit-accurate model of FAddV5: the FAddV4 result plus the V5 flags. -/
def FAddV5 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  ((FAddV4 f a b rm tm).1, FAddV5.flags f a b rm)

end Fpu
