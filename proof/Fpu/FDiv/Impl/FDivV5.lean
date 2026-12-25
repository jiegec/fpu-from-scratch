import Fpu.FDiv.Impl.FDivV4

/-!
# FDivV5 algorithm model

FDivV5 keeps the FDivV4 result path (including special values and overflow)
and adds IEEE-754 exception flags.
-/

namespace Fpu

/-- Tininess after rounding, as computed from the normalized step-3 state. -/
def FDivV5.tinyAfterRound (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) : Bool :=
  let e := FDivV3.expAdj f a b
  let eMin := (f.eMin : Int)
  if decide (e < eMin - 1) then true
  else if decide (eMin - 1 < e) then false
  else
    if (FDivV3.step3Man f a b).toNat = 2 ^ f.mBits - 1 then
      ! FDivV2.roundingLogic rm (FDivV3.resSignOf f a b)
          (FDivV3.oldRoundBit f a b) (FDivV3.oldStickyBit f a b)
          ((FDivV3.step3Man f a b).getLsbD 0)
    else true

/-- Exception flags raised by FDivV5. -/
def FDivV5.flags (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (tm : TininessMode) : Flags :=
  let finite := f.isFiniteNonzeroB a && f.isFiniteNonzeroB b
  let overflow := finite && FDivV4.overflowOf f a b rm
  let inexact := finite && (FDivV3.roundBitAfterShift f a b
    || FDivV3.stickyBitAfterShift f a b || FDivV4.overflowOf f a b rm)
  let tiny :=
    match tm with
    | .before => FDivV3.outputSubnormal f a b
    | .after => FDivV5.tinyAfterRound f a b rm
  let underflow := finite && inexact && tiny
  let invalid := (f.isSNaN a || f.isSNaN b)
    || (f.isZero a && f.isZero b) || (f.isInf a && f.isInf b)
  let divideByZero := f.isFiniteNonzeroB a && f.isZero b
  { invalid := invalid
    divideByZero := divideByZero
    overflow := overflow
    underflow := underflow
    inexact := inexact }

/-- Bit-accurate model of FDivV5: the FDivV4 result plus V5 flags. -/
def FDivV5 (f : Format) (a b : BitVec f.width) (rm : RoundingMode)
    (tm : TininessMode) : BitVec f.width × Flags :=
  ((FDivV4 f a b rm tm).1, FDivV5.flags f a b rm tm)

end Fpu
