import Fpu.FMul.Impl.FMulV3
import Fpu.FAdd.Impl.FAddV4

/-!
# FMulV4 algorithm model

This is a direct, bit-accurate Lean transcription of
`fpu/src/fpu/FMulV4.scala`.  FMulV4 extends FMulV3 with canonical special
values (zero, infinity, and a positive quiet NaN) and with overflow rounding.
The finite nonzero datapath is the FMulV3 datapath, with the final rounded
exponent checked against `eMax` before packing.
-/

namespace Fpu

/-- The finite-path state before overflow/packing. -/
structure FMulV4.Finite (f : Format) where
  expAfterPlus : BitVec (f.eBits + 1)
  resManFinal : BitVec f.mBits
  deriving Repr

/-- The finite nonzero datapath before the overflow decision. -/
def FMulV4.finiteOf (f : Format) (sign : Bool)
    (expA expB : BitVec f.eBits) (manA manB : BitVec f.mBits)
    (rm : RoundingMode) : FMulV4.Finite f :=
  let expAActual := FMulV3.expActualOf f expA manA
  let expBActual := FMulV3.expActualOf f expB manB
  let manAActual := FMulV3.manActualOf f expA manA
  let manBActual := FMulV3.manActualOf f expB manB

  let mul := FMulV3.mulOf f manAActual manBActual
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let resMan3 := FMulV2.resManOf f mul
  let roundBit3 := FMulV2.roundBitOf f mul
  let stickyBit3 := FMulV2.stickyBitOf f mul
  let expMulAdj := FMulV3.expMulAdjOf f carry
    (FMulV3.expMulOf f expAActual expBActual)

  let outputSubnormal := FMulV3.outputSubnormalOf f expMulAdj
  let resMan4 :=
    if outputSubnormal then FMulV3.resManAfterShiftOf f expMulAdj resMan3
    else resMan3
  let roundBit4 :=
    if outputSubnormal then
      FMulV3.roundBitAfterShiftOf f expMulAdj resMan3
    else roundBit3
  let stickyBit4 :=
    if outputSubnormal then
      FMulV3.stickyBitAfterShiftOf f roundBit3 stickyBit3 expMulAdj resMan3
    else stickyBit3
  let expAfterShift :=
    FMulV3.expAfterShiftOf f outputSubnormal expMulAdj

  let increment := FAddV2.roundingLogic rm sign roundBit4 stickyBit4
    (resMan4.getLsbD 0)
  let resManAfterPlus := FMulV2.mantAfterPlus f resMan4 increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expMulAdjAfterPlus :=
    FMulV3.expAfterCarryOf f expAfterShift carryAfterPlus
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  { expAfterPlus := expMulAdjAfterPlus, resManFinal := resManFinal }

/-- The finite nonzero datapath, including the overflow decision. -/
def FMulV4.finiteResult (f : Format) (sign : Bool)
    (expA expB : BitVec f.eBits) (manA manB : BitVec f.mBits)
    (rm : RoundingMode) : BitVec f.width :=
  let u := FMulV4.finiteOf f sign expA expB manA manB rm
  if f.eMax < u.expAfterPlus.toInt then
    FAddV4.overflowResult f sign rm
  else
    f.pack (BitVec.ofBool sign)
      ((u.expAfterPlus + BitVec.ofNat (f.eBits + 1) f.bias).extractLsb' 0
        f.eBits)
      u.resManFinal

/-- Select the special-value result, or fall back to the finite path. -/
def FMulV4.select (f : Format) (a b : BitVec f.width)
    (sign : Bool) (_rm : RoundingMode) (finite : BitVec f.width) :
    BitVec f.width :=
  if f.isNaN a || f.isNaN b then FAddV4.qNaN f
  else if (f.isZero a && f.isInf b) || (f.isInf a && f.isZero b) then
    FAddV4.qNaN f
  else if f.isInf a || f.isInf b then FAddV4.inf f sign
  else if f.isZero a || f.isZero b then FAddV4.zero f sign
  else finite

/-- Bit-accurate model of FMulV4. -/
def FMulV4 (f : Format) (a b : BitVec f.width)
    (rm : RoundingMode) (_tm : TininessMode) : BitVec f.width × Flags :=
  let sign := (f.signField a).getLsbD 0 != (f.signField b).getLsbD 0
  let finite := FMulV4.finiteResult f sign
    (f.expField a) (f.expField b) (f.manField a) (f.manField b) rm
  (FMulV4.select f a b sign rm finite, Flags.zero)

end Fpu
