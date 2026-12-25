import Fpu.FMul.Impl.FMulV3
import Fpu.FAdd.Impl.FAddV4

/-!
# FMulV4 algorithm model

This is a direct, bit-accurate Lean transcription of
`fpu/src/fpu/FMulV4.scala`.  FMulV4 extends FMulV3 with canonical special
values (zero, infinity, and a positive quiet NaN) and with overflow rounding.
The finite nonzero datapath is the FMulV3 datapath, with the final rounded
exponent checked against `eMax` before packing.

## Step map (Chisel -> Lean)

- `step1`: `expAActual`, `expBActual`, `manAActual`, `manBActual`, `resSign`
  (`FMulV4.finiteOf`; `FMulV4` supplies `resSign`).
- `step2`: `mul`, `expMul` (`FMulV4.finiteOf`).
- `step3`: `carry`, `resMan`, `roundBit`, `stickyBit`, `expMulAdj`
  (`FMulV4.finiteOf`).
- `step4`: `outputSubnormal`, `rightShift`, `resManAfterShift`,
  `roundBitAfterShift`, `stickyBitAfterShift`, `expMulAdjAfterShift`
  (`FMulV4.finiteOf`).
- `step5`: `increment` (`FMulV4.finiteOf`).
- `step6`: `resManAfterPlus`, `carryAfterPlus`, `expMulAdjAfterPlus`,
  `resManFinal`, overflow, `resExp`, special selection, `io.res`, `io.flags`
  (`FMulV4.finiteOf`, `FMulV4.finiteResult`, `FMulV4.select`, `FMulV4`).
-/

namespace Fpu

/-- The finite-path state before overflow/packing. -/
structure FMulV4.Finite (f : Format) where
  expAfterPlus : BitVec (f.eBits + 1)
  resManFinal : BitVec f.mBits
  deriving Repr

/-! ## step 1-5: finite nonzero datapath -/

/-- Finite nonzero datapath before the overflow decision; locals are named as in
Chisel steps 1-5. -/
def FMulV4.finiteOf (f : Format) (sign : Bool)
    (expA expB : BitVec f.eBits) (manA manB : BitVec f.mBits)
    (rm : RoundingMode) : FMulV4.Finite f :=
  -- step 1: restore hidden ones and normalize subnormal operands.
  let expAActual := FMulV3.expActualOf f expA manA
  let expBActual := FMulV3.expActualOf f expB manB
  let manAActual := FMulV3.manActualOf f expA manA
  let manBActual := FMulV3.manActualOf f expB manB

  -- step 2: multiply significands and add exponents.
  let mul := FMulV3.mulOf f manAActual manBActual
  let expMul := FMulV3.expMulOf f expAActual expBActual

  -- step 3: normalize the product and extract RS bits.
  let carry := mul.getLsbD (2 * f.mBits + 1)
  let resMan := FMulV2.resManOf f mul
  let roundBit := FMulV2.roundBitOf f mul
  let stickyBit := FMulV2.stickyBitOf f mul
  let expMulAdj := FMulV3.expMulAdjOf f carry expMul

  -- step 4: shift into the subnormal range when needed.
  let outputSubnormal := FMulV3.outputSubnormalOf f expMulAdj
  let resManAfterShift :=
    if outputSubnormal then FMulV3.resManAfterShiftOf f expMulAdj resMan
    else resMan
  let roundBitAfterShift :=
    if outputSubnormal then
      FMulV3.roundBitAfterShiftOf f expMulAdj resMan
    else roundBit
  let stickyBitAfterShift :=
    if outputSubnormal then
      FMulV3.stickyBitAfterShiftOf f roundBit stickyBit expMulAdj resMan
    else stickyBit
  let expMulAdjAfterShift :=
    FMulV3.expMulAdjAfterShiftOf f outputSubnormal expMulAdj

  -- step 5: rounding decision.
  let increment := FAddV2.roundingLogic rm sign roundBitAfterShift stickyBitAfterShift
    (resManAfterShift.getLsbD 0)
  -- step 6: add the increment, carry into exponent, and build the final fields.
  let resManAfterPlus := FMulV2.mantAfterPlus f resManAfterShift increment
  let carryAfterPlus := resManAfterPlus.getLsbD f.mBits
  let expMulAdjAfterPlus :=
    FMulV3.expMulAdjAfterPlusOf f expMulAdjAfterShift carryAfterPlus
  let resManFinal :=
    if carryAfterPlus then BitVec.ofNat f.mBits 0
    else resManAfterPlus.extractLsb' 0 f.mBits
  { expAfterPlus := expMulAdjAfterPlus, resManFinal := resManFinal }

/-! ## step 6: overflow selection, special values, and packing -/

/-- Chisel step 6 finite overflow selection and result packing. -/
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

/-- Chisel step 6 special-value selection, or fall back to the finite path. -/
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
