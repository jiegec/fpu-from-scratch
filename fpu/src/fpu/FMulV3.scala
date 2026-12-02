package fpu

import chisel3._
import chisel3.util._

/** FMul V3: only support normal & subnormal numbers, support four rounding
  * modes, ignore overflow.
  *
  * V3 vs V2: support subnormal numbers
  *
  * What to consider: recognize subnormal numbers and do not add leading one if
  * so, count leading zeros and re-normalize
  */
class FMulV3(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  // Decompose input
  val (signA, expA, manA) = fmt.decompose(io.a)
  val (signB, expB, manB) = fmt.decompose(io.b)

  // Classify input
  val (isZeroA, isSubnormalA, isInfA, isNanA) = fmt.classify(signA, expA, manA)
  val (isZeroB, isSubnormalB, isInfB, isNanB) = fmt.classify(signB, expB, manB)

  // Recover actual exp
  // e.g. fp32: bias = 127
  // Handle subnormal/zero: exp = 1 - bias
  val expAUnbiased =
    Mux(
      isZeroA || isSubnormalA,
      1.S(fmt.eBits.W) - fmt.bias.S,
      expA.asSInt - fmt.bias.S
    )
  val expBUnbiased =
    Mux(
      isZeroB || isSubnormalB,
      1.S(fmt.eBits.W) - fmt.bias.S,
      expB.asSInt - fmt.bias.S
    )

  // Normalize if subnormal: find leading one in subnormal, shift it left
  // The leading one can reside in any bit of manAActual[mBits-1:0]
  // The highest bit wins, maximally shift left by mBits bits when manAActual != 0
  def normalizeSubnormal(man: UInt, exp: SInt): (UInt, SInt) = {
    val manLeftShift = WireInit(0.U(log2Ceil(fmt.mBits + 1).W))
    for (i <- 0 until fmt.mBits) {
      when(man(i) === 1.U) {
        // Find a bit of 1, the last wins
        // Need to left shift by mBits-i times to shift it to 1 << mBits
        manLeftShift := (fmt.mBits - i).U
      }
    }

    // Found bit, now normalize
    val resMan = (man << manLeftShift)(fmt.mBits, 0)
    // Avoid underflow, e.g. fp32, exp = 1 - 127 = -126, manLeftShift = 22,
    // then resExp = -126 - 22, need one extra bit to store
    val resExp = exp -& manLeftShift.asSInt
    (resMan, resExp)
  }

  val (manANormal, expANormal) = normalizeSubnormal(manA, expAUnbiased)
  val (manBNormal, expBNormal) = normalizeSubnormal(manB, expBUnbiased)

  // Recover leading one if normal, otherwise use normalized subnormal
  // e.g. fp32: man += 1 << 23
  val manAActual =
    Mux(isZeroA || isSubnormalA, manANormal, manA + (1 << fmt.mBits).U)
  val expAActual = Mux(isZeroA || isSubnormalA, expANormal, expAUnbiased)
  val manBActual =
    Mux(isZeroB || isSubnormalB, manBNormal, manB + (1 << fmt.mBits).U)
  val expBActual = Mux(isZeroB || isSubnormalB, expBNormal, expBUnbiased)

  // Do the actual multiplication
  val mul = manAActual * manBActual
  val expMul = expAActual + expBActual

  // Handle the carry into MSB, here are two cases:
  // Case 1: carry == 1, e.g. 1.1 * 1.1 = 10.01, the exponent must be adjusted,
  // 10.01 becomes 1.001
  // Case 2: carry == 0, e.g. 1.1 * 1.0 = 1.1, the exponent remains
  val carry = mul(fmt.mBits * 2 + 1)
  val mulAdj = Mux(carry, mul(fmt.mBits * 2, 1), mul)
  val expMulAdj = Mux(carry, expMul + 1.S, expMul)
  // Drop leading one and low bits, take mid mBits bits
  val resMan = mulAdj(fmt.mBits * 2 - 1, fmt.mBits)

  // Handle output subnormal case: if expMulAdj < 1 - bias, the output may be subnormal
  val outputSubnormal = expMulAdj < (1 - fmt.bias).S

  // Compute sign
  val resSig = signA ^ signB

  // Compute rounding first, before we adjust exponent and mantissa again:
  // when rounding, the +1 to mantissa can make exp +1;
  // also consider the one bit which might be shifted out in adjustment above
  val droppedBits = mulAdj(fmt.mBits - 1, 0)
  val extraLowBit = Mux(carry, mul(0), 0.U)
  val allZero =
    droppedBits === 0.U && extraLowBit === 0.U // Are dropped bits all zero?
  val exactHalf =
    droppedBits === (1 << (fmt.mBits - 1)).U && extraLowBit === 0.U // Exact half i.e. 0.5 LSB?
  val lessThanHalf =
    droppedBits(fmt.mBits - 1) === 0.U // Less than half?

  // Now, compute rounding correctly
  val plusOne = Wire(Bool())
  plusOne := DontCare
  switch(io.roundingMode) {
    is(RoundingMode.RDN) {
      // Round down
      when(resSig === 0.U) {
        // Result is positive, round down means truncate
        plusOne := false.B
      }.otherwise {
        // Result is negative, +1 if dropped bits not zero
        plusOne := !allZero
      }
    }
    is(RoundingMode.RUP) {
      // Round up
      when(resSig === 0.U) {
        // Result is positive, +1 if dropped bits not zero
        plusOne := !allZero
      }.otherwise {
        // Result is negative, round up means truncate
        plusOne := false.B
      }
    }
    is(RoundingMode.RTZ) {
      // Round to zero, simply truncate
      plusOne := false.B
    }
    is(RoundingMode.RNE) {
      // Round to Nearest, ties to Even
      // Case 1: less than half, truncate
      when(lessThanHalf) {
        plusOne := false.B
      }.elsewhen(exactHalf) {
        // Case 2: exact half, ties to even
        when(resMan(0) === 0.U) {
          // Already even, good
          plusOne := false.B
        }.otherwise {
          // Odd, +1
          plusOne := true.B
        }
      }.otherwise {
        // Case 3: more than half, +1
        plusOne := true.B
      }
    }
  }

  // Now, add one, which might carry (e.g. 11...11 + 1 = 10...00),
  // use +& for extended width
  val resManAfterPlus = Mux(plusOne, resMan +& 1.U, resMan)
  val carryAfterPlus = resManAfterPlus(fmt.mBits)

  // Exponent and mantissa must be adjusted: if carryAfterPlus == 1, exp ++, man = 0
  val expMulAdjAfterPlus = Mux(carryAfterPlus, expMulAdj + 1.S, expMulAdj)
  val resManFinal = Mux(carryAfterPlus, 0.U, resManAfterPlus(fmt.mBits - 1, 0))

  // Convert back
  val resExp = expMulAdjAfterPlus + fmt.bias.S

  // Truncate exp, assuming it is within range now
  io.res := fmt.compose(resSig, resExp.asUInt(fmt.eBits - 1, 0), resManFinal)
}
