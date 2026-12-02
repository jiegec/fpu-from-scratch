package fpu

import chisel3._
import chisel3.util._

/** FMul V2: only support normal numbers, support four rounding modes, ignore
  * overflow.
  *
  * V2 vs V1: support all four rounding modes instead of RTZ
  *
  * What to consider: find the shifted bits, see if [0, 1/2), {1/2} or [1/2, 1),
  * plus one when necessary, handle mantissa carry due to plus one
  */
class FMulV2(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  // Decompose input
  val (signA, expA, manA) = fmt.decompose(io.a)
  val (signB, expB, manB) = fmt.decompose(io.b)

  // Recover actual exp
  // e.g. fp32: bias = 127
  val expAUnbiased = expA.asSInt - fmt.bias.S
  val expBUnbiased = expB.asSInt - fmt.bias.S

  // Recover leading one
  // e.g. fp32: man += 1 << 23
  val manAActual = manA + (1 << fmt.mBits).U
  val manBActual = manB + (1 << fmt.mBits).U

  // Do the actual multiplication
  val mul = manAActual * manBActual
  val expMul = expAUnbiased + expBUnbiased

  // Handle the carry into MSB, here are two cases:
  // Case 1: carry == 1, e.g. 1.1 * 1.1 = 10.01, the exponent must be adjusted,
  // 10.01 becomes 1.001
  // Case 2: carry == 0, e.g. 1.1 * 1.0 = 1.1, the exponent remains
  val carry = mul(fmt.mBits * 2 + 1)
  // Drop leading one and low bits, take mid mBits bits
  // split mul into two parts: result mantissa, and shifted bits (left padded)
  val resMan = Wire(UInt(fmt.mBits.W))
  val shiftedBits = Wire(UInt((fmt.mBits + 1).W))
  val expMulAdj = Wire(SInt(fmt.eBits.W))
  when(carry) {
    // carry == 1
    resMan := mul(fmt.mBits * 2, fmt.mBits + 1)
    shiftedBits := mul(fmt.mBits, 0)
    expMulAdj := expMul + 1.S
  }.otherwise {
    resMan := mul(fmt.mBits * 2 - 1, fmt.mBits)
    shiftedBits := Cat(mul(fmt.mBits - 1, 0), 0.U(1.W)) // left pad
    expMulAdj := expMul
  }

  // Compute sign
  val resSig = signA ^ signB

  // Compute rounding first, before we adjust exponent and mantissa again:
  // when rounding, the +1 to mantissa can make exp +1;
  // also consider the one bit which might be shifted out in adjustment above
  // Guard, round, sticky
  // Guard: 1/2 LSB
  val guardBit = shiftedBits(fmt.mBits)
  // Round: 1/4 LSB
  val roundBit = shiftedBits(fmt.mBits - 1)
  // Sticky: OR-reduce of the rest bits
  val stickyBit =
    shiftedBits(fmt.mBits - 2, 0).orR

  val allZero =
    !guardBit && !roundBit && !stickyBit // Are dropped bits all zero?
  val exactHalf =
    guardBit && !roundBit && !stickyBit // Exact half i.e. 0.5 LSB?
  val lessThanHalf = !guardBit // Less than half?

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

  io.res := fmt.compose(resSig, resExp.asUInt, resManFinal)
}
