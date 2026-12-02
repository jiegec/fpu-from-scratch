package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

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

  val step1 = prefix("step1") {
    new {
      // Decompose input
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Recover actual exp
      // e.g. fp32: bias = 127
      // range: [1 - bias, bias] for normal
      val expAUnbiased = expA.asSInt - fmt.bias.S
      val expBUnbiased = expB.asSInt - fmt.bias.S

      // Recover leading one
      // e.g. fp32: man += 1 << 23
      // width: mBits + 1, with leading one
      val manAActual = manA + (1 << fmt.mBits).U
      val manBActual = manB + (1 << fmt.mBits).U

      // Compute sign
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Do the actual multiplication
      // width: 2 * mBits + 2
      val mul = step1.manAActual * step1.manBActual
      // range: [2 - 2 * bias, 2 * bias]
      val expMul = step1.expAUnbiased + step1.expBUnbiased
    }
  }

  val step3 = prefix("step3") {
    new {
      // Handle the carry into MSB, here are two cases:
      // Case 1: carry == 1, e.g. 1.1 * 1.1 = 10.01, the exponent must be adjusted,
      // 10.01 becomes 1.001
      // Case 2: carry == 0, e.g. 1.1 * 1.0 = 1.1, the exponent remains
      val carry = step2.mul(fmt.mBits * 2 + 1)
      val resMan = Wire(UInt(fmt.mBits.W))
      // range: [2 - 2 * bias, 2 * bias + 1]
      // ignore underflow/overflow for now
      val expMulAdj = Wire(SInt(fmt.eBits.W))

      // Guard, round, sticky
      // Guard: 1/2 LSB
      val guardBit = Wire(Bool())
      // Round: 1/4 LSB
      val roundBit = Wire(Bool())
      // Sticky: OR-reduce of the rest bits
      val stickyBit = Wire(Bool())

      when(carry) {
        // carry == 1, the mantissa part is [mBits * 2 : mBits + 1]
        resMan := step2.mul(fmt.mBits * 2, fmt.mBits + 1)
        guardBit := step2.mul(fmt.mBits)
        roundBit := step2.mul(fmt.mBits - 1)
        stickyBit :=
          step2.mul(fmt.mBits - 2, 0).orR
        expMulAdj := step2.expMul + 1.S
      }.otherwise {
        // carry == 0, the mantissa part is [mBits * 2 - 1 : mBits]
        resMan := step2.mul(fmt.mBits * 2 - 1, fmt.mBits)
        guardBit := step2.mul(fmt.mBits - 1)
        roundBit := step2.mul(fmt.mBits - 2)
        stickyBit :=
          step2.mul(fmt.mBits - 3, 0).orR
        expMulAdj := step2.expMul
      }
    }
  }

  val step4 = prefix("step4") {
    new {
      // Compute rounding first, before we adjust exponent and mantissa again:
      // when rounding, the +1 to mantissa can make exp +1;
      // also consider the one bit which might be shifted out in adjustment above
      val allZero =
        !step3.guardBit && !step3.roundBit && !step3.stickyBit // Are dropped bits all zero?
      val exactHalf =
        step3.guardBit && !step3.roundBit && !step3.stickyBit // Exact half i.e. 0.5 LSB?
      val lessThanHalf = !step3.guardBit // Less than half?

      // Now, compute if we need to plus one
      val plusOne = Wire(Bool())
      plusOne := DontCare
      switch(io.roundingMode) {
        is(RoundingMode.RDN) {
          // Round down
          when(step1.resSign === 0.U) {
            // Result is positive, round down means truncate
            plusOne := false.B
          }.otherwise {
            // Result is negative, +1 if dropped bits not zero
            plusOne := !allZero
          }
        }
        is(RoundingMode.RUP) {
          // Round up
          when(step1.resSign === 0.U) {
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
            when(step3.resMan(0) === 0.U) {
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
    }
  }

  val step5 = prefix("step5") {
    new {
      // Now, add one, which might overflow (e.g. 11...11 + 1 = 10...00),
      // use +& for extended width
      val resManAfterPlus =
        Mux(step4.plusOne, step3.resMan +& 1.U, step3.resMan)
      val carryAfterPlus = resManAfterPlus(fmt.mBits)

      // Exponent and mantissa must be adjusted: if carryAfterPlus == 1, exp ++, man = 0
      val expMulAdjAfterPlus =
        Mux(carryAfterPlus, step3.expMulAdj + 1.S, step3.expMulAdj)
      val resManFinal =
        Mux(carryAfterPlus, 0.U, resManAfterPlus(fmt.mBits - 1, 0))

      // Convert back
      val resExp = expMulAdjAfterPlus + fmt.bias.S

      io.res := fmt.compose(step1.resSign, resExp.asUInt, resManFinal)
    }
  }
}
