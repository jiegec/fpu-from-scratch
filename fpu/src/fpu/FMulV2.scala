package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMul V2: normal operands and normal results only, with all four rounding
  * modes.
  *
  * Compared with V1, V2 adds RNE, RUP, and RDN. Overflow is ignored.
  *
  * Rounding uses guard/round/sticky bits: values below half truncate, exact
  * halves use ties-to-even for RNE, and values above half increment the
  * truncated mantissa. The increment may carry into the exponent.
  */
class FMulV2(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Split the operands into sign, exponent, and mantissa.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Convert the biased exponent field to an unbiased exponent.
      // For normal values this is in [1 - bias, bias].
      val expAUnbiased = expA.asSInt - fmt.bias.S
      val expBUnbiased = expB.asSInt - fmt.bias.S

      // Restore the implicit leading one.  The result is mBits + 1 bits wide.
      val manAActual = manA + (1 << fmt.mBits).U
      val manBActual = manB + (1 << fmt.mBits).U

      // Result sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Multiply the mantissas; the product is 2 * mBits + 2 bits wide.
      val mul = step1.manAActual * step1.manBActual
      // Add the unbiased exponents.  +& preserves the carry.
      // range: [2 - 2 * bias, 2 * bias]
      val expMul = step1.expAUnbiased +& step1.expBUnbiased
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the product into [1, 2) and extract the result mantissa and
      // the guard/round/sticky bits.
      val carry = step2.mul(fmt.mBits * 2 + 1)
      // Result mantissa without the implicit leading one.
      val resMan = Wire(UInt(fmt.mBits.W))
      // Product exponent after normalization.
      // range: [2 - 2 * bias, 2 * bias + 1]
      val expMulAdj = Wire(SInt((fmt.eBits + 1).W))

      // GRS: guard is 1/2 LSB, round is 1/4 LSB, sticky is the OR of the rest.
      val guardBit = Wire(Bool())
      val roundBit = Wire(Bool())
      val stickyBit = Wire(Bool())

      when(carry) {
        // Product in [2, 4): drop the leading one and keep the next mBits.
        resMan := step2.mul(fmt.mBits * 2, fmt.mBits + 1)
        guardBit := step2.mul(fmt.mBits)
        roundBit := step2.mul(fmt.mBits - 1)
        stickyBit := step2.mul(fmt.mBits - 2, 0).orR
        expMulAdj := step2.expMul + 1.S
      }.otherwise {
        // Product in [1, 2): keep the leading one and the next mBits.
        resMan := step2.mul(fmt.mBits * 2 - 1, fmt.mBits)
        guardBit := step2.mul(fmt.mBits - 1)
        roundBit := step2.mul(fmt.mBits - 2)
        stickyBit := step2.mul(fmt.mBits - 3, 0).orR
        expMulAdj := step2.expMul
      }
    }
  }

  val step4 = prefix("step4") {
    new {
      // Decide whether to increment the truncated mantissa.  The increment can
      // carry into the exponent; the bit shifted out during normalization is
      // already included in GRS above.
      // All dropped bits are zero.
      val allZero = !step3.guardBit && !step3.roundBit && !step3.stickyBit
      // Exactly 1/2 LSB.
      val exactHalf = step3.guardBit && !step3.roundBit && !step3.stickyBit
      // Below 1/2 LSB.
      val lessThanHalf = !step3.guardBit

      // Rounding increment.
      val plusOne = Wire(Bool())
      plusOne := DontCare
      switch(io.roundingMode) {
        is(RoundingMode.RDN) {
          // Toward negative infinity.
          when(step1.resSign === 0.U) {
            // Positive result: truncate.
            plusOne := false.B
          }.otherwise {
            // Negative result: increment if any dropped bit is set.
            plusOne := !allZero
          }
        }
        is(RoundingMode.RUP) {
          // Toward positive infinity.
          when(step1.resSign === 0.U) {
            // Positive result: increment if any dropped bit is set.
            plusOne := !allZero
          }.otherwise {
            // Negative result: truncate.
            plusOne := false.B
          }
        }
        is(RoundingMode.RTZ) {
          // Toward zero: truncate.
          plusOne := false.B
        }
        is(RoundingMode.RNE) {
          // Round to nearest, ties to even.
          // Case 1: below half: truncate.
          when(lessThanHalf) {
            plusOne := false.B
          }.elsewhen(exactHalf) {
            // Case 2: exact half: keep even, increment if odd.
            when(step3.resMan(0) === 0.U) {
              // LSB even: keep the truncated result.
              plusOne := false.B
            }.otherwise {
              // LSB odd: increment.
              plusOne := true.B
            }
          }.otherwise {
            // Case 3: above half: increment.
            plusOne := true.B
          }
        }
      }
    }
  }

  val step5 = prefix("step5") {
    new {
      // Add the rounding increment; this may carry out of the mantissa.
      val resManAfterPlus =
        Mux(step4.plusOne, step3.resMan +& 1.U, step3.resMan)
      val carryAfterPlus = resManAfterPlus(fmt.mBits)

      // On carry, increment the exponent and clear the mantissa.
      val expMulAdjAfterPlus =
        Mux(carryAfterPlus, step3.expMulAdj + 1.S, step3.expMulAdj)
      val resManFinal =
        Mux(carryAfterPlus, 0.U, resManAfterPlus(fmt.mBits - 1, 0))

      // Add the bias and pack the result.
      val resExp = expMulAdjAfterPlus + fmt.bias.S

      io.res := fmt.compose(
        step1.resSign,
        resExp.asUInt(fmt.eBits - 1, 0),
        resManFinal
      )
    }
  }
}
