package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMul V3: normal and subnormal operands, with all four rounding modes.
  *
  * Compared with V2, V3 normalizes subnormal inputs and handles subnormal
  * outputs.  Results may be normal, subnormal, or zero; overflow is ignored.
  * Zero, infinity, and NaN inputs are not supported yet.
  *
  * A subnormal input has no implicit leading one, so its mantissa is shifted
  * left until the highest set bit reaches bit mBits.  A subnormal output
  * requires a right shift and new guard/round/sticky bits; rounding can
  * promote the result to the smallest normal.
  */
class FMulV3(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Split the operands into sign, exponent, and mantissa.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Classify the operands.  The Inf/NaN flags are not used yet.
      val (isZeroA, isSubnormalA, isInfA, isNanA) =
        fmt.classify(expA, manA)
      val (isZeroB, isSubnormalB, isInfB, isNanB) =
        fmt.classify(expB, manB)

      // Convert the exponent field to an unbiased exponent.  Subnormals use
      // eMin = 1 - bias.  Zero is currently routed through the subnormal path,
      // but zero inputs are not supported yet.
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

      // Normalize a subnormal mantissa: shift it left until its highest set
      // bit reaches bit mBits.  The shift is at most mBits when man != 0.
      def normalizeSubnormal(man: UInt, exp: SInt): (UInt, SInt) = {
        val manLeftShift = WireInit(0.U(log2Ceil(fmt.mBits + 1).W))
        for (i <- 0 until fmt.mBits) {
          when(man(i) === 1.U) {
            // Later assignments win, so the highest set bit determines the
            // shift.  Bit i moves to bit mBits after shifting by mBits - i.
            manLeftShift := (fmt.mBits - i).U
          }
        }

        // Normalize the mantissa and adjust the exponent.
        val resMan = (man << manLeftShift)(fmt.mBits, 0)
        // The smallest fp32 subnormal has exponent 1 - bias - mBits, so the
        // result needs eBits + 1 signed bits.  Zero-extend the shift before
        // converting to SInt; otherwise a shift with the top bit set would be
        // interpreted as negative.
        // Range: [1 - bias - mBits, bias].
        val resExp = exp -& manLeftShift.pad(fmt.eBits + 1).asSInt
        (resMan, resExp)
      }

      val (manANormal, expANormal) = normalizeSubnormal(manA, expAUnbiased)
      val (manBNormal, expBNormal) = normalizeSubnormal(manB, expBUnbiased)

      // Use the normalized subnormal mantissa, or restore the implicit leading
      // one for normal inputs.  The result is mBits + 1 bits wide.
      val manAActual =
        Mux(isZeroA || isSubnormalA, manANormal, manA + (1 << fmt.mBits).U)
      // Range: [1 - bias - mBits, bias].
      val expAActual = Mux(isZeroA || isSubnormalA, expANormal, expAUnbiased)
      val manBActual =
        Mux(isZeroB || isSubnormalB, manBNormal, manB + (1 << fmt.mBits).U)
      val expBActual = Mux(isZeroB || isSubnormalB, expBNormal, expBUnbiased)

      // Result sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Multiply the mantissas; the product is 2 * mBits + 2 bits wide.
      val mul = step1.manAActual * step1.manBActual
      // Unbiased product exponent.  The smallest subnormal input is
      // 2^(1 - bias - mBits), so the product exponent can be as low as
      // 2 * (1 - bias - mBits).  eBits + 2 signed bits are required; for fp32
      // the minimum is -298, which fits in 10 bits.
      val expMul = step1.expAActual +& step1.expBActual
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the product into [1, 2).  carry == 1 means the product is in
      // [2, 4).
      val carry = step2.mul(fmt.mBits * 2 + 1)
      // Result mantissa without the implicit leading one.
      val resMan = Wire(UInt(fmt.mBits.W))
      // Product exponent after normalization.
      val expMulAdj = Wire(SInt((fmt.eBits + 2).W))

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
      // If the exact product is below the normal range, right-shift the
      // significand and derive new GRS bits.
      //
      // The shift is eMin - expMulAdj.  Since expAActual >= eMin - mBits,
      // the shift is at most 2 * mBits + bias - 1; all significand bits may be
      // shifted out.
      val resManAfterShift = Wire(UInt(fmt.mBits.W))

      // True when the exact product is below 2^eMin.  Rounding may still
      // produce the smallest normal.
      val outputSubnormal = step3.expMulAdj < (1 - fmt.bias).S
      // Exponent after the subnormal adjustment.
      // Range: [1 - bias, 2 * bias + 1].
      val expMulAdjAfterShift = Wire(SInt((1 + fmt.eBits).W))

      // GRS after the shift.
      // Guard: 1/2 LSB; round: 1/4 LSB; sticky: OR of the rest.
      val guardBitAfterShift = Wire(Bool())
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      when(outputSubnormal) {
        val rightShift = (1 - fmt.bias).S - step3.expMulAdj
        // Include the implicit leading one; it can become guard or sticky.
        // Width: mBits+1 bits.
        val resManWithLeadingOne = step3.resMan + (1 << fmt.mBits).U
        resManAfterShift := resManWithLeadingOne >> rightShift.asUInt
        when(rightShift === 1.S) {
          // Shift by one: the dropped significand bit becomes guard, the old
          // guard becomes round, and the old round/sticky become sticky.
          stickyBitAfterShift := step3.stickyBit | step3.roundBit
          roundBitAfterShift := step3.guardBit
          guardBitAfterShift := resManWithLeadingOne(0)
        }.otherwise {
          // rightShift >= 2: the new guard and round come from the
          // significand, and every significand bit below the new round bit is
          // sticky.
          stickyBitAfterShift := step3.stickyBit | step3.roundBit | step3.guardBit | (Seq
            .tabulate(fmt.mBits + 1) { i =>
              // OR all significand bits with index < rightShift - 2.
              Mux(rightShift > (i + 2).S, resManWithLeadingOne(i), false.B)
            })
            .reduce(_ || _)

          // round = significand bit (rightShift - 2).
          roundBitAfterShift := false.B
          for (i <- 0 until (fmt.mBits + 1)) {
            when(rightShift === (i + 2).S) {
              roundBitAfterShift := resManWithLeadingOne(i)
            }
          }

          // guard = significand bit (rightShift - 1).
          guardBitAfterShift := false.B
          for (i <- 0 until (fmt.mBits + 1)) {
            when(rightShift === (i + 1).S) {
              guardBitAfterShift := resManWithLeadingOne(i)
            }
          }
        }
        // A subnormal result uses unbiased exponent -bias (biased field 0).
        expMulAdjAfterShift := (0 - fmt.bias).S
      }.otherwise {
        // Normal result: keep the product and its GRS.
        resManAfterShift := step3.resMan
        guardBitAfterShift := step3.guardBit
        roundBitAfterShift := step3.roundBit
        stickyBitAfterShift := step3.stickyBit
        expMulAdjAfterShift := step3.expMulAdj
      }
    }
  }

  val step5 = prefix("step5") {
    new {
      // Decide whether to increment the truncated mantissa.  The increment can
      // carry into the exponent; the bits shifted out by the subnormal
      // adjustment are already reflected in the GRS bits.
      // All dropped bits are zero.
      val allZero =
        !step4.guardBitAfterShift && !step4.roundBitAfterShift && !step4.stickyBitAfterShift
      // Exactly 1/2 LSB.
      val exactHalf =
        step4.guardBitAfterShift && !step4.roundBitAfterShift && !step4.stickyBitAfterShift
      // Below 1/2 LSB.
      val lessThanHalf = !step4.guardBitAfterShift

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
            when(step4.resManAfterShift(0) === 0.U) {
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

  val step6 = prefix("step6") {
    new {
      // Add the rounding increment; it may carry out of the mantissa.
      val resManAfterPlus =
        Mux(
          step5.plusOne,
          step4.resManAfterShift +& 1.U,
          step4.resManAfterShift
        )
      val carryAfterPlus = resManAfterPlus(fmt.mBits)

      // On carry, increment the exponent and clear the mantissa.  This also
      // promotes a rounded subnormal to the smallest normal.
      val expMulAdjAfterPlus =
        Mux(
          carryAfterPlus,
          step4.expMulAdjAfterShift + 1.S,
          step4.expMulAdjAfterShift
        )
      val resManFinal =
        Mux(carryAfterPlus, 0.U, resManAfterPlus(fmt.mBits - 1, 0))

      // Add the bias and pack the result.
      val resExp = expMulAdjAfterPlus + fmt.bias.S

      // Keep only the eBits exponent field; out-of-range results (overflow)
      // are not handled by V3.
      io.res := fmt.compose(
        step1.resSign,
        resExp.asUInt(fmt.eBits - 1, 0),
        resManFinal
      )
    }
  }
}
