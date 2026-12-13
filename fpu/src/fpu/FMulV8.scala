package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMul V8: normal, subnormal, zero, infinity, and NaN operands, with five
  * rounding modes.
  *
  * V8 merges left shift & right shift into one right shift. The idea is, the
  * left shift is at most mBits, so, we can append mBits zeros to the product
  * (which essentially left shift the product by mBits), then only do right
  * shift on it. We only need to compute the exact shift once and extract the
  * result mantissa, compute round and sticy bits.
  */
class FMulV8(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Split the operands into sign, exponent, and mantissa.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Classify the operands; special values are selected in step 6.
      val (isZeroA, isSubnormalA, isInfA, isNaNA, isQNaNA, isSNaNA) =
        fmt.classify(expA, manA)
      val (isZeroB, isSubnormalB, isInfB, isNaNB, isQNaNB, isSNaNB) =
        fmt.classify(expB, manB)

      // Convert the exponent field to an unbiased exponent.  Subnormals use
      // eMin = 1 - bias.
      // expAUnbiased/expBUnbiased: SInt(eBits); normal inputs use
      // [eMin, eMax].
      val expAUnbiased =
        Mux(
          isSubnormalA,
          1.S(fmt.eBits.W) - fmt.bias.S,
          expA.asSInt - fmt.bias.S
        )
      val expBUnbiased =
        Mux(
          isSubnormalB,
          1.S(fmt.eBits.W) - fmt.bias.S,
          expB.asSInt - fmt.bias.S
        )

      // Select the subnormal mantissa whose leading zeros determine the
      // exponent correction.  If both operands are subnormal, the result is
      // already known to be zero or the smallest subnormal, so one operand is
      // sufficient for the main datapath.  manSubnormal is mBits wide.
      val manSubnormal = Mux(isSubnormalA, manA, manB)

      // Keep the subnormal mantissa unnormalized; for normal inputs, restore
      // the hidden leading one.  manAActual is mBits + 1 bits wide.
      val manAActual =
        Mux(isSubnormalA, manA, manA + (1 << fmt.mBits).U)
      val manBActual =
        Mux(isSubnormalB, manB, manB + (1 << fmt.mBits).U)

      // Result sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Multiply the mantissas (including the hidden one).  mul is 2 * mBits +
      // 2 bits wide and lies in [2^mBits, 2^(2*mBits + 2)).
      val mul = step1.manAActual * step1.manBActual
      // Unbiased product exponent.  Both unbiased exponents are eBits wide;
      // use +& to preserve the extra carry bit.
      val expMul = Wire(SInt((fmt.eBits + 1).W))
      expMul := step1.expAUnbiased +& step1.expBUnbiased
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normal x normal: the product is in [1, 4) x 2^(expA + expB).
      // Normal x subnormal: the unnormalized subnormal significand scales the
      // product down by 2^manLeftShift.
      // Instead of left shifting the product, we compute the carry bit directly.
      val carry = Wire(Bool())

      // manLeftShift is the number of left shifts needed to move the highest
      // set bit of manSubnormal to bit mBits.  The same value is subtracted
      // from the product exponent after the product is shifted left.
      val manLeftShift = WireInit(0.U(log2Ceil(fmt.mBits + 1).W))

      // A normal x subnormal product can be as small as
      // 2^(2*eMin - mBits), so keep one extra exponent bit.
      val expMulAfterLeftShift = Wire(SInt((fmt.eBits + 2).W))
      when(step1.isSubnormalA || step1.isSubnormalB) {
        // At the same time, compute the carry bit based on the highest set bit in manSubnormal.
        carry := false.B
        for (i <- 0 until fmt.mBits) {
          when(step1.manSubnormal(i) === 1.U) {
            // The last matching assignment wins, so the highest set bit
            // determines the shift: bit i moves to bit mBits after shifting by
            // mBits - i.
            manLeftShift := (fmt.mBits - i).U

            // The last match assignming wins.
            // When manSubnormal(i) is set, the MSB of it is 2^i, where the MSB of the normal operand is 2^mBits.
            // The product of them is 2^(mBits+i), so the carry bit is at 2^(mBits+i+1).
            carry := step2.mul(fmt.mBits + 1 + i)
          }
        }
        // manLeftShift is unsigned; zero-extend it before converting to
        // SInt so the shift amount is treated as a positive value.
        expMulAfterLeftShift := step2.expMul -% manLeftShift
          .pad(fmt.eBits + 2)
          .asSInt
      }.otherwise {
        carry := step2.mul(fmt.mBits * 2 + 1)
        expMulAfterLeftShift := step2.expMul
      }

      // Next, normalize the product from [1, 4) to [1, 2).  If the product
      // is in [2, 4), carry is set: shift right by one and increment the
      // exponent.  If it is in [1, 2), the exponent is unchanged.
      // Example with mBits = 2: 1.1b * 1.1b = 10.01b.
      // mul = 0b110 * 0b110 = 0b100100, carry = mul[5] = 1,
      // expMulAdj = expMul + 1.

      // Now, left shift product by mBits by appending mBits of zero.
      // Then, compute the actual right shift to make the mantissa normalized to bit range [mBits-1, 0] (without leading one).
      val mulPadded = Cat(step2.mul, 0.U(fmt.mBits.W))

      // expMulAdj: SInt(eBits + 2).  Normal x normal products use
      // [2*eMin, 2*eMax + 1]; normal x subnormal products extend the low end
      // to 2*eMin - mBits.
      val expMulAdj = Wire(SInt((fmt.eBits + 2).W))

      // Case 1: output is normal, carry = 1
      // when both are normal, right shift amount = mBits + 1
      // when normal x subnormal, right shift amount = mBits + 1 - manLeftShift
      // Case 2: output is normal, carry = 0
      // when both are normal, right shift amount = mBits
      // when normal x subnormal, right shift amount = mBits - manLeftShift
      // Case 3: output is subnormal, carry = 1
      // if we left shift first, the exp is expMul - manLeftShift + 1
      // which corresponds to LSB at 2*mBits+1.
      // if expMul - manLeftShift + 1 == 1 - bias, the LSB should at 0. Where the right shift amount
      // is mBits + 1.
      // so to make it subnormal, right shift amount = 1 + mBits - bias + manLeftShift - expMul
      // Case 4: output is subnormal, carry = 0
      // if we left shift first, the exp is expMul - manLeftShift
      // which corresponds to LSB at 2*mBits+1.
      // if expMul - manLeftShift == 1 - bias, the LSB should at 0. Where the right shift amount
      // is mBits + 1.
      // so to make it subnormal, right shift amount = mBits - bias + manLeftShift - expMul

      val outputSubnormal = Wire(Bool())
      // Number of right shifts.
      val rightShift = Wire(UInt(fmt.eBits.W))
      when(carry) {
        // Product in [2, 4).
        expMulAdj := expMulAfterLeftShift + 1.S
        // expMulAdj = expMulAfterLeftShift + 1, so
        // expMulAdj < eMin  <=>  expMulAfterLeftShift < -bias.
        outputSubnormal := expMulAfterLeftShift < (-fmt.bias).S
        when(!outputSubnormal) {
          // Case 1: output is normal, carry = 1
          rightShift := (fmt.mBits + 1).U - manLeftShift
        }.otherwise {
          // Case 3: output is subnormal, carry = 1
          rightShift := ((fmt.mBits + 1 - fmt.bias).S -& step2.expMul + manLeftShift.asSInt).asUInt
          expMulAdj := (0 - fmt.bias).S
        }
      }.otherwise {
        // Product in [1, 2).
        expMulAdj := expMulAfterLeftShift
        // expMulAdj = expMulAfterLeftShift, so
        // expMulAdj < eMin  <=>  expMulAfterLeftShift < 1 - bias.
        outputSubnormal := expMulAfterLeftShift < (1 - fmt.bias).S
        when(!outputSubnormal) {
          // Case 2: output is normal, carry = 0
          rightShift := fmt.mBits.U - manLeftShift
        }.otherwise {
          // Case 4: output is subnormal, carry = 0
          rightShift := ((fmt.mBits - fmt.bias).S -& step2.expMul + manLeftShift.asSInt).asUInt
          expMulAdj := (0 - fmt.bias).S
        }
      }

      // One right shift to compute final mantissa and round/sticky bits.
      // resMan: mBits, without the implicit leading one.
      val resMan = (mulPadded >> rightShift)(fmt.mBits - 1, 0)

      // RS: roundBit is the first discarded bit (1/2 LSB); stickyBit is the
      // OR of all remaining discarded bits.  This is sufficient for all five
      // rounding modes.
      val roundBit = Wire(Bool())
      val stickyBit = Wire(Bool())

      // round = mantissa bit (rightShift - 1).
      roundBit := false.B
      for (i <- 0 until (fmt.mBits + 1)) {
        when(rightShift === (i + 1).U) {
          roundBit := mulPadded(i)
        }
      }

      // sticky = all mantissa bits below round
      // (index < rightShift - 1).
      stickyBit := Seq
        .tabulate(fmt.mBits + 1) { i =>
          Mux(rightShift > (i + 1).U, mulPadded(i), false.B)
        }
        .reduce(_ || _)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Set for every exact product below 2^eMin.
      // This is the tininess-before-rounding candidate used in step6.
      val tinyAfterShift = step3.outputSubnormal

      val resManAfterShift = step3.resMan
      val roundBitAfterShift = step3.roundBit
      val stickyBitAfterShift = step3.stickyBit
      val expMulAdjAfterShift = step3.expMulAdj
    }
  }

  val step5 = prefix("step5") {
    new {
      // Decide whether to increment the truncated mantissa.  The increment can
      // carry into the exponent; bits shifted out by the subnormal adjustment
      // are already reflected in the RS bits.
      val increment = Common.roundingLogic(
        io.roundingMode,
        step1.resSign,
        step4.roundBitAfterShift,
        step4.stickyBitAfterShift,
        step4.resManAfterShift(0)
      )
    }
  }

  val step6 = prefix("step6") {
    new {
      // Add the rounding increment; it may carry out of the mantissa
      // (e.g. 11...11 + 1 = 10...00).  Use +& for the extra carry bit.
      // resManAfterPlus: mBits + 1 bits; carryAfterPlus is bit mBits.
      val resManAfterPlus =
        Mux(
          step5.increment,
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
      // resManFinal: mBits; overflow uses all ones for maxFinite.
      val resManFinal = Wire(UInt(fmt.mBits.W))

      // Tininess after rounding.
      //
      // IEEE 754 rounds at the destination precision with an unbounded
      // exponent before testing for tininess.  This is not the same as the
      // coarser subnormal grid used by step4, so decide from step3:
      //
      //   expMulAdj <  eMin - 1: always tiny
      //   expMulAdj >  eMin - 1: never tiny
      //   expMulAdj == eMin - 1: only an all-ones resMan can carry into 2.0
      val tinyAfterRound = Wire(Bool())
      when(step3.expMulAdj < (fmt.eMin - 1).S) {
        // Strictly below half the smallest normal: always tiny.
        tinyAfterRound := true.B
      }.elsewhen(step3.expMulAdj > (fmt.eMin - 1).S) {
        // At or above the smallest normal: never tiny.
        tinyAfterRound := false.B
      }.otherwise {
        // expMulAdj == eMin - 1: only an all-ones significand can carry.
        when(step3.resMan === ((1 << fmt.mBits) - 1).U) {
          // Recompute the increment from step3 RS at normal precision.
          // This is the rounding that can cross into the smallest normal.
          val incrementForTiny = Common.roundingLogic(
            io.roundingMode,
            step1.resSign,
            step3.roundBit,
            step3.stickyBit,
            step3.resMan(0)
          )

          // Increment => carry to 2.0, i.e. the smallest normal, so not
          // tiny.  No increment => the unbounded result is still below the
          // smallest normal, so tiny.
          tinyAfterRound := !incrementForTiny
        }.otherwise {
          // No carry is possible, so the unbounded result remains below the
          // smallest normal.
          tinyAfterRound := true.B
        }
      }

      // Start with all flags clear.
      io.flags := FloatFlags.zero

      // resExp: UInt(eBits).  In the normal/subnormal path this is the
      // biased exponent [0, 2*bias] (fp32: [0, 254]); overflow overrides it
      // with the infinity exponent.
      val resExp = Wire(UInt(fmt.eBits.W))

      // Handle exponent overflow.  Select infinity or the largest finite
      // value from the rounding mode and result sign:
      //   RNE: infinity
      //   RNA: infinity
      //   RUP: +infinity, -maxFinite
      //   RDN: +maxFinite, -infinity
      //   RTZ: maxFinite
      // maxFinite has biased exponent 2^eBits-2 and all-ones mantissa.
      when(expMulAdjAfterPlus > fmt.eMax.S) {
        io.flags.overflow := true.B

        // Overflow result depends on the rounding mode and sign.
        when(io.roundingMode === RoundingMode.RDN) {
          // Toward negative infinity.
          when(step1.resSign === 0.U) {
            // Positive result: maxFinite.
            resExp := fmt.expMaxFinite
            resManFinal := fmt.manMaxFinite
          }.otherwise {
            // Negative result: infinity.
            resExp := fmt.expInf
            resManFinal := fmt.manInf
          }
        }.elsewhen(io.roundingMode === RoundingMode.RUP) {
          // Toward positive infinity.
          when(step1.resSign === 0.U) {
            // Positive result: infinity.
            resExp := fmt.expInf
            resManFinal := fmt.manInf
          }.otherwise {
            // Negative result: maxFinite.
            resExp := fmt.expMaxFinite
            resManFinal := fmt.manMaxFinite
          }
        }.elsewhen(io.roundingMode === RoundingMode.RTZ) {
          // Toward zero: maxFinite.
          resExp := fmt.expMaxFinite
          resManFinal := fmt.manMaxFinite
        }.otherwise {
          // RNE/RNA: infinity.
          resExp := fmt.expInf
          resManFinal := fmt.manInf
        }
      }.otherwise {
        // Convert the unbiased exponent back to the biased field.
        resExp := (expMulAdjAfterPlus + fmt.bias.S).asUInt
        resManFinal := Mux(
          carryAfterPlus,
          0.U,
          resManAfterPlus(fmt.mBits - 1, 0)
        )
      }

      // Select the final result from the special-value cases.  NaN has
      // priority, then infinity, then zero; otherwise use the finite path.
      // Every branch below assigns all three fields.
      // Widths: finalSign 1 bit, finalExp eBits, finalMan mBits.
      val finalSign = Wire(Bool())
      val finalExp = Wire(UInt(fmt.eBits.W))
      val finalMan = Wire(UInt(fmt.mBits.W))
      when(step1.isZeroA) {
        // A is zero.
        when(step1.isInfB || step1.isNaNB) {
          // 0 * infinity, or 0 * NaN: qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid only for infinity (0 * inf) or an sNaN.
          io.flags.invalid := step1.isInfB || step1.isSNaNB
        }.otherwise {
          // 0 * finite, or 0 * zero: signed zero.
          finalSign := step1.resSign
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }
      }.elsewhen(step1.isInfA) {
        // A is infinity.
        when(step1.isZeroB || step1.isNaNB) {
          // infinity * 0, or infinity * NaN: qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid only for zero (inf * 0) or an sNaN.
          io.flags.invalid := step1.isZeroB || step1.isSNaNB
        }.otherwise {
          // infinity * finite, or infinity * infinity: signed infinity.
          finalSign := step1.resSign
          finalExp := fmt.expInf
          finalMan := fmt.manInf
        }
      }.elsewhen(step1.isNaNA) {
        // A is NaN: canonical qNaN.
        finalSign := false.B
        finalExp := fmt.expQNaN
        finalMan := fmt.manQNaN
        // Invalid when A or B is an sNaN.
        io.flags.invalid := step1.isSNaNA || step1.isSNaNB
      }.otherwise {
        // A is finite non-zero.
        when(step1.isZeroB) {
          // finite * zero: signed zero.
          finalSign := step1.resSign
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }.elsewhen(step1.isInfB) {
          // finite * infinity: signed infinity.
          finalSign := step1.resSign
          finalExp := fmt.expInf
          finalMan := fmt.manInf
        }.elsewhen(step1.isNaNB) {
          // finite * NaN: canonical qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid when B is an sNaN.
          io.flags.invalid := step1.isSNaNB
        }.otherwise {
          // Both operands are finite non-zero.
          finalSign := step1.resSign
          finalExp := resExp
          finalMan := resManFinal
          // Inexact when any bit was discarded, or on overflow.
          io.flags.inexact := step4.roundBitAfterShift || step4.stickyBitAfterShift || io.flags.overflow
          // IEEE 754 raises underflow only for a tiny result that is also
          // inexact; an exact subnormal has no underflow.
          when(io.tininessMode === TininessMode.Before) {
            io.flags.underflow := step4.tinyAfterShift && io.flags.inexact
          }.otherwise {
            io.flags.underflow := tinyAfterRound && io.flags.inexact
          }
        }
      }
      io.res := fmt.compose(
        finalSign,
        finalExp,
        finalMan
      )
    }
  }
}
