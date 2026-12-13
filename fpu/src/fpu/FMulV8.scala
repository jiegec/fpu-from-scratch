package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMul V8: normal, subnormal, zero, infinity, and NaN operands, with five
  * rounding modes.
  *
  * V8 carries the product exponent in biased form instead of unbiased form.
  * An operand's biased exponent is its field, or 1 (eMin) when the field is
  * zero, and the product exponent keeps the bias added, so:
  *   - the product exponent is expABiased + expBBiased - bias;
  *   - the subnormal-output test becomes a comparison against 1
  *     (biased eMin) and the right shift amount against 0;
  *   - a subnormal result uses biased exponent 0 and the final result
  *     exponent no longer needs re-biasing.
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

      // Use isSubnormalOrZeroA instead of isSubnormalA has better timing: only need to check against exp, not man
      // Also useful when zero is not considered and subnormal must be detected.
      val isSubnormalOrZeroA = expA === 0.U
      val isSubnormalOrZeroB = expB === 0.U

      // Biased exponent of the operand: the exponent field, except that a
      // zero field (subnormal or zero) uses eMin = 1 - bias, whose biased
      // value is 1.
      // expABiased/expBBiased: UInt(eBits); range [1, 2 * bias].
      val expABiased = expA + isSubnormalOrZeroA
      val expBBiased = expB + isSubnormalOrZeroB

      // Select the subnormal mantissa whose leading zeros determine the
      // exponent correction.  If both operands are subnormal, the result is
      // already known to be zero or the smallest subnormal, so one operand is
      // sufficient for the main datapath.  manSubnormal is mBits wide.
      val manSubnormal = Mux(isSubnormalA, manA, manB)
      // manLeftShift is the number of left shifts needed to move the highest
      // set bit of manSubnormal to bit mBits.  The same value is subtracted
      // from the product exponent after the product is shifted left.
      // range: [0, mBits]
      val manLeftShift = WireInit(0.U(log2Ceil(fmt.mBits + 1).W))
      for (i <- 0 until fmt.mBits) {
        when(manSubnormal(i) === 1.U) {
          // The last matching assignment wins, so the highest set bit
          // determines the shift: bit i moves to bit mBits after shifting by
          // mBits - i.
          manLeftShift := (fmt.mBits - i).U
        }
      }

      // Keep the subnormal mantissa unnormalized; for normal inputs, restore
      // the hidden leading one.  manAActual is mBits + 1 bits wide.
      val manAActual = Cat(!isSubnormalOrZeroA, manA)
      val manBActual = Cat(!isSubnormalOrZeroB, manB)

      // Result sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Multiply the mantissas (including the hidden one).  mul is 2 * mBits +
      // 2 bits wide and lies in [2^mBits, 2^(2*mBits + 2)).
      val mul = step1.manAActual * step1.manBActual
      // Biased product exponent.  Both biased exponents are eBits wide;
      // use +& to preserve the extra carry bit. Subtract bias to drop the extra bias added.
      // So expMul is bias larger than the actual exponent.
      // range: [2 - bias, 3 * bias]
      val expMul = Wire(SInt((fmt.eBits + 2).W))
      expMul := (step1.expABiased +& step1.expBBiased)
        .pad(fmt.eBits + 2)
        .asSInt - fmt.bias.S
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normal x normal: the product is in [1, 4) x 2^(expA + expB).
      // Normal x subnormal: the unnormalized subnormal significand scales the
      // product down by 2^manLeftShift, so the product is shifted left by
      // manLeftShift and the exponent is corrected by the same amount.
      val mulLeftShifted = Wire(UInt((fmt.mBits * 2 + 2).W))
      // A normal x subnormal product can be as small as
      // 2^(2*eMin - mBits), i.e. a biased exponent of 2 - mBits, so the
      // product exponent needs the sign bit of eBits + 2 bits.
      // range: [2 - bias - mBits, 3 * bias]
      val expMulAfterLeftShift = Wire(SInt((fmt.eBits + 2).W))
      when(step1.isSubnormalA || step1.isSubnormalB) {
        mulLeftShifted := step2.mul << step1.manLeftShift
        // manLeftShift is unsigned; zero-extend it before converting to
        // SInt so the shift amount is treated as a positive value.
        expMulAfterLeftShift := step2.expMul.asSInt -% step1.manLeftShift
          .pad(fmt.eBits + 2)
          .asSInt
      }.otherwise {
        mulLeftShifted := step2.mul
        expMulAfterLeftShift := step2.expMul
      }

      // Next, normalize the product from [1, 4) to [1, 2).  If the product
      // is in [2, 4), carry is set: shift right by one and increment the
      // exponent.  If it is in [1, 2), the exponent is unchanged.
      // Example with mBits = 2: 1.1b * 1.1b = 10.01b.
      // mul = 0b110 * 0b110 = 0b100100, carry = mul[5] = 1,
      // expMulAdj = expMul + 1.

      val carry = mulLeftShifted(fmt.mBits * 2 + 1)
      // resMan: mBits, without the implicit leading one.
      val resMan = Wire(UInt(fmt.mBits.W))
      // expMulAdj: SInt(eBits + 2), biased.  Normal x normal products use
      // [2 - bias, 3 * bias + 1] (the top end is the overflow region);
      // normal x subnormal products extend the low end to 2 - bias - mBits.
      val expMulAdj = Wire(SInt((fmt.eBits + 2).W))

      // RS: roundBit is the first discarded bit (1/2 LSB); stickyBit is the
      // OR of all remaining discarded bits.  This is sufficient for all five
      // rounding modes.
      // carry == 1: resMan = mul[2*mBits : mBits+1] (mBits bits),
      //             round = mul[mBits], sticky = mul[mBits-1 : 0].orR.
      // carry == 0: resMan = mul[2*mBits-1 : mBits] (mBits bits),
      //             round = mul[mBits-1], sticky = mul[mBits-2 : 0].orR.
      val roundBit = Wire(Bool())
      val stickyBit = Wire(Bool())

      // Compute the subnormal decision and shift amount here, in parallel
      // with the product normalization.  The subnormal result is provisional
      // because rounding may still promote it to the smallest normal.
      // expMulAdj is biased, so a subnormal result is expMulAdj < 1.
      val outputSubnormal = Wire(Bool())
      // Number of right shifts for a subnormal result:
      // eMin - expMulAdj + bias = 1 - expMulAdj.
      // Range: [1, mBits + bias - 1] (fp32: [1, 149]).
      val rightShift = Wire(UInt(fmt.eBits.W))

      when(carry) {
        // Product in [2, 4): drop the leading one and keep the next mBits.
        resMan := mulLeftShifted(fmt.mBits * 2, fmt.mBits + 1)
        roundBit := mulLeftShifted(fmt.mBits)
        stickyBit := mulLeftShifted(fmt.mBits - 1, 0).orR
        expMulAdj := expMulAfterLeftShift + 1.S
        // expMulAdj = expMulAfterLeftShift + 1, so
        // expMulAdj < 1  <=>  expMulAfterLeftShift < 0.
        outputSubnormal := expMulAfterLeftShift < 0.S
        // rightShift = 1 - expMulAdj
        //            = 1 - (expMulAfterLeftShift + 1)
        //            = -expMulAfterLeftShift.
        rightShift := (0.S - expMulAfterLeftShift).asUInt
      }.otherwise {
        // Product in [1, 2): keep the leading one and the next mBits.
        resMan := mulLeftShifted(fmt.mBits * 2 - 1, fmt.mBits)
        roundBit := mulLeftShifted(fmt.mBits - 1)
        stickyBit := mulLeftShifted(fmt.mBits - 2, 0).orR
        expMulAdj := expMulAfterLeftShift
        // expMulAdj = expMulAfterLeftShift, so
        // expMulAdj < 1  <=>  expMulAfterLeftShift < 1.
        outputSubnormal := expMulAfterLeftShift < 1.S
        // rightShift = 1 - expMulAdj
        //            = 1 - expMulAfterLeftShift.
        rightShift := (1.S - expMulAfterLeftShift).asUInt
      }
    }
  }

  val step4 = prefix("step4") {
    new {
      // If the exact product is below the normal range, right-shift the
      // mantissa and derive new RS bits.
      //
      // The shift is eMin - expMulAdj + bias = 1 - expMulAdj.  Since the
      // smallest biased product exponent is 2 - bias - mBits, the shift is at
      // most mBits + bias - 1; all mantissa bits may be shifted out.
      // resManAfterShift: mBits; expMulAdjAfterShift: SInt(eBits + 2), the
      // biased exponent, so it has to hold up to 3 * bias + 1 before the
      // overflow check (a product may still need the +1 of the carry).
      // Supported results: expMulAdjAfterShift in [0, 2 * bias]
      // (fp32: [0, 254]).
      val resManAfterShift = Wire(UInt(fmt.mBits.W))
      val expMulAdjAfterShift = Wire(SInt((fmt.eBits + 2).W))
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      // Set for every exact product below 2^eMin.
      // This is the tininess-before-rounding candidate used in step6.
      val tinyAfterShift = WireDefault(false.B)

      // Handle a provisional subnormal result from step3.  Rounding may
      // still promote it to the smallest normal.
      when(step3.outputSubnormal) {
        // Include the implicit leading one; it can become round or sticky.
        // resManWithLeadingOne: mBits + 1 bits.
        val resManWithLeadingOne = step3.resMan + (1 << fmt.mBits).U
        resManAfterShift := resManWithLeadingOne >> step3.rightShift

        // The exact product is below 2^eMin; rounding may still promote it
        // to the smallest normal.
        tinyAfterShift := true.B

        // round = mantissa bit (rightShift - 1).
        roundBitAfterShift := false.B
        for (i <- 0 until (fmt.mBits + 1)) {
          when(step3.rightShift === (i + 1).U) {
            roundBitAfterShift := resManWithLeadingOne(i)
          }
        }

        // sticky = old round/sticky | all mantissa bits below round
        // (index < rightShift - 1).
        stickyBitAfterShift := step3.stickyBit | step3.roundBit | (Seq
          .tabulate(fmt.mBits + 1) { i =>
            Mux(step3.rightShift > (i + 1).U, resManWithLeadingOne(i), false.B)
          })
          .reduce(_ || _)

        // A subnormal result uses biased exponent 0.
        expMulAdjAfterShift := 0.S
      }.otherwise {
        // Normal result: keep the product and its RS.
        resManAfterShift := step3.resMan
        roundBitAfterShift := step3.roundBit
        stickyBitAfterShift := step3.stickyBit
        expMulAdjAfterShift := step3.expMulAdj
      }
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
      // coarser subnormal grid used by step4, so decide from step3.  eMin - 1
      // is 0 in the biased exponent used here:
      //
      //   expMulAdj <  0: always tiny
      //   expMulAdj >  0: never tiny
      //   expMulAdj == 0: only an all-ones resMan can carry into 2.0
      val tinyAfterRound = Wire(Bool())
      when(step3.expMulAdj < 0.S) {
        // Strictly below half the smallest normal: always tiny.
        tinyAfterRound := true.B
      }.elsewhen(step3.expMulAdj > 0.S) {
        // At or above the smallest normal: never tiny.
        tinyAfterRound := false.B
      }.otherwise {
        // expMulAdj == 0: only an all-ones significand can carry.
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
      // eMax has biased exponent 2 * bias - 1; anything above it overflows.
      val overflow = expMulAdjAfterPlus > (fmt.eMax + fmt.bias).S
      when(overflow) {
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
        // expMulAdjAfterPlus is already the biased exponent field.
        resExp := expMulAdjAfterPlus.asUInt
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
          // Overflow when the rounded exponent is above eMax.
          io.flags.overflow := overflow
          // Inexact when any bit was discarded, or on overflow.
          io.flags.inexact := step4.roundBitAfterShift || step4.stickyBitAfterShift || overflow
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
