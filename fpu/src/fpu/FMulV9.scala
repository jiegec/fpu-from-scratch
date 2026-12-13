package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMul V9: normal, subnormal, zero, infinity, and NaN operands, with five
  * rounding modes.
  *
  * V9 places the mantissa with a single variable shift, so the left shift that
  * normalizes a subnormal input never has to be materialized:
  *
  *   - carry is a single bit selected from the unshifted product, because the
  *     normalized product's MSB is either at 2^(mBits+i) or 2^(mBits+i+1),
  *     where 2^i is the MSB of the (single) subnormal significand;
  *   - appending mBits zeros to the product, i.e. lifting it by mBits, lets a
  *     single right shift place the mantissa and drop the round/sticky bits,
  *     with the subnormal normalization folded into that shift amount;
  *   - the same shift also yields the rounding one bit finer, which is what
  *     tininess after rounding has to use.
  */
class FMulV9(val fmt: FloatFmt) extends RawModule {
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
      // Unbiased exponent: field - bias, plus one for a subnormal operand
      // (whose field is zero but which uses 1 - bias).  Adding the flag costs
      // less on the path than muxing between two constant-offset results.
      val expAUnbiased = Wire(SInt(fmt.eBits.W))
      expAUnbiased := (expA +& isSubnormalA.asUInt).asSInt - fmt.bias.S
      val expBUnbiased = Wire(SInt(fmt.eBits.W))
      expBUnbiased := (expB +& isSubnormalB.asUInt).asSInt - fmt.bias.S

      // Select the subnormal mantissa whose leading zeros determine the
      // exponent correction.  If both operands are subnormal, the result is
      // already known to be zero or the smallest subnormal, so one operand is
      // sufficient for the main datapath.  manSubnormal is mBits wide.
      val manSubnormal = Mux(isSubnormalA, manA, manB)

      // Keep the subnormal mantissa unnormalized; for normal inputs, restore
      // the hidden leading one.  manAActual is mBits + 1 bits wide, and the
      // hidden one is just the new top bit, so no adder is needed.
      val manAActual = Cat(!isSubnormalA, manA)
      val manBActual = Cat(!isSubnormalB, manB)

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
      // Normal x subnormal: the subnormal significand is left unnormalized,
      // so the product is scaled down by 2^manLeftShift.
      // The left shift that normalizes it is never materialized: both carry
      // and the right shift amount are derived from the unshifted product, so
      // step4 can place the mantissa with a single right shift.
      val carry = Wire(Bool())

      // manLeftShift is the number of left shifts needed to move the highest
      // set bit of manSubnormal to bit mBits.  The same value is subtracted
      // from the product exponent instead of shifting the product left.
      val manLeftShift = WireInit(0.U(log2Ceil(fmt.mBits + 1).W))

      // A normal x subnormal product can be as small as
      // 2^(2*eMin - mBits), so keep one extra exponent bit.
      val expMulAfterLeftShift = Wire(SInt((fmt.eBits + 2).W))
      when(step1.isSubnormalA || step1.isSubnormalB) {
        // Both manLeftShift and carry follow from the highest set bit of the
        // subnormal significand, at 2^i: after the normalization it has its
        // MSB at 2^mBits, the normal operand has its MSB at 2^mBits too, so
        // the product's MSB is at 2^(mBits + i) or 2^(mBits + i + 1).
        // carry is the upper of the two, i.e. bit mBits + i + 1 of the
        // unshifted product; selecting it needs no shift at all.
        // The last matching assignment wins, so the highest set bit decides.
        carry := false.B
        for (i <- 0 until fmt.mBits) {
          when(step1.manSubnormal(i) === 1.U) {
            manLeftShift := (fmt.mBits - i).U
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

      // Normalize the product into [1, 2).  If the product is in [2, 4),
      // carry is set: the exponent gains one and the mantissa is shifted
      // right by one more.
      // Example with mBits = 2: 1.1b * 1.1b = 10.01b,
      // mul = 0b110 * 0b110 = 0b100100, carry = mul[5] = 1, expMulAdj = 1.

      // The product is not lifted: the shift amounts below assume a product
      // shifted up by mBits (which is what normalizing the subnormal input
      // would have done), so step4 shifts by mBits less instead of widening
      // the shifter input by mBits.
      // expMulAdj: SInt(eBits + 2).  Normal x normal products use
      // [2*eMin, 2*eMax + 1]; normal x subnormal products extend the low end
      // to 2*eMin - mBits.
      val expMulAdj = Wire(SInt((fmt.eBits + 2).W))

      // expMul + bias, i.e. the biased exponent before the normalization and
      // rounding fixes.  It is ready before the product, so step4/step6 only
      // have to subtract manLeftShift and add the two carry bits.
      val expMulBiased = Wire(SInt((fmt.eBits + 2).W))
      expMulBiased := step2.expMul + fmt.bias.S

      // The right shift amount follows from where the result LSB must land:
      // the result mantissa sits in bits [mBits-1, 0] of mul >> R and has LSB
      // weight 2^(expMul - 2*mBits + R).
      //
      // Normal result: expMulAdj = expMul - manLeftShift + carry and the LSB
      // must have weight 2^(expMulAdj - mBits), hence
      //   R = mBits + carry - manLeftShift.
      // Subnormal result: the LSB weight is fixed at 2^(eMin - mBits) and
      // expMulAdj is forced to -bias, hence
      //   R = mBits + 1 - bias - expMul.
      //
      // Only the normal result depends on carry, and it does so by exactly one
      // bit.  So the shift itself is done without carry (R0 below, known from
      // the exponents and manLeftShift alone, i.e. long before the product),
      // and the carry case takes the shifted value one bit lower in step4.
      // Number of right shifts.  The largest value is
      // 2*mBits + 1 - bias - 2*(1 - bias) = 2*mBits + bias - 1, i.e. one bit
      // wider than the biased exponent field.
      val rightShift = Wire(UInt((fmt.eBits + 1).W))

      // mBits + 1 - bias - expMul, the right shift of a subnormal result.
      // It only matters when the product is below eMin; the subtraction wraps
      // otherwise and the value is unused.
      val subnormalRightShift =
        (fmt.mBits + 1 - fmt.bias).S((fmt.eBits + 2).W) -&
          step2.expMul.pad(fmt.eBits + 2).asSInt

      val outputSubnormal = Wire(Bool())
      when(carry) {
        // Product in [2, 4).
        expMulAdj := expMulAfterLeftShift + 1.S
        // expMulAdj = expMulAfterLeftShift + 1, so
        // expMulAdj < eMin  <=>  expMulAfterLeftShift < -bias.
        outputSubnormal := expMulAfterLeftShift < (-fmt.bias).S
      }.otherwise {
        // Product in [1, 2).
        expMulAdj := expMulAfterLeftShift
        // expMulAdj = expMulAfterLeftShift, so
        // expMulAdj < eMin  <=>  expMulAfterLeftShift < 1 - bias.
        outputSubnormal := expMulAfterLeftShift < (1 - fmt.bias).S
      }

      // Shift amount without the carry adjustment.  The product is not lifted
      // by mBits, so both amounts are mBits smaller than the ones above.
      when(outputSubnormal) {
        rightShift := subnormalRightShift.asUInt
      }.otherwise {
        rightShift := fmt.mBits.U - manLeftShift
      }

      // Set when the normalized (carry = 1) product is one bit further up than
      // the shift above assumed.  A subnormal result does not depend on carry:
      // its exponent is forced, so only the normal case is affected.
      val shiftOne = carry && !outputSubnormal
    }
  }

  val step4 = prefix("step4") {
    new {
      // Set for every exact product below 2^eMin.
      // This is the tininess-before-rounding candidate used in step6.
      val tinyAfterShift = step3.outputSubnormal

      // The single right shift: it places the mantissa with the subnormal
      // adjustment already applied and drops everything below it.
      val shifted = step2.mul >> step3.rightShift

      // resManAfterShift: mBits, without the implicit leading one.
      val resManAfterShift =
        Mux(
          step3.shiftOne,
          shifted(fmt.mBits, 1),
          shifted(fmt.mBits - 1, 0)
        )

      // RS: roundBit is the first discarded bit (1/2 LSB); sticky is the OR of
      // all remaining discarded bits.  This is sufficient for all five
      // rounding modes.
      //
      // round = mantissa bit (rightShift - 1).
      val roundBitNoShiftOne = Wire(Bool())
      roundBitNoShiftOne := false.B
      for (i <- 0 until (2 * fmt.mBits + 2)) {
        when(step3.rightShift === (i + 1).U) {
          roundBitNoShiftOne := step2.mul(i)
        }
      }
      // One bit further up when the shift is one bit more.
      val roundBitAfterShift =
        Mux(step3.shiftOne, shifted(0), roundBitNoShiftOne)

      // sticky = all mantissa bits below round (index < step3.rightShift - 1).
      val stickyNoShiftOne = (0 until (2 * fmt.mBits + 2))
        .map { i => Mux(step3.rightShift > (i + 1).U, step2.mul(i), false.B) }
        .reduce(_ || _)
      // With the shift one bit more, the round bit joins the sticky.
      val stickyBitAfterShift =
        Mux(
          step3.shiftOne,
          stickyNoShiftOne | roundBitNoShiftOne,
          stickyNoShiftOne
        )

      // The same rounding one bit finer, i.e. at the unbounded exponent.
      // Tininess after rounding needs it because IEEE 754 rounds at the
      // destination precision before testing for tininess, which is finer than
      // the subnormal grid above.  It is only used when the product sits
      // exactly half a step below the smallest normal, where shiftOne is clear
      // and the shift amount already is the finer one.
      //
      // round = mantissa bit (rightShift - 2).
      val roundBitForTiny = Wire(Bool())
      roundBitForTiny := false.B
      for (i <- 0 until (2 * fmt.mBits + 2)) {
        when(step3.rightShift === (i + 2).U) {
          roundBitForTiny := step2.mul(i)
        }
      }
      // sticky = all mantissa bits below roundForTiny
      // (index < step3.rightShift - 2).
      val stickyBitForTiny = (0 until (2 * fmt.mBits + 2))
        .map { i => Mux(step3.rightShift > (i + 2).U, step2.mul(i), false.B) }
        .reduce(_ || _)
      // The mantissa with the shift one less.  Its window is at most one bit
      // below the output one, i.e. i = step3.rightShift - 1 <= mBits - 1.
      val resManForTiny = Wire(UInt(fmt.mBits.W))
      resManForTiny := 0.U
      for (i <- 0 until (fmt.mBits + 2)) {
        when(step3.rightShift === (i + 1).U) {
          resManForTiny := step2.mul(i + fmt.mBits - 1, i)
        }
      }

      // A subnormal result always has biased exponent 0.  step3.expMulAdj
      // keeps the exact unbiased exponent so that step6 can still compare it
      // against eMin - 1 for tininess after rounding.
      val expMulAdjAfterShift =
        Mux(step3.outputSubnormal, (0 - fmt.bias).S, step3.expMulAdj)

      // Biased result exponent before the rounding carry: field 0 for a
      // subnormal result, expMul - manLeftShift + carry + bias otherwise.
      val resExpBase = Wire(SInt((fmt.eBits + 2).W))
      resExpBase := Mux(
        step3.outputSubnormal,
        0.S,
        step3.expMulBiased - step3.manLeftShift
          .pad(fmt.eBits + 2)
          .asSInt + Mux(step3.carry, 1.S, 0.S)
      )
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
      val step6_carryAfterPlus = Mux(carryAfterPlus, 1.S, 0.S)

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
        // expMulAdj == eMin - 1: only an all-ones significand can carry into
        // 2.0.  IEEE 754 rounds at the unbounded exponent before testing for
        // tininess, i.e. one bit finer than the subnormal grid, so use
        // resManForTiny and friends instead of the mantissa above; rounding on
        // the subnormal grid would round a tie up to the smallest normal and
        // report the result as not tiny.
        when(step4.resManForTiny === ((1 << fmt.mBits) - 1).U) {
          // Recompute the increment at that finer precision.  This is the
          // rounding that can cross into the smallest normal.
          val incrementForTiny = Common.roundingLogic(
            io.roundingMode,
            step1.resSign,
            step4.roundBitForTiny,
            step4.stickyBitForTiny,
            step4.resManForTiny(0)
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
        // The biased exponent is precomputed; only the rounding carry is left.
        resExp := (step4.resExpBase + step6_carryAfterPlus).asUInt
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
