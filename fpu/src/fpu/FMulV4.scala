package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMul V4: normal, subnormal, zero, infinity, and NaN operands, with five
  * rounding modes.
  *
  * Compared with V3, V4 adds zero/infinity/NaN handling, overflow rounding, and
  * IEEE-754 exception flags. NaNs are canonicalized to a positive quiet NaN;
  * payloads and signs are ignored. Tininess is selected by io.tininessMode.
  *
  * Flag semantics: invalid -- sNaN input or 0 * infinity overflow -- rounded
  * exponent exceeds eMax underflow -- tiny (per io.tininessMode) and inexact
  * inexact -- a discarded bit is non-zero, or overflow divide_by_zero -- always
  * false for multiplication
  */
class FMulV4(val fmt: FloatFmt) extends RawModule {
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

      // Normalize a subnormal mantissa: shift it left until its highest set
      // bit reaches bit mBits.  manLeftShift has log2Ceil(mBits + 1) bits;
      // the logic assigns 0..mBits (fp32: 5 bits, values 0..23).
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
        // resMan: mBits; resExp: SInt(eBits + 2), range
        // [eMin - mBits, eMax] (fp32: 10 bits, [-149, 127]).
        val resMan = (man << manLeftShift)(fmt.mBits, 0)
        // The smallest fp32 subnormal has exponent 1 - bias - mBits, so the
        // result can be that low.  It fits in eBits + 1 signed bits; `-&`
        // keeps eBits + 2 bits.  Zero-extend the shift before converting to
        // SInt; otherwise a shift with the top bit set would be negative.
        val resExp = exp -& manLeftShift.pad(fmt.eBits + 1).asSInt
        (resMan, resExp)
      }

      val (manANormal, expANormal) = normalizeSubnormal(manA, expAUnbiased)
      val (manBNormal, expBNormal) = normalizeSubnormal(manB, expBUnbiased)

      // Use the normalized subnormal mantissa, or restore the implicit leading
      // one for normal inputs.  manAActual is mBits + 1 bits.
      // expAActual is SInt(eBits + 2); normal inputs are in [eMin, eMax],
      // subnormals in [eMin - mBits, eMin].
      val manAActual =
        Mux(isSubnormalA, manANormal, manA + (1 << fmt.mBits).U)
      val expAActual = Mux(isSubnormalA, expANormal, expAUnbiased)
      val manBActual =
        Mux(isSubnormalB, manBNormal, manB + (1 << fmt.mBits).U)
      val expBActual = Mux(isSubnormalB, expBNormal, expBUnbiased)

      // Result sign.
      val resSign = signA ^ signB

      // Start with no exceptions.  The finite-value path in step6 overrides
      // overflow/underflow/inexact; the special-value mux may set invalid.
      io.flags := FloatFlags.zero
    }
  }

  val step2 = prefix("step2") {
    new {
      // Multiply the mantissas (including the hidden one).  mul is 2*mBits + 2
      // bits wide and lies in [2^(2*mBits), 2^(2*mBits + 2)).
      val mul = step1.manAActual * step1.manBActual
      // Unbiased product exponent.  The smallest subnormal input is
      // 2^(1 - bias - mBits), so the product exponent can be as low as
      // 2 * (1 - bias - mBits).  It fits in eBits + 2 signed bits; for fp32
      // the minimum is -298 (10 bits).  Normal inputs use [2*eMin, 2*eMax];
      // subnormal inputs extend the low end to 2*(eMin - mBits).
      val expMul = Wire(SInt((fmt.eBits + 2).W))
      expMul := step1.expAActual +& step1.expBActual
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the product into [1, 2).
      // If the product is in [2, 4), carry is set: shift right by one and
      // increment the exponent.  If it is in [1, 2), the exponent remains.
      //
      // Example with mBits = 2: 1.1b * 1.1b = 10.01b.
      // mul = 0b110 * 0b110 = 0b100100, carry = mul[5] = 1,
      // expMulAdj = expMul + 1.
      val carry = step2.mul(fmt.mBits * 2 + 1)
      // resMan: mBits, without the implicit leading one.
      val resMan = Wire(UInt(fmt.mBits.W))
      // expMulAdj: SInt(eBits + 2).  Normal inputs use [2*eMin, 2*eMax+1];
      // subnormal inputs extend the low end to 2*(eMin - mBits).
      val expMulAdj = Wire(SInt((fmt.eBits + 2).W))

      // RS: roundBit is the first discarded bit (1/2 LSB); stickyBit is the
      // OR of all remaining discarded bits.  This is sufficient for
      // RTZ/RUP/RDN/RNE.
      // carry == 1: resMan = mul[2*mBits : mBits+1] (mBits bits),
      //             round = mul[mBits], sticky = mul[mBits-1 : 0].orR.
      // carry == 0: resMan = mul[2*mBits-1 : mBits] (mBits bits),
      //             round = mul[mBits-1], sticky = mul[mBits-2 : 0].orR.
      val roundBit = Wire(Bool())
      val stickyBit = Wire(Bool())

      when(carry) {
        // Product in [2, 4): drop the leading one and keep the next mBits.
        resMan := step2.mul(fmt.mBits * 2, fmt.mBits + 1)
        roundBit := step2.mul(fmt.mBits)
        stickyBit := step2.mul(fmt.mBits - 1, 0).orR
        expMulAdj := step2.expMul + 1.S
      }.otherwise {
        // Product in [1, 2): keep the leading one and the next mBits.
        resMan := step2.mul(fmt.mBits * 2 - 1, fmt.mBits)
        roundBit := step2.mul(fmt.mBits - 1)
        stickyBit := step2.mul(fmt.mBits - 2, 0).orR
        expMulAdj := step2.expMul
      }
    }
  }

  val step4 = prefix("step4") {
    new {
      // If the exact product is below the normal range, right-shift the
      // mantissa and derive new RS bits.
      //
      // The shift is eMin - expMulAdj.  Since expAActual >= eMin - mBits,
      // the shift is at most 2*mBits + bias - 1; all mantissa bits may be
      // shifted out.
      // resManAfterShift: mBits; expMulAdjAfterShift: SInt(eBits + 1).
      // Supported results: expMulAdjAfterShift in [-bias, eMax]
      // (fp32: [-127, 127]).
      val resManAfterShift = Wire(UInt(fmt.mBits.W))
      val expMulAdjAfterShift = Wire(SInt((1 + fmt.eBits).W))
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      // Set when the leading one is shifted past mBits; this is consumed by
      // the tininess logic in step6.
      val underflowAfterShift = WireDefault(false.B)

      // True when the exact product is below 2^eMin.  Rounding may still
      // produce the smallest normal.
      val outputSubnormal = step3.expMulAdj < (1 - fmt.bias).S
      when(outputSubnormal) {
        // rightShift: SInt(eBits + 2), range [1, 2*mBits + bias - 1]
        // (fp32: [1, 172]).
        val rightShift = (1 - fmt.bias).S - step3.expMulAdj
        // Include the implicit leading one; it can become round or sticky.
        // resManWithLeadingOne: mBits + 1 bits.
        val resManWithLeadingOne = step3.resMan + (1 << fmt.mBits).U
        resManAfterShift := resManWithLeadingOne >> rightShift.asUInt

        // Tininess-before-rounding candidate: report underflow if within subnormal range.
        underflowAfterShift := true.B

        // round = mantissa bit (rightShift - 1).
        roundBitAfterShift := false.B
        for (i <- 0 until (fmt.mBits + 1)) {
          when(rightShift === (i + 1).S) {
            roundBitAfterShift := resManWithLeadingOne(i)
          }
        }

        // sticky = old round/sticky | all mantissa bits below round
        // (index < rightShift - 1).
        stickyBitAfterShift := step3.stickyBit | step3.roundBit | (Seq
          .tabulate(fmt.mBits + 1) { i =>
            Mux(rightShift > (i + 1).S, resManWithLeadingOne(i), false.B)
          })
          .reduce(_ || _)

        // A subnormal result uses unbiased exponent -bias (biased field 0).
        expMulAdjAfterShift := (0 - fmt.bias).S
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
      // carry into the exponent; the bits shifted out by the subnormal
      // adjustment are already reflected in the RS bits.
      // All dropped bits are zero.
      val allZero =
        !step4.roundBitAfterShift && !step4.stickyBitAfterShift
      // Exactly 1/2 LSB.
      val exactHalf =
        step4.roundBitAfterShift && !step4.stickyBitAfterShift
      // Below 1/2 LSB.
      val lessThanHalf = !step4.roundBitAfterShift

      // Rounding increment.
      val plusOne = Wire(Bool())
      when(io.roundingMode === RoundingMode.RDN) {
        // Toward negative infinity.
        when(step1.resSign === 0.U) {
          // Positive result: truncate.
          plusOne := false.B
        }.otherwise {
          // Negative result: increment if any dropped bit is set.
          plusOne := !allZero
        }
      }.elsewhen(io.roundingMode === RoundingMode.RUP) {
        // Toward positive infinity.
        when(step1.resSign === 0.U) {
          // Positive result: increment if any dropped bit is set.
          plusOne := !allZero
        }.otherwise {
          // Negative result: truncate.
          plusOne := false.B
        }
      }.elsewhen(io.roundingMode === RoundingMode.RTZ) {
        // Toward zero: truncate.
        plusOne := false.B
      }.elsewhen(io.roundingMode === RoundingMode.RNA) {
        // Round to nearest, ties away from zero: increment at or above half.
        when(lessThanHalf) {
          plusOne := false.B
        }.otherwise {
          plusOne := true.B
        }
      }.otherwise {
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

  val step6 = prefix("step6") {
    new {
      // Add the rounding increment; it may carry out of the mantissa
      // (e.g. 11...11 + 1 = 10...00).  Use +& for the extra carry bit.
      // resManAfterPlus: mBits + 1 bits; carryAfterPlus is bit mBits.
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
      // resManFinal: mBits; overflow uses all ones for maxFinite.
      val resManFinal = Wire(UInt(fmt.mBits.W))

      // Tininess-after-rounding candidate: if rounding increments the significand,
      // the result may be the
      // smallest normal instead of a subnormal and underflow should not be reported.
      // Beware: the rounding is computed as if the subnormal is normal, i.e. the precision has one extra bit.
      // So, we need to re-round based on values from step3 instead of step4
      val underflowAfterRound = Wire(Bool())
      // Case 1: strictly smaller than 2^(eMin - 1), always underflow
      when(step3.expMulAdj < (fmt.eMin - 1).S) {
        underflowAfterRound := true.B
      }.elsewhen(step3.expMulAdj > (fmt.eMin - 1).S) {
        // Case 2: strictly larger than 2^(eMin - 1), never underflow
        underflowAfterRound := false.B
      }.otherwise {
        // Case 3: exp is eMin - 1, check mantissa
        when(step3.resMan === ((1 << fmt.mBits) - 1).U) {
          // Case 3a: mantissa is all zeros, possibly round up to smallest normal number
          // This time, we need to round again, according to round/sticky bits from step3

          // All dropped bits are zero.
          val allZeroForUnderflow =
            !step3.roundBit && !step3.stickyBit
          // Exactly 1/2 LSB.
          val exactHalfForUnderflow =
            step3.roundBit && !step3.stickyBit
          // Below 1/2 LSB.
          val lessThanHalfForUnderflow = !step3.roundBit
          val plusOneForUnderflow = Wire(Bool())
          when(io.roundingMode === RoundingMode.RDN) {
            // Toward negative infinity.
            when(step1.resSign === 0.U) {
              // Positive result: truncate.
              plusOneForUnderflow := false.B
            }.otherwise {
              // Negative result: increment if any dropped bit is set.
              plusOneForUnderflow := !allZeroForUnderflow
            }
          }.elsewhen(io.roundingMode === RoundingMode.RUP) {
            // Toward positive infinity.
            when(step1.resSign === 0.U) {
              // Positive result: increment if any dropped bit is set.
              plusOneForUnderflow := !allZeroForUnderflow
            }.otherwise {
              // Negative result: truncate.
              plusOneForUnderflow := false.B
            }
          }.elsewhen(io.roundingMode === RoundingMode.RTZ) {
            // Toward zero: truncate.
            plusOneForUnderflow := false.B
          }.elsewhen(io.roundingMode === RoundingMode.RNA) {
            // Round to nearest, ties away from zero: increment at or above half.
            when(lessThanHalfForUnderflow) {
              plusOneForUnderflow := false.B
            }.otherwise {
              plusOneForUnderflow := true.B
            }
          }.otherwise {
            // Round to nearest, ties to even.
            // Case 1: below half: truncate.
            when(lessThanHalfForUnderflow) {
              plusOneForUnderflow := false.B
            }.elsewhen(exactHalfForUnderflow) {
              // Case 2: exact half: keep even, increment if odd.
              // LSB must be odd here: mantissa is all ones.
              // LSB odd: increment.
              plusOneForUnderflow := true.B
            }.otherwise {
              // Case 3: above half: increment.
              plusOneForUnderflow := true.B
            }
          }

          // If plusOneForUnderflow, it is rounded to the smallest normal, so no overflow
          // Otherwise, it is underflow.
          underflowAfterRound := !plusOneForUnderflow
        }.otherwise {
          // Case 3b: mantissa is not all zero, always underflow
          underflowAfterRound := true.B
        }
      }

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
        // Add the bias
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
        // if A is zero
        when(step1.isInfB || step1.isNaNB) {
          // if B is infinity/NaN, result is qNaN
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // invalid operation for 0 * inf or sNaN
          io.flags.invalid := step1.isInfB || step1.isSNaNB
        }.otherwise {
          // otherwise, result is zero
          finalSign := step1.resSign
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }
      }.elsewhen(step1.isInfA) {
        // if A is infinity
        when(step1.isZeroB || step1.isNaNB) {
          // if B is zero/NaN, result is qNaN
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid for inf * 0 or when B is an sNaN.
          io.flags.invalid := step1.isZeroB || step1.isSNaNB
        }.otherwise {
          // otherwise, result is inf
          finalSign := step1.resSign
          finalExp := fmt.expInf
          finalMan := fmt.manInf
        }
      }.elsewhen(step1.isNaNA) {
        // if A is NaN
        // result is qNaN
        finalSign := false.B
        finalExp := fmt.expQNaN
        finalMan := fmt.manQNaN
        // Invalid when A or B is an sNaN.
        io.flags.invalid := step1.isSNaNA || step1.isSNaNB
      }.otherwise {
        // if A is normal/subnormal
        when(step1.isZeroB) {
          // if B is zero, result is zero
          finalSign := step1.resSign
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }.elsewhen(step1.isInfB) {
          // if B is infinity, result is infinity
          finalSign := step1.resSign
          finalExp := fmt.expInf
          finalMan := fmt.manInf
        }.elsewhen(step1.isNaNB) {
          // if B is NaN, result is qNaN
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid when B is an sNaN.
          io.flags.invalid := step1.isSNaNB
        }.otherwise {
          // if B is normal/subnormal
          finalSign := step1.resSign
          finalExp := resExp
          finalMan := resManFinal
          // Inexact when the round/sticky bits are non-zero, or overflow.
          io.flags.inexact := step4.roundBitAfterShift || step4.stickyBitAfterShift || io.flags.overflow
          // Report underflow according to the selected tininess mode.
          // According to the standard, do not raise underflow if exact.
          when(io.tininessMode === TininessMode.Before) {
            io.flags.underflow := step4.underflowAfterShift && io.flags.inexact
          }.otherwise {
            io.flags.underflow := underflowAfterRound && io.flags.inexact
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
