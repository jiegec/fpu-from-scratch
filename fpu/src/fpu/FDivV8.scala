package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FDiv V8: divider for normal, subnormal, zero, infinity, and NaN operands,
  * with five rounding modes.
  *
  * V8 uses radix-4 SRT division with quotient digits {-2, -1, 0, +1, +2}.
  * A redundant quotient digit is selected from the partial remainder so the
  * residual stays bounded without restoring it; the signed-digit quotient is
  * converted to the ordinary binary quotient before rounding.  NaNs are
  * canonicalized to a positive quiet NaN; payloads and signs are ignored.
  *
  * Flags:
  *
  * {{{
  * invalid        -- sNaN input, 0 / 0, or infinity / infinity
  * divide_by_zero -- finite non-zero / zero
  * overflow       -- rounded exponent exceeds eMax
  * underflow      -- tiny (per io.tininessMode) and inexact
  * inexact        -- a discarded bit is non-zero, or overflow
  * }}}
  */
class FDivV8(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FDivIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Extract the sign, biased exponent, and fraction fields.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Classify the operands; special values are selected in step 6.
      val (isZeroA, isSubnormalA, isInfA, isNaNA, isQNaNA, isSNaNA) =
        fmt.classify(expA, manA)
      val (isZeroB, isSubnormalB, isInfB, isNaNB, isQNaNB, isSNaNB) =
        fmt.classify(expB, manB)

      // Convert the exponent field to an unbiased exponent. Subnormals use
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
      // bit reaches bit mBits. manLeftShift has log2Ceil(mBits + 1) bits;
      // the logic assigns 0..mBits (fp32: 5 bits, values 0..23).
      def normalizeSubnormal(man: UInt, exp: SInt): (UInt, SInt) = {
        val manLeftShift = WireInit(0.U(log2Ceil(fmt.mBits + 1).W))
        for (i <- 0 until fmt.mBits) {
          when(man(i) === 1.U) {
            // Later assignments win, so the highest set bit determines the
            // shift. Bit i moves to bit mBits after shifting by mBits - i.
            manLeftShift := (fmt.mBits - i).U
          }
        }

        // Normalize the mantissa and adjust the exponent.
        // resMan: mBits + 1; resExp: SInt(eBits + 1), range
        // [eMin - mBits, eMin].
        val resMan = (man << manLeftShift)(fmt.mBits, 0)
        // The smallest fp32 subnormal is 1 - bias - mBits = -149, which fits
        // eBits + 1 signed bits. Zero-extend to eBits + 1 bits first, so the
        // subtraction itself cannot overflow.
        val resExp = exp - manLeftShift.pad(fmt.eBits + 1).asSInt
        (resMan, resExp)
      }

      val (manANormal, expANormal) = normalizeSubnormal(manA, expAUnbiased)
      val (manBNormal, expBNormal) = normalizeSubnormal(manB, expBUnbiased)

      // Use the normalized subnormal mantissa, or restore the implicit leading
      // one for normal inputs. manAActual/manBActual are mBits + 1 bits.
      // expAActual/expBActual are SInt(eBits + 1); normal inputs are in
      // [eMin, eMax], subnormals in [eMin - mBits, eMin].
      val manAActual =
        Mux(isSubnormalA, manANormal, manA + (BigInt(1) << fmt.mBits).U)
      val expAActual = Mux(isSubnormalA, expANormal, expAUnbiased)
      val manBActual =
        Mux(isSubnormalB, manBNormal, manB + (BigInt(1) << fmt.mBits).U)
      val expBActual = Mux(isSubnormalB, expBNormal, expBUnbiased)

      // Result sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Radix-4 SRT division of the (mBits + 1)-bit mantissas A and B.
      // The mBits + 2 fractional quotient bits are generated as ceil((mBits
      // + 2) / 2) radix-4 digits in {-2, -1, 0, +1, +2}.  The leading
      // integer digit d0 is 1 or 2 so the initial residual A - d0 * B lies in
      // [-B/2, B/2], inside the radix-4 SRT residual bound [-2B/3, 2B/3].
      val fracBits = fmt.mBits + 2
      val digits = (fracBits + 1) / 2
      val extraBits = 2 * digits - fracBits
      val remW = fmt.mBits + 4
      val qAccW = 2 * digits + 4

      // Select the integer digit so that the initial residual is small
      // enough for the radix-4 SRT recurrence.
      val aWide = step1.manAActual.pad(fmt.mBits + 4)
      val bWide = step1.manBActual.pad(fmt.mBits + 4)
      val d0IsTwo = (aWide << 1) >= ((bWide << 1) + bWide)
      val d0 = Mux(d0IsTwo, 2.U(2.W), 1.U(2.W))

      val aSigned = step1.manAActual.pad(remW).asSInt
      val bSigned = step1.manBActual.pad(remW).asSInt
      val bTwice = Cat(bSigned.asUInt, 0.U(1.W)).asSInt
      val remIter = Wire(Vec(digits + 1, SInt(remW.W)))
      remIter(0) := Mux(
        d0IsTwo,
        aSigned.pad(remW + 1) - bTwice,
        aSigned.pad(remW + 1) - bSigned.pad(remW + 1)
      )

      // Signed value of the fractional radix-4 quotient digits,
      // accumulated as qAcc(i + 1) = 4 * qAcc(i) + d(i).
      val qAcc = Wire(Vec(digits + 1, SInt(qAccW.W)))
      qAcc(0) := 0.S(qAccW.W)

      // Comparisons use 8 * r against B, 3B, -B and -3B:
      //   d = +2 if 8r >= 3B, +1 if 8r >= B,
      //       0 if -B < 8r < B,
      //       -1 if -3B < 8r <= -B, else -2.
      val cmpW = remW + 3
      val bCmp = step1.manBActual.pad(cmpW).asSInt
      val b2Cmp = bCmp + bCmp
      val b3Cmp = b2Cmp + bCmp
      for (i <- 0 until digits) {
        val r8 = Cat(remIter(i).asUInt, 0.U(3.W)).asSInt
        val ge3B = r8 >= b3Cmp
        val geB = r8 >= bCmp
        val gtNegB = r8 > -bCmp
        val gtNeg3B = r8 > -b3Cmp
        val digit = Mux(
          ge3B, 2.S,
          Mux(geB, 1.S,
            Mux(gtNegB, 0.S,
              Mux(gtNeg3B, -1.S, -2.S)))
        )

        val r4 = Cat(remIter(i).asUInt, 0.U(2.W)).asSInt
        val r4Wide = r4.pad(cmpW)
        remIter(i + 1) := Mux(
          ge3B, r4Wide - b2Cmp,
          Mux(geB, r4Wide - bCmp,
            Mux(gtNegB, r4Wide,
              Mux(gtNeg3B, r4Wide + bCmp, r4Wide + b2Cmp)))
        )
        qAcc(i + 1) :=
          Cat(qAcc(i).asUInt, 0.U(2.W)).asSInt + digit
      }

      val rFinal = remIter(digits)
      val rNegative = rFinal < 0.S
      // floor((A - d0 * B) / B * 4^digits) = qAcc - (r < 0).
      val q4 = qAcc(digits) - Mux(rNegative, 1.S, 0.S)
      // Drop the optional extra radix-4 low bit so the quotient has exactly
      // mBits + 2 fractional bits.
      val qFrac =
        if (extraBits == 0) {
          q4
        } else {
          val q4U = q4.asUInt
          Cat(
            q4U(qAccW - 1),
            q4U(qAccW - 1, 1)
          ).asSInt
        }

      // The corrected remainder is in [0, B).  When an extra radix-4 bit is
      // dropped, the remainder for the shorter prefix is
      // (R4 + q4(0) * B) / 2; dividing by 2 is exact, so only the numerator
      // needs to be checked for zero.
      val r4Corrected = Mux(rNegative, rFinal + bSigned, rFinal)
      val remForCheck =
        if (extraBits == 0) {
          r4Corrected
        } else {
          Mux(q4(0), r4Corrected + bSigned, r4Corrected)
        }
      val remainderNonZero = remForCheck =/= 0.S

      // q0 * 2^(mBits + 2) is the integer bit position in the quotient
      // prefix; adding the integer digit and the fractional part yields
      // floor(A / B * 2^(mBits + 2)).
      val d0Shifted = Wire(UInt((fracBits + 2).W))
      d0Shifted := d0 << fracBits
      val qTotal = Wire(SInt(qAccW.W))
      qTotal := d0Shifted.pad(qAccW).asSInt + qFrac.pad(qAccW)

      // Concatenate q0..q(mBits + 2), with q0 as the MSB.
      val resMan = qTotal(fracBits, 0).asUInt
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the quotient into [1, 2). When A >= B, q0 is 1 and the
      // quotient lies in [1, 2). When A < B, q0 is 0, q1 is always 1,
      // and the quotient lies in (1/2, 1); drop q1 and decrement the
      // exponent by one.
      val msb = step2.resMan(fmt.mBits + 2)
      // step2.resMan contains q0..q(mBits + 2). The normalized mantissa
      // consists of q1..q(mBits) when q0 == 1, or q2..q(mBits + 1)
      // otherwise.
      val resMan = Mux(
        msb,
        step2.resMan(fmt.mBits + 1, 2),
        step2.resMan(fmt.mBits, 1)
      )

      // The quotient exponent before normalization is expA - expB.
      // expDiff/expAdj: SInt(eBits + 2).
      val expDiff = Wire(SInt((fmt.eBits + 2).W))
      expDiff := step1.expAActual -& step1.expBActual
      // expAdj is the adjusted unbiased exponent.
      val expAdj = Mux(msb, expDiff, expDiff - 1.S)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Compute the round and sticky bits for the normalized mantissa.
      // q(mBits + 1) is the round bit when q0 == 1, and q(mBits + 2) is
      // the round bit when q0 == 0.
      val roundBit = Mux(step3.msb, step2.resMan(1), step2.resMan(0))
      // For q0 == 1 the round bit is q(mBits + 1), so the sticky bit
      // includes q(mBits + 2) and the final remainder.  For q0 == 0 the
      // round bit is q(mBits + 2), so only the final remainder matters.
      val stickyBit = Mux(
        step3.msb,
        step2.resMan(0) || step2.remainderNonZero,
        step2.remainderNonZero
      )

      // If the exact quotient is below the normal range, shift the mantissa
      // right to align it to the subnormal quantum and derive new
      // round/sticky bits.
      //
      // rightShift = eMin - expAdj. Since expAdj can be as low as
      // eMin - mBits - eMax - 1, all mantissa bits may be shifted out.
      // resManAfterShift: mBits; expDivAdjAfterShift: SInt(eBits + 2).
      val resManAfterShift = Wire(UInt(fmt.mBits.W))
      val expDivAdjAfterShift = Wire(SInt((fmt.eBits + 2).W))
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      // Set for every exact quotient below 2^eMin.
      // This is the tininess-before-rounding candidate used in step6.
      val tinyAfterShift = WireDefault(false.B)

      // True when the exact quotient is below 2^eMin. Rounding may still
      // produce the smallest normal.
      val outputSubnormal = step3.expAdj < (1 - fmt.bias).S
      when(outputSubnormal) {
        // rightShift: SInt(eBits + 2), range [1, bias + mBits + 1]
        // (fp32: [1, 151]).
        val rightShift = (1 - fmt.bias).S - step3.expAdj
        // Include the implicit leading one; it can become round or sticky.
        // resManWithLeadingOne: mBits + 1 bits.
        val resManWithLeadingOne = step3.resMan + (BigInt(1) << fmt.mBits).U
        resManAfterShift := resManWithLeadingOne >> rightShift.asUInt

        // The exact quotient is below 2^eMin; rounding may still promote it
        // to the smallest normal.
        tinyAfterShift := true.B

        // round = mantissa bit (rightShift - 1).
        roundBitAfterShift := false.B
        for (i <- 0 until (fmt.mBits + 1)) {
          when(rightShift === (i + 1).S) {
            roundBitAfterShift := resManWithLeadingOne(i)
          }
        }

        // sticky = old round/sticky | all mantissa bits below round
        // (index < rightShift - 1).
        stickyBitAfterShift := stickyBit | roundBit | (Seq
          .tabulate(fmt.mBits + 1) { i =>
            Mux(rightShift > (i + 1).S, resManWithLeadingOne(i), false.B)
          })
          .reduce(_ || _)

        // A subnormal result uses biased exponent field 0.
        expDivAdjAfterShift := (0 - fmt.bias).S
      }.otherwise {
        resManAfterShift := step3.resMan
        roundBitAfterShift := roundBit
        stickyBitAfterShift := stickyBit
        expDivAdjAfterShift := step3.expAdj
      }
    }
  }

  val step5 = prefix("step5") {
    new {
      // Decide whether to increment the truncated mantissa. The increment can
      // carry into the exponent.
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
      // (e.g. 11...11 + 1 = 10...00). Use +& for the extra carry bit.
      // resManAfterPlus: mBits + 1 bits; carryAfterPlus is bit mBits.
      val resManAfterPlus =
        Mux(
          step5.increment,
          step4.resManAfterShift +& 1.U,
          step4.resManAfterShift
        )
      val carryAfterPlus = resManAfterPlus(fmt.mBits)

      // On carry, increment the exponent and clear the mantissa. This also
      // promotes a rounded subnormal to the smallest normal.
      val expDivAdjAfterPlus =
        Mux(
          carryAfterPlus,
          step4.expDivAdjAfterShift + 1.S,
          step4.expDivAdjAfterShift
        )

      // Tininess after rounding.
      //
      // IEEE 754 rounds at the destination precision with an unbounded
      // exponent before testing for tininess. This is not the same as the
      // coarser subnormal grid used by step4, so decide from step3:
      //
      //   expAdj <  eMin - 1: always tiny
      //   expAdj >  eMin - 1: never tiny
      //   expAdj == eMin - 1: only an all-ones resMan can carry into 2.0
      val tinyAfterRound = Wire(Bool())
      when(step3.expAdj < (fmt.eMin - 1).S) {
        // Strictly below half the smallest normal: always tiny.
        tinyAfterRound := true.B
      }.elsewhen(step3.expAdj > (fmt.eMin - 1).S) {
        // At or above the smallest normal: never tiny.
        tinyAfterRound := false.B
      }.otherwise {
        // expAdj == eMin - 1: only an all-ones significand can carry.
        when(step3.resMan === ((BigInt(1) << fmt.mBits) - 1).U) {
          // Recompute the increment from step4 RS at normal precision.
          // This is the rounding that can cross into the smallest normal.
          val incrementForTiny = Common.roundingLogic(
            io.roundingMode,
            step1.resSign,
            step4.roundBit,
            step4.stickyBit,
            step3.resMan(0)
          )

          // Increment => carry to 2.0, i.e. the smallest normal, so not
          // tiny. No increment => the unbounded result is still below the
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

      // resManFinal: mBits; overflow uses all ones for maxFinite.
      val resManFinal = Wire(UInt(fmt.mBits.W))

      // resExp: UInt(eBits). In the normal/subnormal path this is the
      // biased exponent [0, 2*bias] (fp32: [0, 254]); overflow overrides it
      // with the infinity exponent.
      val resExp = Wire(UInt(fmt.eBits.W))

      // Handle exponent overflow. Select infinity or the largest finite
      // value from the rounding mode and result sign:
      //   RNE: infinity
      //   RNA: infinity
      //   RUP: +infinity, -maxFinite
      //   RDN: +maxFinite, -infinity
      //   RTZ: maxFinite
      // maxFinite has biased exponent 2^eBits-2 and all-ones mantissa.
      val overflow = expDivAdjAfterPlus > fmt.eMax.S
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
        // Convert the unbiased exponent back to the biased field.
        resExp := (expDivAdjAfterPlus + fmt.bias.S).asUInt
        resManFinal := Mux(
          carryAfterPlus,
          0.U,
          resManAfterPlus(fmt.mBits - 1, 0)
        )
      }

      // Select the final result from the special-value cases. NaN has
      // priority, then infinity, then zero; otherwise use the finite path.
      // Every branch below assigns all three fields.
      // Widths: finalSign 1 bit, finalExp eBits, finalMan mBits.
      val finalSign = Wire(Bool())
      val finalExp = Wire(UInt(fmt.eBits.W))
      val finalMan = Wire(UInt(fmt.mBits.W))
      when(step1.isZeroA) {
        // A is zero.
        when(step1.isZeroB || step1.isNaNB) {
          // 0 / 0 or 0 / NaN: qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid for 0 / 0, or when B is an sNaN.
          io.flags.invalid := step1.isZeroB || step1.isSNaNB
        }.otherwise {
          // 0 / finite, or 0 / infinity: signed zero.
          finalSign := step1.resSign
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }
      }.elsewhen(step1.isInfA) {
        // A is infinity.
        when(step1.isInfB || step1.isNaNB) {
          // infinity / infinity, or infinity / NaN: qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid for infinity / infinity, or when B is an sNaN.
          io.flags.invalid := step1.isInfB || step1.isSNaNB
        }.otherwise {
          // infinity / finite, or infinity / zero: signed infinity.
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
          // finite / zero: signed infinity.
          finalSign := step1.resSign
          finalExp := fmt.expInf
          finalMan := fmt.manInf
          io.flags.divide_by_zero := true.B
        }.elsewhen(step1.isInfB) {
          // finite / infinity: signed zero.
          finalSign := step1.resSign
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }.elsewhen(step1.isNaNB) {
          // finite / NaN: canonical qNaN.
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
          // Overflow is always inexact; otherwise any discarded bit is.
          io.flags.overflow := overflow
          io.flags.inexact := step4.roundBitAfterShift ||
            step4.stickyBitAfterShift || overflow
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

      // io.flags is assigned by the branches above.
    }
  }
}
