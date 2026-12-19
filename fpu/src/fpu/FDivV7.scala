package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FDiv V7: divider for normal, subnormal, zero, infinity, and NaN operands,
  * with five rounding modes.
  *
  * V7 uses radix-2 SRT division with quotient digits {-1, 0, +1}.  A
  * redundant quotient digit is selected from the partial remainder so the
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
class FDivV7(val fmt: FloatFmt) extends RawModule {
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
      // Radix-2 SRT division of the (mBits + 1)-bit significands A and B.
      // Use the residual bound -B <= R < B directly (rather than storing
      // the doubled residual S = 2R), saving one bit of residual and
      // carry-save component width.  The quotient digit stream starts at
      // weight 1, where the first digit is unconditionally +1 because
      // A / B lies in [1/2, 2).  The residual after that first digit is
      // R(0) = A - B, which lies in (-B, B).
      //
      // The residual is kept in carry-save form R = sum + carry.  The update
      // is a 3:2 compression of (2 * sum, 2 * carry, -q * B); no carry
      // propagation is needed inside the loop.
      //
      // For the full residual bound R in [-B, B), digit selection has the
      // overlap
      //   q = +1 valid for R >= 0,
      //   q = -1 valid for R <  0,
      //   q =  0 valid for |R| < B / 2.
      // The digit selection uses only an estimate of R normalized by
      // 2^mBits:
      //   V = R / 2^mBits.
      // Truncating sum and carry at bit mBits - 2 gives
      //   TS = floor(sum / 2^(mBits - 2))
      //        + floor(carry / 2^(mBits - 2))
      // and t = TS / 4 is a one-sided estimate of V:
      //   V = t + error,  0 <= error < 1/2.
      // Because the residual has full redundancy, choose
      //   TS >= 0   -> q = +1  (V >= 0),
      //   TS < -2   -> q = -1  (V < 0),
      //   otherwise -> q = 0   (V in [-1/2, 1/2) and B / 2^(mBits + 1)
      //                          >= 1/2).
      // The sum of the digit choices, with truncation error, preserves
      // R in [-B, B).
      //
      // The integer digit q0 = 1 plus mBits + 2 signed fractional digits
      // give
      // floor(Q * 2^(mBits + 2)), which is the resMan prefix.
      //
      // Peel the integer digit q0 = 1 and initialize R(0) = A - B using
      // A + ~B + 1 = A - B.  Compress the three terms directly with a
      // carry-save adder so no wide incrementer is needed on the input
      // path.
      // The loop then runs the remaining mBits + 2 fractional digits.
      // Store +1 and -1 digit positions separately as N-bit vectors.  Their
      // difference is the signed-digit quotient value; no quotient carry
      // chain is needed inside the loop.
      val fracBits = fmt.mBits + 3
      // Two guard bits above the mBits + 2-bit signed residual keep the
      // redundant component range exact; this is one bit narrower than
      // storing S = 2R with a 2B divisor.
      val remW = fmt.mBits + 4
      val bUInt = step1.manBActual.pad(remW)
      val negBUInt = ~bUInt
      val sumIter = Wire(Vec(fracBits, SInt(remW.W)))
      val carryIter = Wire(Vec(fracBits, SInt((remW - 1).W)))

      def csa(a: UInt, b: UInt, c: UInt): (UInt, UInt) = {
        val sum = a ^ b ^ c
        val carry = ((a & b) | (a & c) | (b & c))(remW - 2, 0)
        (sum, carry)
      }

      val aUInt = step1.manAActual.pad(remW)
      val (initSum, initCarry) =
        csa(aUInt, negBUInt, 1.U(remW.W))
      sumIter(0) := initSum.asSInt
      carryIter(0) := initCarry.asSInt

      val posIter = Wire(Vec(fracBits, UInt(fracBits.W)))
      val negIter = Wire(Vec(fracBits, UInt(fracBits.W)))
      posIter(0) := 1.U
      negIter(0) := 0.U

      for (i <- 0 until (fracBits - 1)) {
        val sumShift = Cat(sumIter(i).asUInt(remW - 2, 0), 0.U(1.W))
        val carryShift = Cat(carryIter(i).asUInt(remW - 3, 0), 0.U(2.W))
        val sumTop =
          sumIter(i)(fmt.mBits + 3, fmt.mBits - 2).asSInt
        val carryTop =
          carryIter(i)(fmt.mBits + 2, fmt.mBits - 3).asSInt
        // Split the two 6-bit signed high slices into signed high parts
        // and unsigned low 4-bit parts; the high addition and the low
        // carry generation proceed in parallel, then the low carry selects
        // the high sum.  The exact estimate is 16 * high + lowRem.
        val sumHi = sumTop(5, 4).asSInt
        val sumLo = sumTop(3, 0).asUInt
        val carryHi = carryTop(5, 4).asSInt
        val carryLo = carryTop(3, 0).asUInt
        val lowSum = sumLo +& carryLo
        val lowCarry = lowSum(4)
        val lowRem = lowSum(3, 0)
        val highBase = sumHi.pad(3) + carryHi.pad(3)
        val highPlusOne = highBase + 1.S(3.W)
        val high = Wire(SInt(3.W))
        when(lowCarry) {
          high := highPlusOne
        }.otherwise {
          high := highBase
        }
        val highNegative = high(2)
        val highNegOne = high(1, 0).asUInt.andR
        val zeroDigitBand = highNegOne && lowRem(3, 1).andR
        // Precompute all three CSA candidates in parallel with digit
        // selection.  For q = +1, add 1 to the shifted sum and use ~B,
        // since (2 * sum + 1) + 2 * carry + ~B = 2R - B.
        val sumShiftPlusOne =
          Cat(sumIter(i).asUInt(remW - 2, 0), 1.U(1.W))
        val (sumPos, carryPos) = csa(sumShiftPlusOne, carryShift, negBUInt)
        val (sumNeg, carryNeg) = csa(sumShift, carryShift, bUInt)
        val (sumZero, carryZero) = csa(sumShift, carryShift, 0.U(remW.W))
        when(!highNegative) {
          // q = +1
          sumIter(i + 1) := sumPos.asSInt
          carryIter(i + 1) := carryPos.asSInt
          posIter(i + 1) := Cat(posIter(i)(fracBits - 2, 0), 1.U(1.W))
          negIter(i + 1) := Cat(negIter(i)(fracBits - 2, 0), 0.U(1.W))
        }.elsewhen(!zeroDigitBand) {
          // q = -1
          sumIter(i + 1) := sumNeg.asSInt
          carryIter(i + 1) := carryNeg.asSInt
          posIter(i + 1) := Cat(posIter(i)(fracBits - 2, 0), 0.U(1.W))
          negIter(i + 1) := Cat(negIter(i)(fracBits - 2, 0), 1.U(1.W))
        }.otherwise {
          // q = 0
          sumIter(i + 1) := sumZero.asSInt
          carryIter(i + 1) := carryZero.asSInt
          posIter(i + 1) := Cat(posIter(i)(fracBits - 2, 0), 0.U(1.W))
          negIter(i + 1) := Cat(negIter(i)(fracBits - 2, 0), 0.U(1.W))
        }
      }

      // The residual fits in mBits + 2 signed bits, so the final CPA only
      // needs the low mBits + 2 bits; its carry out is discarded modulo the
      // signed residual width.  sumIter + 2 * carryIter is the residual, so
      // shift the unshifted carry vector by one when doing the final add.
      val finalS =
        (sumIter(fracBits - 1)(fmt.mBits + 1, 0).asUInt +
          Cat(
            carryIter(fracBits - 1)(fmt.mBits, 0).asUInt,
            0.U(1.W)
          )).asSInt
      val rNegative = finalS(fmt.mBits + 1)
      // resMan = posDigits - negDigits - (rNegative ? 1 : 0), computed as a
      // single N-bit addition using the carry-in:
      //   pos + ~neg + (rNegative ? 0 : 1)
      val resSum =
        posIter(fracBits - 1) + (~negIter(fracBits - 1)) +
          (!rNegative).asUInt
      val resMan = resSum(fracBits - 1, 0)
      // Corrected residual is zero iff finalS is 0 or -B; precompute -B in
      // the same mBits + 2 residual width and compare, avoiding a second
      // full adder after the final CPA.
      val bSmall = bUInt(fmt.mBits + 1, 0)
      val negBSmall = (0.U((fmt.mBits + 2).W) - bSmall).asSInt
      val remainderNonZero = finalS =/= 0.S && finalS =/= negBSmall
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
