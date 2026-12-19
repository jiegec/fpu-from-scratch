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
      // The residual R obeys -B <= R < B.  The integer quotient digit q0
      // has weight 1 and is unconditionally 1 because A / B lies in
      // [1/2, 2).  After peeling q0, the initial residual is
      // R(0) = A - B, which also lies in (-B, B).  The loop computes the
      // remaining mBits + 2 fractional digits.
      //
      // Residual representation:
      //   R = sum + 2 * carry
      // A 3:2 CSA with equal-width operands returns
      //   sum   = a ^ b ^ c
      //   carry = (a & b) | (a & c) | (b & c)
      // without shifting carry, so a + b + c = sum + 2 * carry.
      // The update R' = 2R - qB is therefore a CSA over
      //   (2*sum, 4*carry, -qB)
      // and needs no carry propagation inside the loop.
      //
      // Width choice: the true residual R fits in mBits + 2 signed bits.
      // Updates are bitwise CSA and left shifts, so only the low bits
      // that are actually read matter.  sum needs mBits + 3 bits because
      // its top estimate slice is bits [mBits + 2 : mBits - 1].  carry is
      // returned by csa at the same mBits + 3 width, but bit mBits + 2 is
      // never read, so only the low mBits + 2 bits are stored.  Taking
      // sum modulo 2^(mBits + 3) and carry modulo 2^(mBits + 2) can only
      // change R = sum + 2*carry by multiples of 2^(mBits + 3); those
      // changes are multiples of 16 units of 2^(mBits - 1) (or 32 units
      // of 2^(mBits - 2)) and do not affect the modulo-16 estimate below.
      //
      // The two iteration vectors store raw two's-complement bit patterns
      // as UInt.  Signed interpretation is only needed when slicing a
      // top estimate or the final residual.
      //
      // Digit selection uses u = 2^(mBits - 1) and estimates R/u:
      //   sumTop   = low 4 bits of floor(sum / u)
      //   carryTop = low 4 bits of floor(2 * carry / u)
      //            = low 4 bits of floor(carry / 2^(mBits - 2))
      //   TS = sumTop + carryTop
      // Here TS denotes the untruncated sum of the two floors; each floor
      // loses less than one unit, so 0 <= R/u - TS < 2.
      // Since -B <= R < B and B < 2^(mBits + 1), R/u lies in (-4, 4),
      // hence TS lies in (-6, 4), which fits in signed 4 bits.  We only
      // keep the low 4 bits of both floor values and add modulo 16;
      // those 4 bits are the exact signed 4-bit TS because TS fits in
      // signed 4 bits.  Component wraparound modulo 2^(mBits + 3) only
      // changes the floors by multiples of 16 (for sum) or 32 (for carry),
      // so the low 4-bit result is unchanged.
      //
      // In the overlap interval, the digit choices are:
      //   TS >= 0   -> q = +1  (R >= 0)
      //   TS < -1   -> q = -1  (R < 0, since error < 2)
      //   TS == -1  -> q =  0  (R/u in (-1, 1), and q = 0 is valid for
      //                         |R| < B/2 while |R/u| < B/2^mBits)
      // The chosen digit preserves R in (-B, B).
      //
      // The integer digit q0 = 1 plus mBits + 2 signed fractional digits
      // give floor(Q * 2^(mBits + 2)), the resMan prefix.
      //
      // Peel q0 and initialize R(0) = A - B using A + ~B + 1 = A - B.
      // The initial 3:2 CSA performs this subtraction without a wide
      // incrementer on the input path.  Quotient digits are stored as
      // separate +1 / -1 Bool vectors, and the final pos - neg conversion
      // subtracts the final borrow in one N-bit addition.
      val bUInt = step1.manBActual.pad(fmt.mBits + 3)
      val negBUInt = ~bUInt
      val sumIter =
        Wire(Vec(fmt.mBits + 3, UInt((fmt.mBits + 3).W)))
      val carryIter =
        Wire(Vec(fmt.mBits + 3, UInt((fmt.mBits + 2).W)))

      // Equal-width 3:2 carry-save adder.  Both sum and carry have the
      // operand width; carry is returned unshifted.
      def csa(a: UInt, b: UInt, c: UInt): (UInt, UInt) = {
        val w = a.getWidth
        assert(b.getWidth == w)
        assert(c.getWidth == w)
        val sum = a ^ b ^ c
        val carry = (a & b) | (a & c) | (b & c)
        (sum, carry)
      }

      val aUInt = step1.manAActual.pad(fmt.mBits + 3)
      val (initSum, initCarry) =
        csa(aUInt, negBUInt, 1.U((fmt.mBits + 3).W))
      sumIter(0) := initSum
      carryIter(0) := initCarry(fmt.mBits + 1, 0)

      // One independent Bool per quotient digit.  posDigit(0) is the
      // peeled integer digit q0 = +1; the loop fills the fractional
      // digits.  Cat(posDigit) assembles the sign-digit bit masks.
      val posDigit = Wire(Vec(fmt.mBits + 3, Bool()))
      val negDigit = Wire(Vec(fmt.mBits + 3, Bool()))
      posDigit(0) := true.B
      negDigit(0) := false.B

      for (i <- 0 until (fmt.mBits + 2)) {
        val sumShift =
          Cat(sumIter(i)(fmt.mBits + 1, 0), 0.U(1.W))
        val carryShift =
          Cat(carryIter(i)(fmt.mBits, 0), 0.U(2.W))
        val sumTop =
          sumIter(i)(fmt.mBits + 2, fmt.mBits - 1)
        val carryTop =
          carryIter(i)(fmt.mBits + 1, fmt.mBits - 2)
        // Low 4 bits of the two floor values.  Their sum modulo 16 is
        // the signed 4-bit TS described above.
        val estimate = (sumTop +& carryTop)(3, 0).asSInt
        // Precompute all three CSA candidates in parallel with digit
        // selection.  For q = +1, add 1 to the shifted sum and use ~B,
        // since (2 * sum + 1) + 4 * carry + ~B = 2R - B.
        val sumShiftPlusOne =
          Cat(sumIter(i)(fmt.mBits + 1, 0), 1.U(1.W))
        val (sumPos, carryPos) = csa(sumShiftPlusOne, carryShift, negBUInt)
        val (sumNeg, carryNeg) = csa(sumShift, carryShift, bUInt)
        val (sumZero, carryZero) =
          csa(sumShift, carryShift, 0.U((fmt.mBits + 3).W))
        val digitPositive = estimate >= 0.S
        val digitNegative = estimate < -1.S
        when(digitPositive) {
          // q = +1
          sumIter(i + 1) := sumPos
          carryIter(i + 1) := carryPos(fmt.mBits + 1, 0)
        }.elsewhen(digitNegative) {
          // q = -1
          sumIter(i + 1) := sumNeg
          carryIter(i + 1) := carryNeg(fmt.mBits + 1, 0)
        }.otherwise {
          // q = 0
          sumIter(i + 1) := sumZero
          carryIter(i + 1) := carryZero(fmt.mBits + 1, 0)
        }
        posDigit(i + 1) := digitPositive
        negDigit(i + 1) := digitNegative
      }

      // The residual fits in mBits + 2 signed bits, so the final CPA only
      // needs the low mBits + 2 bits; its carry out is discarded modulo the
      // signed residual width.  R = sum + 2 * carry, so shift the
      // unshifted carry by one in the final addition.
      val finalS =
        (sumIter(fmt.mBits + 2)(fmt.mBits + 1, 0) +
          Cat(
            carryIter(fmt.mBits + 2)(fmt.mBits, 0),
            0.U(1.W)
          )).asSInt
      val rNegative = finalS(fmt.mBits + 1)
      // resMan = posDigits - negDigits - (rNegative ? 1 : 0), computed as a
      // single N-bit addition using the carry-in:
      //   pos + ~neg + (rNegative ? 0 : 1)
      // posBits/negBits are the per-digit Bool arrays concatenated in
      // most-significant-first order.
      val posBits = Cat(posDigit)
      val negBits = Cat(negDigit)
      val resSum =
        posBits + (~negBits) +
          (!rNegative).asUInt
      val resMan = resSum(fmt.mBits + 2, 0)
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
