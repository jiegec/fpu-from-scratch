package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FDiv V3: divider for normal and subnormal operands with normal, subnormal,
  * or zero results and five rounding modes.
  *
  * Compared with V2, V3 normalizes subnormal inputs and handles subnormal
  * outputs. Overflow is ignored. Zero, infinity, and NaN inputs are not
  * supported yet.
  *
  * A subnormal input has no implicit leading one, so its mantissa is shifted
  * left until the highest set bit reaches bit mBits. After normalizing the
  * quotient, a subnormal output is aligned to the subnormal quantum and new
  * round/sticky bits are selected before rounding; rounding can promote the
  * result to the smallest normal.
  */
class FDivV3(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FDivIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Extract the sign, biased exponent, and fraction fields.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Classify the operands. The Inf/NaN flags are not used yet.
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
        Mux(isSubnormalA, manANormal, manA + (1 << fmt.mBits).U)
      val expAActual = Mux(isSubnormalA, expANormal, expAUnbiased)
      val manBActual =
        Mux(isSubnormalB, manBNormal, manB + (1 << fmt.mBits).U)
      val expBActual = Mux(isSubnormalB, expBNormal, expBUnbiased)

      // Result sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Restoring division of the (mBits + 1)-bit significands A and B.
      // Generate mBits + 3 quotient bits: q0 is the integer bit,
      // q1..q(mBits + 1) are the fractional bits, and q(mBits + 2) is
      // the extra round bit needed when q0 == 0. After each iteration,
      // manAIter holds the remainder r with 0 <= r < B, which fits in
      // mBits + 1 bits.
      val manAIter = Wire(Vec(fmt.mBits + 4, UInt((fmt.mBits + 1).W)))
      val resIter = Wire(Vec(fmt.mBits + 3, Bool()))
      // First quotient bit: q0 = (A >= B), with remainder A - q0 * B.
      manAIter(0) := step1.manAActual
      when(manAIter(0) >= step1.manBActual) {
        resIter(0) := true.B
        manAIter(1) := manAIter(0) - step1.manBActual
      }.otherwise {
        resIter(0) := false.B
        manAIter(1) := manAIter(0)
      }
      for (i <- 1 until (fmt.mBits + 3)) {
        // Compare 2 * r with B. The shift is performed only in the
        // comparison and subtraction expressions, so the stored
        // remainder stays in [0, B) and needs no extra bit.
        when((manAIter(i) << 1) >= step1.manBActual) {
          resIter(i) := true.B
          manAIter(i + 1) := (manAIter(i) << 1) - step1.manBActual
        }.otherwise {
          resIter(i) := false.B
          manAIter(i + 1) := manAIter(i) << 1
        }
      }

      // Concatenate all quotient bits q0..q(mBits + 2), with q0 as the MSB.
      val resMan = Cat(resIter)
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
      // q(mBits + 1) is the round bit when q0 == 1, and q(mBits + 2) is
      // the round bit when q0 == 0.
      val roundBit = Mux(msb, step2.resMan(1), step2.resMan(0))
      // The sticky bit is the OR of all bits below the round bit, which is
      // set iff the remainder after the round bit is nonzero.
      val stickyBit = Mux(
        msb,
        step2.manAIter(fmt.mBits + 2).orR,
        step2.manAIter(fmt.mBits + 3).orR
      )

      // The quotient exponent before normalization is expA - expB.
      // expDiff/expAdj: SInt(eBits + 2). With subnormal inputs the minimum
      // is eMin - mBits - eMax - 1 (fp32: -277), so one more bit than the
      // normal-only V2 exponent is required.
      val expDiff = Wire(SInt((fmt.eBits + 2).W))
      expDiff := step1.expAActual -& step1.expBActual
      // expAdj is the adjusted unbiased exponent.
      val expAdj = Mux(msb, expDiff, expDiff - 1.S)
    }
  }

  val step4 = prefix("step4") {
    new {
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

      // True when the exact quotient is below 2^eMin. Rounding may still
      // produce the smallest normal.
      val outputSubnormal = step3.expAdj < (1 - fmt.bias).S
      when(outputSubnormal) {
        // rightShift: SInt(eBits + 2), range [1, bias + mBits + 1]
        // (fp32: [1, 151]).
        val rightShift = (1 - fmt.bias).S - step3.expAdj
        // Include the implicit leading one; it can become round or sticky.
        // resManWithLeadingOne: mBits + 1 bits.
        val resManWithLeadingOne = step3.resMan + (1 << fmt.mBits).U
        resManAfterShift := resManWithLeadingOne >> rightShift.asUInt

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

        // A subnormal result uses biased exponent field 0.
        expDivAdjAfterShift := (0 - fmt.bias).S
      }.otherwise {
        resManAfterShift := step3.resMan
        roundBitAfterShift := step3.roundBit
        stickyBitAfterShift := step3.stickyBit
        expDivAdjAfterShift := step3.expAdj
      }
    }
  }

  val step5 = prefix("step5") {
    new {
      // Decide whether to increment the truncated mantissa. The increment can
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
      val resManFinal =
        Mux(carryAfterPlus, 0.U, resManAfterPlus(fmt.mBits - 1, 0))

      // Add the bias and pack the result.
      // resExp: SInt(eBits + 2); supported values are [0, 2 * bias]
      // (fp32: [0, 254]).
      val resExp = expDivAdjAfterPlus + fmt.bias.S
      io.res := fmt.compose(
        step1.resSign,
        resExp.asUInt(fmt.eBits - 1, 0),
        resManFinal
      )

      // Exception flags are not implemented.
      io.flags := FloatFlags.zero
    }
  }
}
