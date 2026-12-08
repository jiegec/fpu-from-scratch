package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FAdd V3: normal and subnormal operands and normal, subnormal, or zero
  * results, with five rounding modes.
  *
  * Compared with V2, V3 supports negative inputs and adds subnormal handling.
  * When the operands have different signs, their mantissas are subtracted
  * instead of added. If the result is negative, its sign bit is flipped. Zero,
  * infinity and NaN inputs are not handled; the zero result produced by exact
  * cancellation is handled.
  *
  * Rounding is handled differently for the far and close cases. Assume that
  * expX >= expY.
  *
  * Far case: |expX - expY| >= 2
  *
  * In this case X must be normal, so it has an implicit leading one. Adding or
  * subtracting a value with exponent expY keeps the result in (1/2, 4).
  * Therefore, the leading one of the normalized result can only be at 1/2, 1,
  * or 2.
  *
  * Initially, relative to X's LSB, define guard = 1/2 LSB, round = 1/4 LSB,
  * sticky = OR of all lower bits. These bits are computed from the aligned Y,
  * using the two's-complement bits for subtraction, assuming the leading one
  * remains at 1. For final rounding, however, only two bits are needed:
  * roundNew = first bit below the normalized LSB (1/2 LSB), stickyNew = OR of
  * all remaining lower bits. They are updated according to where the leading
  * one moves:
  *
  *   - If the leading one moves one bit left (shift the mantissa right by one):
  *     roundNew = the LSB shifted out, and stickyNew = sticky | round | guard.
  *   - If the leading one stays unchanged: roundNew = guard, and stickyNew =
  *     sticky | round.
  *   - If the leading one moves one bit right (shift the mantissa left by one):
  *     lsbNew = guard, roundNew = round, and stickyNew = sticky. This is why
  *     the extra guard bit is required.
  *
  * The final increment is determined from roundNew and stickyNew using the
  * same rounding logic as FMul.
  *
  * Close case: |expX - expY| <= 1
  *
  * This case handles both addition and subtraction; the far/close split depends
  * only on expDiff, not on the operation. Cancellation may occur, but the exact
  * sum can still be computed easily. Align X to expY, add or subtract exactly,
  * and then normalize the result to a normal, subnormal, or zero number.
  */
class FAddV3(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FAddIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Split the operands into sign, exponent, and mantissa.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Classify the operands.
      val (isZeroA, isSubnormalA, isInfA, isNaNA, isQNaNA, isSNaNA) =
        fmt.classify(expA, manA)
      val (isZeroB, isSubnormalB, isInfB, isNaNB, isQNaNB, isSNaNB) =
        fmt.classify(expB, manB)

      // Convert the biased exponent field to an unbiased exponent.
      // expAActual/expBActual are SInt(eBits), ranging over [eMin, eMax] =
      // [1 - bias, bias] for normal/subnormal inputs.  For fp32: 8 bits,
      // [-126, 127].
      val expAActual =
        Mux(isSubnormalA, (1 - fmt.bias).S, expA.asSInt - fmt.bias.S)
      val expBActual =
        Mux(isSubnormalB, (1 - fmt.bias).S, expB.asSInt - fmt.bias.S)

      // Restore the implicit leading one for normal inputs.  manAActual and
      // manBActual are mBits+1 bits wide; normal values have bit mBits set.
      val manAActual = Mux(isSubnormalA, manA, manA + (1 << fmt.mBits).U)
      val manBActual = Mux(isSubnormalB, manB, manB + (1 << fmt.mBits).U)

      // Sort A and B by exponent field: A becomes X on ties.  At the
      // subnormal/min-normal boundary the exponent fields can differ while the
      // actual exponents are equal; expDiff is still computed from the actual
      // exponents below.
      val signX = Wire(UInt(1.W))
      val expXActual = Wire(SInt(fmt.eBits.W))
      val manXActual = Wire(UInt((fmt.mBits + 1).W))
      val signY = Wire(UInt(1.W))
      val expYActual = Wire(SInt(fmt.eBits.W))
      val manYActual = Wire(UInt((fmt.mBits + 1).W))
      val expDiff = Wire(UInt(fmt.eBits.W))
      val bLarger = expA < expB
      when(bLarger) {
        // B has the larger exponent field.
        signX := signB
        expXActual := expBActual
        manXActual := manBActual
        signY := signA
        expYActual := expAActual
        manYActual := manAActual
        expDiff := (expBActual - expAActual).asUInt
      }.otherwise {
        // A has the larger or equal exponent field.
        signX := signA
        expXActual := expAActual
        manXActual := manAActual
        signY := signB
        expYActual := expBActual
        manYActual := manBActual
        expDiff := (expAActual - expBActual).asUInt
      }

      // Different signs mean that the mantissas are subtracted.
      val subtract = signA =/= signB
    }
  }

  // Far case: expDiff >= 2
  val step2_far = prefix("step2_far") {
    new {
      // Both X and Y fit in mBits+2 bits.  X is used as an unsigned addend;
      // Y keeps the extra sign bit for negation and arithmetic right shift.
      val manXSigned =
        step1.manXActual.pad(fmt.mBits + 2)
      // For subtraction, negate Y.
      val manYSigned = Mux(
        step1.subtract,
        -step1.manYActual.pad(fmt.mBits + 2),
        step1.manYActual.pad(fmt.mBits + 2)
      )

      // Align Y to X by right-shifting it by expDiff.  The shifted-out part
      // of Y contributes guardBit (the first discarded bit), roundBit (the
      // second discarded bit), and stickyBit (the OR of all lower discarded
      // bits).  Use an arithmetic right shift.
      val manYAfterShift =
        (manYSigned.asSInt >> step1.expDiff).asUInt

      // guardBit is Y's first discarded bit, at position expDiff-1.
      val guardBit = WireInit(false.B)
      for (i <- 0 until (fmt.mBits + 2)) {
        when(step1.expDiff === (i + 1).U) {
          guardBit := manYSigned(i)
        }
      }
      // If expDiff shifts out the whole operand, all discarded bits are sign
      // extension, so use the sign bit.
      when(step1.expDiff >= (fmt.mBits + 3).U) {
        guardBit := manYSigned(fmt.mBits + 1)
      }

      // roundBit is Y's second discarded bit, at position expDiff-2.
      val roundBit = WireInit(false.B)
      for (i <- 0 until (fmt.mBits + 2)) {
        when(step1.expDiff === (i + 2).U) {
          roundBit := manYSigned(i)
        }
      }
      // Same sign-extension rule as guardBit.
      when(step1.expDiff >= (fmt.mBits + 4).U) {
        roundBit := manYSigned(fmt.mBits + 1)
      }

      // stickyBit is the OR of all Y bits below the round bit.
      val stickyBit = (Seq
        .tabulate(fmt.mBits + 2) { i =>
          Mux(step1.expDiff > (i + 2).U, manYSigned(i), false.B)
        })
        .reduce(_ || _)

      // Add the aligned mantissas.  Both operands and the sum fit in mBits+2
      // bits; expDiff >= 2 keeps the positive sum below 2^(mBits+2).
      val sum = manXSigned + manYAfterShift

      // Mantissa bits of the result; width: mBits.
      val resMan = Wire(UInt(fmt.mBits.W))
      // The exponent of the result, width: eBits.
      val resExp = Wire(SInt(fmt.eBits.W))

      // Round/sticky bits after normalization.
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      // Normalize according to the position of the leading one.  It can be at
      // bit mBits-1, mBits, or mBits+1.
      // Case 1: the leading one is at mBits+1.
      when(sum(fmt.mBits + 1)) {
        resMan := sum(fmt.mBits, 1)
        resExp := step1.expXActual + 1.S
        // roundNew = the LSB shifted out.
        roundBitAfterShift := sum(0)
        // stickyNew = sticky | round | guard.
        stickyBitAfterShift := stickyBit | roundBit | guardBit
      }.elsewhen(sum(fmt.mBits)) {
        // Case 2: the leading one is at mBits.
        resMan := sum(fmt.mBits - 1, 0)
        resExp := step1.expXActual
        // roundNew = guard.
        roundBitAfterShift := guardBit
        // stickyNew = sticky | round.
        stickyBitAfterShift := stickyBit | roundBit
      }.otherwise {
        // Case 3: the leading one is at mBits-1.
        resMan := Cat(sum(fmt.mBits - 2, 0), guardBit)
        resExp := step1.expXActual - 1.S
        // roundNew = round.
        roundBitAfterShift := roundBit
        // stickyNew = sticky.
        stickyBitAfterShift := stickyBit
      }

      // The result has the sign of X.
      val resSign = step1.signX
    }
  }

  // Close case: expDiff <= 1
  val step2_close = prefix("step2_close") {
    new {
      // Align both mantissas to expY.  X is shifted left by expDiff (0 or 1),
      // so X needs at most mBits+2 bits; pad it to mBits+3 for the sign.  Y
      // fits in mBits+3 as a signed value.  Use +& because the expDiff = 1
      // addition result needs one more bit than either operand.
      val manXSigned = Mux(
        step1.expDiff === 0.U,
        step1.manXActual,
        step1.manXActual << 1
      ).pad(fmt.mBits + 3).asSInt

      // For subtraction, negate Y.
      val manYSigned = Mux(
        step1.subtract,
        -step1.manYActual.pad(fmt.mBits + 3),
        step1.manYActual.pad(fmt.mBits + 3)
      ).asSInt

      // Compute the exact sum.  +& preserves the carry bit needed by the
      // expDiff = 1 addition case.
      val sum = manXSigned +& manYSigned

      // Compute the magnitude of the exact sum and the result sign.
      val sumNegative = sum < 0.S
      // sumAbsolute holds the magnitude.  Subtraction needs mBits+2 bits;
      // addition with expDiff = 1 can reach bit mBits+2, so keep mBits+3.
      val sumAbsolute = Mux(sumNegative, -sum, sum)(fmt.mBits + 2, 0)

      // Mantissa bits of the result; width: mBits.
      val resMan = Wire(UInt(fmt.mBits.W))
      // The exponent of the result, width: eBits.
      val resExp = Wire(SInt(fmt.eBits.W))

      // Round/sticky bits selected by step3.
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      val sumIsZero = sumAbsolute === 0.U

      // Exact cancellation must produce zero, regardless of expNorm.
      when(sumIsZero) {
        resMan := 0.U
        // -bias makes step4's + bias produce exponent field 0.
        resExp := (-fmt.bias).S
        roundBitAfterShift := 0.U
        stickyBitAfterShift := 0.U
      }.elsewhen(sumAbsolute(fmt.mBits + 2)) {
        // Addition with expDiff = 1 overflowed into bit mBits+2.
        resMan := sumAbsolute(fmt.mBits + 1, 2)
        resExp := step1.expYActual + 2.S
        roundBitAfterShift := sumAbsolute(1)
        stickyBitAfterShift := sumAbsolute(0)
      }.elsewhen(sumAbsolute(fmt.mBits + 1)) {
        // Leading one at mBits+1; shift right by one and keep bit 0 as round.
        resMan := sumAbsolute(fmt.mBits, 1)
        resExp := step1.expYActual + 1.S
        roundBitAfterShift := sumAbsolute(0)
        stickyBitAfterShift := 0.U
      }.otherwise {
        // Leading one at mBits or below; normalize by shifting left.
        // Count leading zeros in the range [0, mBits].
        val leadingZeros = Wire(UInt(log2Ceil(fmt.mBits + 2).W))
        // Exact zero was handled above, so at least one bit is 1.
        leadingZeros := DontCare
        for (i <- 0 until (fmt.mBits + 1)) {
          when(sumAbsolute(i)) {
            leadingZeros := (fmt.mBits - i).U
          }
        }

        // leadingZeros is unsigned, so pad it before converting to signed.
        // -& keeps enough width for the underflow of a subnormal result.
        val expNorm = step1.expYActual -& leadingZeros
          .pad(log2Ceil(fmt.mBits + 2) + 1)
          .asSInt

        // Check if the result is in the subnormal range.
        val outputSubnormal = expNorm < fmt.eMin.S
        when(outputSubnormal) {
          // Subnormal result: shift to the subnormal quantum.  The exact sum
          // is already aligned to expY, so no round/sticky bits are needed.
          val leftShift = (step1.expYActual - fmt.eMin.S).asUInt
          resMan := (sumAbsolute << leftShift)(fmt.mBits - 1, 0)
          // -bias makes step4's + bias produce exponent field 0.
          resExp := (-fmt.bias).S
          roundBitAfterShift := 0.U
          stickyBitAfterShift := 0.U
        }.otherwise {
          // Normal result: left-normalize the exact sum.  No bits are lost.
          resMan := (sumAbsolute << leadingZeros)(fmt.mBits - 1, 0)
          resExp := expNorm
          roundBitAfterShift := 0.U
          stickyBitAfterShift := 0.U
        }
      }

      // Exact cancellation gives +0, except under RDN where it gives -0.
      val resSign = Mux(
        sumIsZero,
        (step1.subtract && io.roundingMode === RoundingMode.RDN).asUInt,
        step1.signX ^ sumNegative
      )
    }
  }

  // Select the far/close result, then round once for both paths.
  val step3 = prefix("step3") {
    new {
      // The only path-selection criterion is expDiff; close handles both
      // addition and subtraction.
      val useFar = step1.expDiff >= 2.U

      val resSign = Mux(useFar, step2_far.resSign, step2_close.resSign)
      val resExp = Mux(useFar, step2_far.resExp, step2_close.resExp)
      val resMan = Mux(useFar, step2_far.resMan, step2_close.resMan)
      val roundBitAfterShift = Mux(
        useFar,
        step2_far.roundBitAfterShift,
        step2_close.roundBitAfterShift
      )
      val stickyBitAfterShift = Mux(
        useFar,
        step2_far.stickyBitAfterShift,
        step2_close.stickyBitAfterShift
      )

      // Decide whether to increment the truncated mantissa.  The increment is
      // one bit and may carry out of the mantissa.
      val increment = Common.roundingLogic(
        io.roundingMode,
        resSign,
        roundBitAfterShift,
        stickyBitAfterShift,
        resMan(0)
      )
      // resManAfterPlus: mBits+1.
      val resManAfterPlus = resMan +& increment

      // On mantissa carry, clear the mantissa and increment the exponent.
      // resManFinal: mBits.
      val carryAfterPlus = resManAfterPlus(fmt.mBits)
      val resManFinal =
        Mux(carryAfterPlus, 0.U(fmt.mBits.W), resManAfterPlus(fmt.mBits - 1, 0))

      // expAdj is the adjusted unbiased exponent, SInt(eBits).
      // Underflow/overflow are ignored.
      val expAdj =
        Mux(carryAfterPlus, resExp + 1.S, resExp)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Add the bias and pack the result.  For normal results, step3.expAdj is
      // the unbiased exponent.  For subnormal/zero results it is -bias, so the
      // biased exponent is 0.
      val resExp = step3.expAdj + fmt.bias.S

      io.res := fmt.compose(
        step3.resSign,
        // Keep the low eBits bits as the exponent field.  Overflow is not
        // handled here.
        resExp.asUInt(fmt.eBits - 1, 0),
        step3.resManFinal
      )

      // Exception flags are not implemented.
      io.flags := FloatFlags.zero
    }
  }
}
