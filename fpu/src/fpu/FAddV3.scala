package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FAdd V3: normal/subnormal operands and normal/subnormal results only, with
  * five rounding modes.
  *
  * Compared with V2, V3 supports negative inputs and adds subnormal handling.
  * When the operands have different signs, their significands are subtracted
  * instead of added. If the result is negative, its sign bit is flipped.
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
  *   - If the leading one moves one bit left (shift the significand right by
  *     one): roundNew = the LSB shifted out, and stickyNew = sticky | round |
  *     guard.
  *   - If the leading one stays unchanged: roundNew = guard, and stickyNew =
  *     sticky | round.
  *   - If the leading one moves one bit right (shift the significand left by
  *     one): lsbNew = guard, roundNew = round, and stickyNew = sticky. This is
  *     why the extra guard bit is required.
  *
  * The final increment is then determined from roundNew and stickyNew using the
  * same rounding logic as FMul.
  *
  * Close case: |expX - expY| <= 1
  *
  * This case handles both addition and subtraction; the far/close split depends
  * only on expDiff, not on the operation.  Cancellation may occur, but the exact
  * sum can still be computed easily.  Align X to expY, add or subtract exactly,
  * and then normalize the result to a normal or subnormal number.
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
      // expAActual/expBActual: SInt(eBits), range [eMin, eMax] =
      // [1 - bias, bias] for normal/subnormal inputs.  For fp32: 8 bits, [-126, 127].
      val expAActual =
        Mux(isSubnormalA, (1 - fmt.bias).S, expA.asSInt - fmt.bias.S)
      val expBActual =
        Mux(isSubnormalB, (1 - fmt.bias).S, expB.asSInt - fmt.bias.S)

      // Restore the implicit leading one for normal inputs.  manXActual is mBits + 1 bits and
      // lies in [1, 2^(mBits + 1)).
      val manAActual = Mux(isSubnormalA, manA, manA + (1 << fmt.mBits).U)
      val manBActual = Mux(isSubnormalB, manB, manB + (1 << fmt.mBits).U)

      // Sort A and B by exponent: the larger becomes X, the smaller becomes Y,
      // so expX >= expY.  signX/signY are 1 bit, expX/expY are eBits, and
      // manX/manY are mBits.
      val signX = Wire(UInt(1.W))
      val expX = Wire(UInt(fmt.eBits.W))
      val manX = Wire(UInt(fmt.mBits.W))
      val signY = Wire(UInt(1.W))
      val expY = Wire(UInt(fmt.eBits.W))
      val manY = Wire(UInt(fmt.mBits.W))
      val expXActual = Wire(SInt(fmt.eBits.W))
      val expYActual = Wire(SInt(fmt.eBits.W))
      val manXActual = Wire(UInt((fmt.mBits + 1).W))
      val manYActual = Wire(UInt((fmt.mBits + 1).W))
      // Compute the absolute exponent diff
      val expDiff = Wire(UInt(fmt.eBits.W))
      val bLarger = expA < expB
      // when expA < expB, expAActual <= expBActual holds
      when(bLarger) {
        // B is the larger one, considering only exponent
        signX := signB
        expX := expB
        manX := manB
        expXActual := expBActual
        manXActual := manBActual
        signY := signA
        expY := expA
        manY := manA
        expYActual := expAActual
        manYActual := manAActual
        expDiff := (expBActual - expAActual).asUInt
      }.otherwise {
        // A is the larger one
        signX := signA
        expX := expA
        manX := manA
        expXActual := expAActual
        manXActual := manAActual
        signY := signB
        expY := expB
        manY := manB
        expYActual := expBActual
        manYActual := manBActual
        expDiff := (expAActual - expBActual).asUInt
      }

      // Next, when the signs are different, we need to subtract instead of add.
      val subtract = signA =/= signB
    }
  }

  // far case: expDiff >= 2
  val step2_far = prefix("step2_far") {
    new {
      // manXSigned/manYSigned: mBits + 3. The raw mantissa is mBits + 1 bits wide.
      // Considering potential mBits + 2 bits wide. Add sign bit, so mBits + 3 bits.
      val manXSigned =
        step1.manXActual.pad(fmt.mBits + 3)
      // For subtraction, negate.
      val manYSigned = Mux(
        step1.subtract,
        -step1.manYActual.pad(fmt.mBits + 3),
        step1.manYActual.pad(fmt.mBits + 3)
      )

      // Align Y to X: right-shift Y by expDiff.
      // The shifted-out part of Y contributes
      // `guardBit` (the first discarded bit), `roundBit` (the second discarded
      // bit) and `stickyBit` (the OR of all lower discarded bits). Use signed
      // right shift.
      val manYAfterShift =
        (manYSigned.asSInt >> step1.expDiff).asUInt

      // guardBit is Y's first discarded bit, at position rightShift - 1.
      val guardBit = WireInit(false.B)
      for (i <- 0 until (fmt.mBits + 3)) {
        when(step1.expDiff === (i + 1).U) {
          guardBit := manYSigned(i)
        }
      }
      // when overflow, use the sign bit
      when(step1.expDiff >= (fmt.mBits + 4).U) {
        guardBit := manYSigned(fmt.mBits + 2)
      }

      // roundBit is Y's second discarded bit, at position rightShift - 2.
      val roundBit = WireInit(false.B)
      for (i <- 0 until (fmt.mBits + 3)) {
        when(step1.expDiff === (i + 2).U) {
          roundBit := manYSigned(i)
        }
      }
      // when overflow, use the sign bit
      when(step1.expDiff >= (fmt.mBits + 5).U) {
        roundBit := manYSigned(fmt.mBits + 2)
      }

      // stickyBit is the OR of all Y bits below the round bit.
      val stickyBit = (Seq
        .tabulate(fmt.mBits + 3) { i =>
          Mux(step1.expDiff > (i + 2).U, manYSigned(i), false.B)
        })
        .reduce(_ || _)

      // Add the aligned mantissas. width: mBits + 3.
      val sum = manXSigned + manYAfterShift

      // The result mantissa without leading one, width: mBits.
      val resMan = Wire(UInt(fmt.mBits.W))
      // The exponent of the result, width: eBits.
      val resExp = Wire(SInt(fmt.eBits.W))

      // The round/sticky bit after shift
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      // Three cases: the leading one is at bit mBits-1, mBits, or mBits+1.
      // Case 1: the leading one bit is at mBits+1.
      when(sum(fmt.mBits + 1)) {
        resMan := sum(fmt.mBits, 1)
        resExp := step1.expXActual + 1.S
        // roundNew = the LSB shifted out
        roundBitAfterShift := sum(0)
        // stickyNew = sticky | round | guard
        stickyBitAfterShift := stickyBit | roundBit | guardBit
      }.elsewhen(sum(fmt.mBits)) {
        // Case 2: the leading one bit is at mBits.
        resMan := sum(fmt.mBits - 1, 0)
        resExp := step1.expXActual
        // roundNew = guard
        roundBitAfterShift := guardBit
        // stickyNew = sticky | round
        stickyBitAfterShift := stickyBit | roundBit
      }.otherwise {
        // Case 3: the leading one bit is at mBits - 1.
        resMan := Cat(sum(fmt.mBits - 2, 0), guardBit)
        resExp := step1.expXActual - 1.S
        // roundNew = round
        roundBitAfterShift := roundBit
        // stickyNew = sticky
        stickyBitAfterShift := stickyBit
      }

      // Decide whether to increment the truncated mantissa.  increment is
      // 1 bit; it may carry out of the mantissa.
      val increment = FMul.roundingLogic(
        io.roundingMode,
        step1.signX,
        roundBitAfterShift,
        stickyBitAfterShift,
        resMan(0)
      )
      // resManAfterPlus: mBits + 1.
      val resManAfterPlus = resMan +& increment

      // On mantissa carry, clear the mantissa and increment the exponent.
      // resManFinal: mBits.
      val carryAfterPlus = resManAfterPlus(fmt.mBits)
      val resManFinal =
        Mux(carryAfterPlus, 0.U(fmt.mBits.W), resManAfterPlus(fmt.mBits - 1, 0))

      // expAdj: SInt(eBits).  Underflow/overflow are ignored.
      val expAdj =
        Mux(carryAfterPlus, resExp + 1.S, resExp)

      // The sign of results is the sign of X.
      val resSign = step1.signX
    }
  }

  // close case: expDiff <= 1
  val step2_close = prefix("step2_close") {
    new {
      // Align both mantissa to expY
      // For X, shift left by expDiff
      // How many bits are required? manXActual is mBits+1 bits.
      // Consider left shift by one: mBits+2 bits. Consider overflow: mBits+3 bits. Consider sign bit: mBits+4 bits.
      val manXSigned =
        (step1.manXActual.pad(fmt.mBits + 4) << step1.expDiff).asSInt

      // For Y, also mBits+3 bits.
      // For subtraction, negate.
      val manYSigned = Mux(
        step1.subtract,
        -step1.manYActual.pad(fmt.mBits + 4),
        step1.manYActual.pad(fmt.mBits + 4)
      ).asSInt

      // Compute sum
      val sum = manXSigned + manYSigned

      // Compute absolute value, and negate result's sign if negative
      val sumNegative = sum < 0.S
      // Subtraction needs mBits+2 bits.  Addition with expDiff = 1 can reach
      // bit mBits+2, so keep mBits+3 bits here.
      val sumAbsolute = Mux(sumNegative, -sum, sum)(fmt.mBits + 2, 0)

      // The result mantissa without leading one, width: mBits.
      val resMan = Wire(UInt(fmt.mBits.W))
      // The exponent of the result, width: eBits.
      val resExp = Wire(SInt(fmt.eBits.W))

      // The round/sticky bit after shift
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      val sumIsZero = sumAbsolute === 0.U

      // Case 1: addition with expDiff = 1 overflowed into bit mBits+2.
      when(sumAbsolute(fmt.mBits + 2)) {
        resMan := sumAbsolute(fmt.mBits + 1, 2)
        resExp := step1.expYActual + 2.S
        roundBitAfterShift := sumAbsolute(1)
        stickyBitAfterShift := sumAbsolute(0)
      }.elsewhen(sumAbsolute(fmt.mBits + 1)) {
        // Case 2: sumAbsolute(mBits+1) == 1
        // Then, we can normalize easily:
        resMan := sumAbsolute(fmt.mBits, 1)
        resExp := step1.expYActual + 1.S
        roundBitAfterShift := sumAbsolute(0)
        stickyBitAfterShift := 0.U
      }.otherwise {
        // Case 3: the leading one is lower or equal to mBits, the original location
        // Count leading zeros in the range of (mBits, 0)
        val leadingZeros = Wire(UInt(log2Ceil(fmt.mBits + 2).W))
        // fallback when sumAbsolute === 0
        leadingZeros := (fmt.mBits + 1).U
        for (i <- 0 until (fmt.mBits + 1)) {
          when(sumAbsolute(i)) {
            leadingZeros := (fmt.mBits - i).U
          }
        }

        // The final exponent
        // Use pad to avoid highest bit reused as sign bit
        // Use -& to handle potential overflow/underflow
        val expNorm = step1.expYActual -& leadingZeros
          .pad(log2Ceil(fmt.mBits + 2) + 1)
          .asSInt

        // Check if in subnormal range.  Exact cancellation must produce zero.
        val outputSubnormal = expNorm < fmt.eMin.S
        when(sumIsZero) {
          resMan := 0.U
          resExp := (-fmt.bias).S
          roundBitAfterShift := 0.U
          stickyBitAfterShift := 0.U
        }.elsewhen(outputSubnormal) {
          // in subnormal range, shift left
          val leftShift = (step1.expYActual - fmt.eMin.S).asUInt
          resMan := (sumAbsolute << leftShift)(fmt.mBits - 1, 0)
          resExp := (-fmt.bias).S
          roundBitAfterShift := 0.U
          stickyBitAfterShift := 0.U
        }.otherwise {
          // in normal range, normalize
          resMan := (sumAbsolute << leadingZeros)(fmt.mBits - 1, 0)
          resExp := expNorm
          roundBitAfterShift := 0.U
          stickyBitAfterShift := 0.U
        }
      }

      val resSign = Mux(
        sumIsZero,
        (step1.subtract && io.roundingMode === RoundingMode.RDN).asUInt,
        step1.signX ^ sumNegative
      )

      // Decide whether to increment the truncated mantissa.  increment is
      // 1 bit; it may carry out of the mantissa.
      val increment = FMul.roundingLogic(
        io.roundingMode,
        resSign,
        roundBitAfterShift,
        stickyBitAfterShift,
        resMan(0)
      )
      // resManAfterPlus: mBits + 1.
      val resManAfterPlus = resMan +& increment

      // On mantissa carry, clear the mantissa and increment the exponent.
      // resManFinal: mBits.
      val carryAfterPlus = resManAfterPlus(fmt.mBits)
      val resManFinal =
        Mux(carryAfterPlus, 0.U(fmt.mBits.W), resManAfterPlus(fmt.mBits - 1, 0))

      // expAdj: SInt(eBits).  Underflow/overflow are ignored.
      val expAdj =
        Mux(carryAfterPlus, resExp + 1.S, resExp)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Add the bias and pack the result.  resExp is eBits + 1 signed bits;
      // for a normal result the biased exponent is in [1, 2*bias]
      // (fp32: [1, 254]).
      val useFar = step1.expDiff >= 2.U

      // Mux from far/close path
      val resSign = Mux(useFar, step2_far.resSign, step2_close.resSign)
      val resExp =
        Mux(useFar, step2_far.expAdj, step2_close.expAdj) + fmt.bias.S
      val resManFinal =
        Mux(useFar, step2_far.resManFinal, step2_close.resManFinal)

      io.res := fmt.compose(
        resSign,
        // Keep the low eBits bits as the exponent field; results outside the
        // normal range are not handled here.
        resExp.asUInt(fmt.eBits - 1, 0),
        resManFinal
      )

      // Not implemented.
      io.flags := FloatFlags.zero
    }
  }
}
