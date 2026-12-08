package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FAdd V5: full input domain (zero, normal, subnormal, infinity, NaN) and full
  * result domain (including overflow), with five rounding modes.
  *
  * V5 adds IEEE-754 exception flags to V4. NaNs are canonicalized to a positive
  * quiet NaN; payloads and signs are ignored.
  *
  * Flags:
  *
  * {{{
  * invalid        -- sNaN input, or -infinity + infinity, or infinity - infinity
  * overflow       -- rounded exponent exceeds eMax
  * underflow      -- tiny (per io.tininessMode) and inexact
  * inexact        -- a discarded bit is non-zero, or overflow
  * divide_by_zero -- always false for addition
  * }}}
  */
class FAddV5(val fmt: FloatFmt) extends RawModule {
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
      // The exponent of the result, width: eBits+1 to preserve overflow.
      val resExp = Wire(SInt((fmt.eBits + 1).W))

      // Round/sticky bits after normalization.
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      // Normalize according to the position of the leading one.  It can be at
      // bit mBits-1, mBits, or mBits+1.
      // Case 1: the leading one is at mBits+1.
      when(sum(fmt.mBits + 1)) {
        resMan := sum(fmt.mBits, 1)
        // Use +& so the overflow bit is preserved.
        resExp := step1.expXActual +& 1.S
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
      // The exponent of the result, width: eBits+1 to preserve overflow.
      val resExp = Wire(SInt((fmt.eBits + 1).W))

      // Set for every exact product below 2^eMin.
      // This is the tininess-before-rounding candidate used in step4.
      val tinyAfterShift = WireDefault(false.B)

      // Round/sticky bits selected by step3.
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      // Exact cancellation must produce zero, regardless of expNorm.
      val sumIsZero = sumAbsolute === 0.U
      when(sumIsZero) {
        resMan := 0.U
        // -bias makes step4's + bias produce exponent field 0.
        resExp := (-fmt.bias).S
        roundBitAfterShift := 0.U
        stickyBitAfterShift := 0.U
      }.elsewhen(sumAbsolute(fmt.mBits + 2)) {
        // Addition with expDiff = 1 overflowed into bit mBits+2.
        resMan := sumAbsolute(fmt.mBits + 1, 2)
        // Use +& so the overflow bit is preserved.
        resExp := step1.expYActual +& 2.S
        roundBitAfterShift := sumAbsolute(1)
        stickyBitAfterShift := sumAbsolute(0)
      }.elsewhen(sumAbsolute(fmt.mBits + 1)) {
        // Leading one at mBits+1; shift right by one and keep bit 0 as round.
        resMan := sumAbsolute(fmt.mBits, 1)
        // Use +& so the overflow bit is preserved.
        resExp := step1.expYActual +& 1.S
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

          // The exact product is below 2^eMin; rounding may still promote it
          // to the smallest normal.
          tinyAfterShift := true.B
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
      when(resExp < (fmt.eMin - 1).S) {
        // Strictly below half the smallest normal: always tiny.
        tinyAfterRound := true.B
      }.elsewhen(resExp > (fmt.eMin - 1).S) {
        // At or above the smallest normal: never tiny.
        tinyAfterRound := false.B
      }.otherwise {
        // expMulAdj == eMin - 1: only an all-ones significand can carry.
        when(resMan === ((1 << fmt.mBits) - 1).U) {
          // Recompute the increment from step3 RS at normal precision.
          // This is the rounding that can cross into the smallest normal.
          val incrementForTiny = Common.roundingLogic(
            io.roundingMode,
            resSign,
            roundBitAfterShift,
            stickyBitAfterShift,
            resMan(0)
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

      // expAdj is the adjusted unbiased exponent, SInt(eBits+1).
      val expAdj =
        Mux(carryAfterPlus, resExp +& 1.S, resExp)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Biased exponent of the finite result.
      val resExp = Wire(UInt(fmt.eBits.W))

      // Mantissa of the finite result; overflow uses the maxFinite mantissa.
      val resManFinal = Wire(UInt(fmt.mBits.W))

      // Start with all flags clear.
      io.flags := FloatFlags.zero

      // Handle exponent overflow.  Select infinity or the largest finite
      // value from the rounding mode and result sign:
      //   RNE: infinity
      //   RNA: infinity
      //   RUP: +infinity, -maxFinite
      //   RDN: +maxFinite, -infinity
      //   RTZ: maxFinite
      // maxFinite has biased exponent 2^eBits-2 and all-ones mantissa.
      // step3.expAdj is one bit wider than the exponent field, so overflow is
      // still visible here.
      val expOverflow = step3.expAdj > fmt.eMax.S
      when(expOverflow) {

        // Overflow result depends on the rounding mode and sign.
        when(io.roundingMode === RoundingMode.RDN) {
          // Toward negative infinity.
          when(step3.resSign === 0.U) {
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
          when(step3.resSign === 0.U) {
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
        resExp := (step3.expAdj + fmt.bias.S).asUInt
        resManFinal := step3.resManFinal
      }

      // Select the final result from the special-value cases.  NaN has
      // priority, then infinity, then zero; otherwise use the finite path.
      // Every branch below assigns all three fields.
      // Widths: finalSign 1 bit, finalExp eBits, finalMan mBits.
      val finalSign = Wire(Bool())
      val finalExp = Wire(UInt(fmt.eBits.W))
      val finalMan = Wire(UInt(fmt.mBits.W))
      when(step1.isNaNA || step1.isNaNB) {
        // A or B is NaN: canonical qNaN.
        finalSign := false.B
        finalExp := fmt.expQNaN
        finalMan := fmt.manQNaN
        io.flags.invalid := step1.isSNaNA || step1.isSNaNB
      }.elsewhen(step1.isInfA && step1.isInfB) {
        // A and B are both infinity: infinity if same sign, qNaN otherwise.
        when(step1.signA === step1.signB) {
          finalSign := step1.signA
          finalExp := fmt.expInf
          finalMan := fmt.manInf
        }.otherwise {
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          io.flags.invalid := true.B
        }
      }.elsewhen(step1.isInfA) {
        // A is infinity, B is not: infinity with sign of A.
        finalSign := step1.signA
        finalExp := fmt.expInf
        finalMan := fmt.manInf
      }.elsewhen(step1.isInfB) {
        // B is infinity, A is not: infinity with sign of B.
        finalSign := step1.signB
        finalExp := fmt.expInf
        finalMan := fmt.manInf
      }.elsewhen(step1.isZeroA && step1.isZeroB) {
        // Both operands are zero: same-sign zeros keep their sign; opposite
        // signs produce +0, except under RDN where the result is -0.
        when(step1.signA === step1.signB) {
          finalSign := step1.signA
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }.otherwise {
          finalSign := io.roundingMode === RoundingMode.RDN
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }
      }.elsewhen(step1.isZeroA) {
        // A is zero, B is not: use B.
        finalSign := step1.signB
        finalExp := step1.expB
        finalMan := step1.manB
      }.elsewhen(step1.isZeroB) {
        // B is zero, A is not: use A.
        finalSign := step1.signA
        finalExp := step1.expA
        finalMan := step1.manA
      }.otherwise {
        // Both operands are finite non-zero.
        finalSign := step3.resSign
        finalExp := resExp
        finalMan := resManFinal

        // Detect overflow
        io.flags.overflow := expOverflow
        // Inexact when any bit was discarded, or on overflow.
        io.flags.inexact := step3.roundBitAfterShift || step3.stickyBitAfterShift || io.flags.overflow
        // IEEE 754 raises underflow only for a tiny result that is also
        // inexact; an exact subnormal has no underflow.
        when(io.tininessMode === TininessMode.Before) {
          // far path never signals tiny, only close path can
          io.flags.underflow := step2_close.tinyAfterShift && io.flags.inexact
        }.otherwise {
          io.flags.underflow := step3.tinyAfterRound && io.flags.inexact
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
