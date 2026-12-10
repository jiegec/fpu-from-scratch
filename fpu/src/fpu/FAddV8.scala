package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FAdd V8: full input domain (zero, normal, subnormal, infinity, NaN) and full
  * result domain (including overflow), with five rounding modes.
  *
  * V8 adds timing optimizations to the far path: handle addition/subtraction
  * and computation of guard/sticky/round bits in a unified way.
  */
class FAddV8(val fmt: FloatFmt) extends RawModule {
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

      // Use isSubnormalOrZeroA instead of isSubnormalA has better timing: only need to check against exp, not man
      // Also useful when zero is not considered and subnormal must be detected, e.g. in far path.
      val isSubnormalOrZeroA = expA === 0.U
      val isSubnormalOrZeroB = expB === 0.U

      // Convert the biased exponent field to an unbiased exponent.
      // expAActual/expBActual are SInt(eBits), ranging over [eMin, eMax] =
      // [1 - bias, bias] for normal/subnormal inputs.  For fp32: 8 bits,
      // [-126, 127].
      val expAActual =
        Mux(isSubnormalOrZeroA, (1 - fmt.bias).S, expA.asSInt - fmt.bias.S)
      val expBActual =
        Mux(isSubnormalOrZeroB, (1 - fmt.bias).S, expB.asSInt - fmt.bias.S)

      // Restore the implicit leading one for normal inputs.  manAActual and
      // manBActual are mBits+1 bits wide; normal values have bit mBits set.
      val manAActual = Mux(isSubnormalOrZeroA, manA, manA + (1 << fmt.mBits).U)
      val manBActual = Mux(isSubnormalOrZeroB, manB, manB + (1 << fmt.mBits).U)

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

  // Far case: expDiff >= 2, or addition when expDiff <= 1
  val step2_far = prefix("step2_far") {
    new {
      // For addition: right shift manYActual by expDiff bits,
      // Then, add to manXActual. For subtraction (expDiff >= 2): in previous versions, we need to negate manYActual first, then shift.
      // Guard is 1/2 LSB, round is 1/4 LSB, sticky is OR of the rest.
      // We need to keep these three bits, to handle two cases: MSB at mBits+1, or MSB at mBits.
      // Now, for V8, here's the optimization:
      // Instead of negate-then-shift, we use shift-then-negate. The problem is how to handle guard/round/sticky bits.
      // Consider negative numbers: they are ~manYActual+1. Since the hidden
      // lower bits are all zero (if we think the manYActual has infinite many
      // zero paddings), the +1 is always added to the bits previously
      // OR-ed into sticky bits. When can it carry from sticky to round?
      // e.g. manYActual = abcdefg, expDiff = 4.
      // for positive, guard = d, round = e, sticky = f | g.
      // Consider -manYActual = ~manYActual + 1.
      // considering ~manYActual: guard = ~d, round = ~e, sticky = ~(f | g).
      // Case 1: if f | g == 0, then f == 0 && g == 0, so the +1 does carry to round.
      // we need to add 1 to ~(abcde). And the result sticky is 0.
      // Case 2: if f | g == 1, then f == 1 or g == 1, so the +1 never carry to round.
      // we no longer need to add 1 to ~(abcde). And the result sticky is 1.
      // So, we can concatenate shifted value and sticky then invert, and plus one to the whole value:
      // For subtraction: ~Cat(abcde, sticky) + 1.
      // It computes to the correct value in both cases:
      // For Case 1, result is Cat(~(abcde)+1, 0.U(1.W)).
      // For Case 2, result is Cat(~(abcde), 1.U(1.W)).
      // For addition: Simply keep Cat(abcde, sticky), so the guard/round/sticky are unchanged.

      // Pad both X and Y to mBits+2 bits, then append two bits to Y for guard and round.
      val manXPad =
        step1.manXActual.pad(fmt.mBits + 2)
      val manYPad =
        Cat(step1.manYActual.pad(fmt.mBits + 2), 0.U(2.W))

      // Align Y to X by right-shifting it by expDiff.
      val manYAfterShift =
        manYPad >> step1.expDiff

      // Compute its sticky bit.
      // stickyBitOrig is the OR of all Y bits below the round bit.
      val stickyBitOrig = (Seq
        .range(0, fmt.mBits + 1)
        .map { i =>
          Mux(step1.expDiff > (i + 2).U, step1.manYActual(i), false.B)
        })
        .reduce(_ || _)

      // Concatenate manYAfterShift and stickyBitOrig
      val manYCat = Cat(manYAfterShift, stickyBitOrig)

      // Compute the final Y, add 1 when subtract
      val manYFinal =
        Mux(step1.subtract, ~manYCat, manYCat) + step1.subtract.asUInt

      // guardBit is Y's first discarded bit.
      val guardBit = manYFinal(2)
      // roundBit is Y's second discarded bit.
      val roundBit = manYFinal(1)
      // stickyBit is OR of the rest.
      val stickyBit = manYFinal(0)

      // Add the aligned mantissas.  Both operands and the sum fit in mBits+2
      // bits.
      // Drop the lowest three bits, which are really guard/round/sticky bits.
      val sum = manXPad + manYFinal(fmt.mBits + 4, 3)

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

      // Both operands subnormal (and therefore expDiff = 0): the exact sum
      // has no hidden leading one.  If it reaches bit mBits the result is the
      // smallest normal; otherwise it is already a subnormal.  No rounding or
      // normalization is needed in either case.
      // Use isSubnormalOrZeroA instead of isSubnormalA for better timing. Since
      // zero is handled separately, it is okay to do so.
      val bothSubnormal = step1.isSubnormalOrZeroA && step1.isSubnormalOrZeroB
      when(bothSubnormal) {
        resMan := sum(fmt.mBits - 1, 0)
        resExp := Mux(
          sum(fmt.mBits),
          (1 - fmt.bias).S, // smallest normal
          (-fmt.bias).S
        ) // subnormal
        roundBitAfterShift := false.B
        stickyBitAfterShift := false.B
      }

      // The result has the sign of X.
      val resSign = step1.signX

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

  // Close case: expDiff <= 1 and subtraction
  val step2_close = prefix("step2_close") {
    new {
      // Align both mantissas to expY.  X is shifted left by expDiff (0 or 1),
      // so it can occupy mBits+2 bits; a signed value needs one more bit for
      // the sign.  Y fits in mBits+3 as a signed value.
      val manXSigned = Mux(
        step1.expDiff(
          0
        ) === 0.U, // since expDiff can only be 0 or 1, checking the LSB is enough
        step1.manXActual,
        step1.manXActual << 1
      ).pad(fmt.mBits + 3).asSInt
      val manYSigned = step1.manYActual.pad(fmt.mBits + 3).asSInt

      // Compute both X-Y and Y-X, then keep the non-negative difference.
      // Close is subtraction only and |X<<expDiff - Y| < 2^(mBits+2), so the
      // magnitude fits in mBits+2 bits.  The signed differences still need
      // mBits+3 bits for their sign.
      val sumNegative = Wire(Bool())
      val sumAbsolute = Wire(UInt((fmt.mBits + 2).W))
      // Compute both differences and keep the non-negative one.  This avoids a
      // post-addition absolute-value step on the close path.
      val sum1 = manXSigned -& manYSigned
      val sum2 = manYSigned -& manXSigned
      when(sum1 < 0.S) {
        sumAbsolute := sum2.asUInt
        sumNegative := true.B
      }.otherwise {
        sumAbsolute := sum1.asUInt
        sumNegative := false.B
      }

      // Mantissa bits of the result; width: mBits.
      val resMan = Wire(UInt(fmt.mBits.W))
      // The exponent of the result, width: eBits+1 to preserve overflow.
      val resExp = Wire(SInt((fmt.eBits + 1).W))

      // Round/sticky bits selected by step3.
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      // Exact cancellation must produce zero, regardless of expNorm.
      val sumIsZero = sumAbsolute === 0.U

      // Exact cancellation gives +0, except under RDN where it gives -0.
      val resSign = Mux(
        sumIsZero,
        (step1.subtract && io.roundingMode === RoundingMode.RDN).asUInt,
        step1.signX ^ sumNegative
      )

      when(sumIsZero) {
        resMan := 0.U
        // -bias makes step4's + bias produce exponent field 0.
        resExp := (-fmt.bias).S
        // result is exact
        roundBitAfterShift := 0.U
        stickyBitAfterShift := 0.U
      }.elsewhen(sumAbsolute(fmt.mBits + 1)) {
        // Leading one at mBits+1; shift right by one and keep bit 0 as round.
        val man = sumAbsolute(fmt.mBits, 1)
        // Use +& so the overflow bit is preserved.
        resExp := step1.expYActual +& 1.S

        // Consider potential rounding here
        roundBitAfterShift := sumAbsolute(0)
        stickyBitAfterShift := 0.U
        val increment = Common.roundingLogic(
          io.roundingMode,
          resSign,
          roundBitAfterShift,
          stickyBitAfterShift,
          man(0)
        )
        // It is impossible to overflow, because of subtraction.
        resMan := Mux(increment, man + 1.U, man)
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
          // result is exact
          roundBitAfterShift := 0.U
          stickyBitAfterShift := 0.U
        }.otherwise {
          // Normal result: left-normalize the exact sum.  No bits are lost.
          resMan := (sumAbsolute << leadingZeros)(fmt.mBits - 1, 0)
          resExp := expNorm
          // result is exact
          roundBitAfterShift := 0.U
          stickyBitAfterShift := 0.U
        }
      }

    }
  }

  // Select the far/close result.
  val step3 = prefix("step3") {
    new {
      // Path-selection criteria:
      //   far:   expDiff >= 2, or any addition
      //   close: expDiff <= 1 and subtraction
      val useFar = step1.expDiff >= 2.U || !step1.subtract

      val resSign = Mux(useFar, step2_far.resSign, step2_close.resSign)

      // Select result man and exp.
      val resManFinal = Mux(useFar, step2_far.resManFinal, step2_close.resMan)
      val expAdj = Mux(useFar, step2_far.expAdj, step2_close.resExp)

      // Select round/sticky bit for inexact detection.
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
    }
  }

  val step4 = prefix("step4") {
    new {
      // Biased exponent of the finite result.
      val resExp = Wire(UInt(fmt.eBits.W))

      // Mantissa of the finite result; overflow uses the maxFinite mantissa.
      val resManFinal = Wire(UInt(fmt.mBits.W))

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
      when(step3.expAdj > fmt.eMax.S) {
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

      // Default every flag to zero; only the branches below raise one.
      io.flags := FloatFlags.zero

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
        // A signaling NaN makes the operation invalid; a quiet NaN does not.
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
          // Adding opposite-signed infinities is invalid.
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

        // Overflow is always inexact; otherwise any discarded bit is.
        io.flags.overflow := step3.expAdj > fmt.eMax.S
        io.flags.inexact := step3.roundBitAfterShift ||
          step3.stickyBitAfterShift || io.flags.overflow
        // Underflow is not assigned: for addition it is always zero, as
        // explained in the class comment.
      }
      io.res := fmt.compose(
        finalSign,
        finalExp,
        finalMan
      )

    }
  }
}
