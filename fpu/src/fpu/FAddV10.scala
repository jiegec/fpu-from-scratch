package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FAdd V10: full input domain (zero, normal, subnormal, infinity, NaN) and
  * full result domain (including overflow), with five rounding modes.
  *
  * V10 packs the aligned addend's guard/round/sticky bits into the low three
  * bits of the sum. Each normalization case then selects a slice of this packed
  * value, keeping the discarded bits attached to the significand. The exponent
  * difference is derived from the biased exponent fields (see the step1
  * comments).
  */
class FAddV10(val fmt: FloatFmt) extends RawModule {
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

      // Map zero/subnormal exponent fields to 1.  Their unbiased exponent is
      // 1 - bias, which is exactly what field 1 represents after bias removal.
      // Therefore the field difference equals the actual exponent difference
      // for every input class, including the subnormal/min-normal boundary.
      val expABiased =
        Mux(isSubnormalOrZeroA, 1.U, expA)
      val expBBiased =
        Mux(isSubnormalOrZeroB, 1.U, expB)

      // Subtract the biased fields in a one-bit-wider unsigned domain.  The
      // extra bit holds the sign, so -& produces a signed difference in
      // [-(2*bias), 2*bias] without wrapping.  The sign also selects the
      // larger operand, replacing a separate exponent comparator.
      val expDiffSigned =
        (Cat(0.U(1.W), expABiased) -& Cat(0.U(1.W), expBBiased)).asSInt

      // Remove the bias for the exponents that feed normalization and output.
      // expABiased is UInt, so for subnormal inputs the subtraction wraps;
      // interpreting the low eBits as signed two's complement still gives
      // exactly 1 - bias.  The unbiased range [1 - bias, bias] fits in
      // SInt(eBits), so the conversion is exact.
      val expAActual = (expABiased - fmt.bias.U).asSInt
      val expBActual = (expBBiased - fmt.bias.U).asSInt

      // Restore the implicit leading one for normal inputs.  manAActual and
      // manBActual are mBits+1 bits wide; normal values have bit mBits set.
      val manAActual = Mux(isSubnormalOrZeroA, manA, manA + (1 << fmt.mBits).U)
      val manBActual = Mux(isSubnormalOrZeroB, manB, manB + (1 << fmt.mBits).U)

      // Sort A and B by the sign of the biased-field difference.  On equal
      // exponents expDiffSigned is zero, so A becomes X (ties keep A first).
      // expDiff is the absolute field difference, which equals the actual
      // exponent difference because of the subnormal mapping above.
      val signX = Wire(UInt(1.W))
      val expXActual = Wire(SInt(fmt.eBits.W))
      val manXActual = Wire(UInt((fmt.mBits + 1).W))
      val signY = Wire(UInt(1.W))
      val expYActual = Wire(SInt(fmt.eBits.W))
      val manYActual = Wire(UInt((fmt.mBits + 1).W))
      // expDiffSigned is at most 2*bias in magnitude, so its absolute value
      // fits in eBits unsigned; assigning to expDiff truncates only the
      // zero/sign extension bit.
      val expDiff = Wire(UInt(fmt.eBits.W))
      val bLarger = expDiffSigned < 0.S
      when(bLarger) {
        // B has the larger exponent.
        signX := signB
        expXActual := expBActual
        manXActual := manBActual
        signY := signA
        expYActual := expAActual
        manYActual := manAActual
        expDiff := (-expDiffSigned).asUInt
      }.otherwise {
        // A has the larger or equal exponent field.
        signX := signA
        expXActual := expAActual
        manXActual := manAActual
        signY := signB
        expYActual := expBActual
        manYActual := manBActual
        expDiff := expDiffSigned.asUInt
      }

      // Different signs mean that the mantissas are subtracted.
      val subtract = signA =/= signB
    }
  }

  // Far case: expDiff >= 2, or addition when expDiff <= 1
  val step2_far = prefix("step2_far") {
    new {
      // Far-path Y alignment without pre-negating Y.
      //
      // Core idea: align Y as a fixed-point number first, then negate that
      // aligned value.  This works because guard/round/sticky completely
      // describe the discarded low bits as far as rounding is concerned, and
      // two's-complement negation of the aligned value keeps those bits
      // correct.
      //
      // Let d = expDiff, H = Y >> d, and R = Y mod 2^d.  The magnitude
      // aligned to X is the fixed-point value
      //
      //   A = H + R / 2^d.
      //
      // Addition uses A.  Subtraction uses -A, i.e. the two's-complement
      // negation of the same aligned fixed-point value.  Negating after
      // alignment is not the same as negating Y and then shifting, which is
      // why guard/round/sticky need a careful treatment.
      //
      // We keep only the top two bits of R plus an OR of the rest:
      //
      //   Y = ... a b c d e f g   (MSB ... LSB)
      //   d = 4
      //   H = abc
      //   guard = d, round = e, sticky = S = f | g
      //
      // The aligned addend is then represented as
      //
      //   C = Cat(H, guard, round, S) = Cat(abcde, S).
      //
      // For addition, C is the addend.  For subtraction, compute ~C + 1.
      //
      // Why S is enough for the negation:
      //
      //   S == 0: every discarded bit is 0.  Complementing C makes the low
      //   S bit 1, so the +1 propagates through it into round and, if needed,
      //   further left.  The carry gives the correct two's-complement result:
      //
      //     ~Cat(abcde, 0) + 1 = Cat(~(abcde) + 1, 0)
      //
      //   S == 1: at least one discarded bit is 1, so complementing C makes
      //   some bit below round 0.  The +1 stops there instead of reaching
      //   round.  Guard and round are simply complemented, and sticky stays 1:
      //
      //     ~Cat(abcde, 1) + 1 = Cat(~(abcde), 1)
      //
      // In both cases the low three bits of ~C + 1 are the correct
      // guard/round/sticky of -A, and the upper bits are the shifted negative
      // significand.  This is exactly the fixed-point negation of A, so no
      // separate subtractor for Y is needed.  It also holds when Y is shifted
      // out completely: S becomes the OR of all Y bits, and ~C + 1 produces
      // the all-ones representation of a tiny negative addend.

      val manXPad =
        step1.manXActual.pad(fmt.mBits + 2)
      val manYPad =
        Cat(step1.manYActual.pad(fmt.mBits + 2), 0.U(2.W))

      // Logical shift of the magnitude.  Bits 1 and 0 are guard and round.
      // The bits shifted out below them are not lost: they are OR-ed into
      // stickyBitOrig.  For expDiff == 0/1 (addition only) the two appended
      // zeros make guard/round come out as 0/0 or Y[0]/0.  If expDiff is
      // larger than the padded width, the shifted magnitude becomes zero.
      val manYAfterShift =
        manYPad >> step1.expDiff

      // OR of the Y bits below round before the shift; in the example above
      // this is f | g.  The condition expDiff > i+2 selects exactly the Y
      // bits below round (i <= expDiff-3); for expDiff < 2 it selects nothing,
      // and for a fully shifted-out Y it ORs all Y bits.
      val stickyBitOrig = (Seq
        .range(0, fmt.mBits + 1)
        .map { i =>
          Mux(step1.expDiff > (i + 2).U, step1.manYActual(i), false.B)
        })
        .reduce(_ || _)

      // Place sticky below guard/round, so one conditional negate handles all
      // three discarded bits together.  The low bits of manYCat are
      // [guard, round, sticky].
      val manYCat = Cat(manYAfterShift, stickyBitOrig)

      // Addition keeps the shifted magnitude.  Subtraction computes
      // ~manYCat + 1.  The +1 may carry into round, guard, or the high bits,
      // or may stop at sticky; in all cases the resulting low three bits are
      // the guard/round/sticky of the negative addend.
      val manYFinal =
        Mux(step1.subtract, ~manYCat, manYCat) + step1.subtract.asUInt

      // After the optional negation, bits 2, 1, and 0 of manYFinal are guard,
      // round, and sticky; the bits above them are the aligned significand.
      //
      // Add the high parts and keep the three discarded bits in the low bits
      // of the result:
      //
      //   sum = Cat(sumHigh, guard, round, sticky)
      //
      // where sumHigh = manXPad + manYFinal(mBits+4, 3).  sumHigh is mBits+2
      // bits wide, including the possible carry into its top bit.  Keeping
      // G/R/S in the same vector lets the normalization cases below select the
      // mantissa and its discarded bits with one slice instead of separately
      // muxing resMan, round, and sticky.
      val sum = Cat(manXPad + manYFinal(fmt.mBits + 4, 3), manYFinal(2, 0))

      // Mantissa bits of the result; width: mBits.
      val resMan = Wire(UInt(fmt.mBits.W))
      // The exponent of the result, width: eBits+1 to preserve overflow.
      val resExp = Wire(SInt((fmt.eBits + 1).W))

      // Round/sticky bits after normalization.
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())

      // Normalize according to the position of the leading one in sumHigh,
      // i.e. sum(mBits+3, 3).  The low three bits of sum are G/R/S, so every
      // slice below is shifted by three relative to the old high-only sum.
      //
      // Case 1: the leading one is at sumHigh(mBits+1), which is sum(mBits+4).
      when(sum(fmt.mBits + 4)) {
        // resMan = sumHigh(mBits,1) = sum(mBits+3,4).
        resMan := sum(fmt.mBits + 3, 4)
        // Use +& so the overflow bit is preserved.
        resExp := step1.expXActual +& 1.S
        // roundNew = the LSB shifted out.
        roundBitAfterShift := sum(3)
        // stickyNew = sticky | round | guard.
        stickyBitAfterShift := sum(2, 0).orR
      }.elsewhen(sum(fmt.mBits + 3)) {
        // Case 2: the leading one is at sumHigh(mBits) = sum(mBits+3).
        // resMan = sumHigh(mBits-1,0) = sum(mBits+2,3).
        resMan := sum(fmt.mBits + 2, 3)
        resExp := step1.expXActual
        // roundNew = guard.
        roundBitAfterShift := sum(2)
        // stickyNew = sticky | round.
        stickyBitAfterShift := sum(1, 0).orR
      }.otherwise {
        // Case 3: the leading one is at sumHigh(mBits-1).
        // resMan = Cat(sumHigh(mBits-2,0), guard) = sum(mBits+1,2).
        resMan := sum(fmt.mBits + 1, 2)
        resExp := step1.expXActual - 1.S
        // roundNew = round.
        roundBitAfterShift := sum(1)
        // stickyNew = sticky.
        stickyBitAfterShift := sum(0)
      }

      // Both operands subnormal (and therefore expDiff = 0): the exact sum
      // has no hidden leading one.  If it reaches bit mBits the result is the
      // smallest normal; otherwise it is already a subnormal.  No rounding or
      // normalization is needed in either case.
      // Use isSubnormalOrZeroA instead of isSubnormalA for better timing. Since
      // zero is handled separately, it is okay to do so.
      val bothSubnormal = step1.isSubnormalOrZeroA && step1.isSubnormalOrZeroB
      when(bothSubnormal) {
        // sumHigh(mBits-1,0) = sum(mBits+2,3); the carry that selects the
        // smallest normal is sumHigh(mBits) = sum(mBits+3).
        resMan := sum(fmt.mBits + 2, 3)
        resExp := Mux(
          sum(fmt.mBits + 3),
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
