package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FAdd V11: full input domain (zero, normal, subnormal, infinity, NaN) and
  * full result domain (including overflow), with five rounding modes.
  *
  * Exponent fields stay biased from step1 through the result.  The far path
  * computes the three normalization cases in parallel and rounds each by
  * injecting a mode-dependent constant into the low guard/round/sticky bits;
  * the truncated result is the rounded mantissa.  Round-to-nearest-even
  * resolves its tie correction from the low bits after injection.  The close
  * path uses the same injection for its single rounding case.  Final mantissa,
  * exponent, overflow, and flags are selected with Mux1H.
  */
class FAddV11(val fmt: FloatFmt) extends RawModule {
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

      // Restore the implicit leading one for normal inputs.  manAActual and
      // manBActual are mBits+1 bits wide; normal values have bit mBits set.
      val manAActual = Mux(isSubnormalOrZeroA, manA, manA + (BigInt(1) << fmt.mBits).U)
      val manBActual = Mux(isSubnormalOrZeroB, manB, manB + (BigInt(1) << fmt.mBits).U)

      // Sort A and B by exponent field: A becomes X on ties.  Zero/subnormal
      // fields are mapped to 1 (biased eMin) before the comparison and the
      // difference, so expDiff is the true exponent difference even at the
      // subnormal/min-normal boundary.
      val signX = Wire(UInt(1.W))
      val manXActual = Wire(UInt((fmt.mBits + 1).W))
      val signY = Wire(UInt(1.W))
      val manYActual = Wire(UInt((fmt.mBits + 1).W))
      val expDiff = Wire(UInt(fmt.eBits.W))
      val expXBiased = Wire(UInt(fmt.eBits.W))
      val expYBiased = Wire(UInt(fmt.eBits.W))
      val expAField = Mux(isSubnormalOrZeroA, 1.U, expA)
      val expBField = Mux(isSubnormalOrZeroB, 1.U, expB)
      val expDiffSigned =
        expAField.pad(fmt.eBits + 1).asSInt -
          expBField.pad(fmt.eBits + 1).asSInt
      val bLarger = expDiffSigned < 0.S
      when(bLarger) {
        // B has the larger exponent.
        signX := signB
        manXActual := manBActual
        signY := signA
        manYActual := manAActual
        expXBiased := expBField
        expYBiased := expAField
        expDiff := (-expDiffSigned).asUInt(fmt.eBits - 1, 0)
      }.otherwise {
        // A has the larger or equal exponent.
        signX := signA
        manXActual := manAActual
        signY := signB
        manYActual := manBActual
        expXBiased := expAField
        expYBiased := expBField
        expDiff := expDiffSigned.asUInt(fmt.eBits - 1, 0)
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
      // mantissa.  This is exactly the fixed-point negation of A, so no
      // separate subtractor for Y is needed.  It also holds when Y is shifted
      // out completely: S becomes the OR of all Y bits, and ~C + 1 produces
      // the all-ones representation of a tiny negative addend.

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
      // this is f | g.  The mask keeps the low expDiff bits of the padded
      // magnitude, which leaves exactly the Y bits below the round position.
      // When expDiff reaches the padded width, the clamped shift selects the
      // whole magnitude and therefore all Y bits.
      val manYWidth = manYPad.getWidth
      val shiftExceedsWidth = step1.expDiff >= manYWidth.U
      val maskShift =
        Mux(shiftExceedsWidth, 0.U, manYWidth.U - step1.expDiff)
      val stickyMask = Mux(
        shiftExceedsWidth,
        Fill(manYWidth, 1.U),
        (~0.U(manYWidth.W) >> maskShift)
      )
      val stickyBitOrig = (manYPad & stickyMask).orR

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

      // Fixed-bit far-path composition.  X is shifted left by 3 so the
      // three low bits of the sum hold guard/round/sticky.  manYFinal already
      // has the same low-bit layout and, for subtraction, its two's
      // complement.
      val manXAdder = Cat(0.U(1.W), step1.manXActual, 0.U(3.W))
      val adderResult = manXAdder + manYFinal

      // Classify the normalization by the top two bits of adderResult:
      //   case1: carry out; leading one at bit mBits+4, exponent expX + 1
      //   case2: leading one at bit mBits+3, exponent expX
      //   case3: cancellation; leading one at bit mBits+2, exponent expX - 1
      val case1 = adderResult(fmt.mBits + 4)
      val case2 = adderResult(fmt.mBits + 4, fmt.mBits + 3) === 1.U
      val case3 = adderResult(fmt.mBits + 4, fmt.mBits + 3) === 0.U

      // Mantissa candidates for case1/case2/case3, each laid out as
      // [hidden, mBits mantissa, round, sticky].
      val case1Man = Cat(
        adderResult(fmt.mBits + 4, 2),
        adderResult(1, 0).orR
      )
      val case2Man = Cat(
        adderResult(fmt.mBits + 3, 1),
        adderResult(0)
      )
      val case3Man = Cat(adderResult(fmt.mBits + 2, 0), 0.U(1.W))

      val resSign = step1.signX

      // Rounding injection constant in the candidate's low G/R/S bits.
      // Nearest modes inject half an LSB at G, directed modes inject at G and
      // every lower sticky position when the sign matches the direction, and
      // truncation injects zero.
      val injection = Wire(UInt(3.W))
      injection := 0.U
      when(
        io.roundingMode === RoundingMode.RNE ||
          io.roundingMode === RoundingMode.RNA
      ) {
        injection := 4.U
      }.elsewhen(io.roundingMode === RoundingMode.RUP) {
        when(resSign === 0.U) {
          injection := 7.U
        }
      }.elsewhen(io.roundingMode === RoundingMode.RDN) {
        when(resSign === 1.U) {
          injection := 7.U
        }
      }

      val expXWide = Wire(SInt((fmt.eBits + 1).W))
      expXWide := step1.expXBiased.pad(fmt.eBits + 1).asSInt
      // Biased exponent fields of infinity and of the largest finite exponent.
      // Overflow is detected from the pre-round exponent and the separate
      // rounding carry, before a normalization case is selected.
      val infExp = fmt.expInf.pad(fmt.eBits + 1).asSInt
      val maxFiniteExp = fmt.expMaxFinite.pad(fmt.eBits + 1).asSInt
      // Round one normalization case by injecting the rounding constant into
      // its low bits and truncating.  A carry out of the hidden bit is the
      // exponent increment; RNE clears the LSB after injection when no
      // remaining low bits distinguish a tie.
      def roundCase(
          man: UInt,
          baseExp: SInt
      ): (UInt, SInt, Bool, Bool, Bool) = {
        val roundBit = man(2)
        val stickyBit = man(1) || man(0)
        val roundedWide = man +& injection
        val roundedBase = roundedWide(fmt.mBits + 2, 3)
        val roundedMan = Mux(
          io.roundingMode === RoundingMode.RNE &&
            roundedWide(2, 0) === 0.U,
          Cat(roundedBase(fmt.mBits - 1, 1), 0.U(1.W)),
          roundedBase
        )
        val carry = roundedWide(fmt.mBits + 4)
        val roundedExp = baseExp + Mux(carry, 1.S, 0.S)
        val caseOverflow =
          baseExp === infExp || (carry && baseExp === maxFiniteExp)
        (roundedMan, roundedExp, roundBit, stickyBit, caseOverflow)
      }

      // Round all three normalization cases in parallel so rounding does not
      // wait for case selection.
      val (
        case1RoundedMan,
        case1Exp,
        case1Round,
        case1Sticky,
        case1Overflow
      ) =
        roundCase(case1Man, expXWide + 1.S)
      val (
        case2RoundedMan,
        case2Exp,
        case2Round,
        case2Sticky,
        case2Overflow
      ) =
        roundCase(case2Man, expXWide)
      val (
        case3RoundedMan,
        case3Exp,
        case3Round,
        case3Sticky,
        case3Overflow
      ) =
        roundCase(case3Man, expXWide - 1.S)

      val resManFinal = Wire(UInt(fmt.mBits.W))
      val expAdj = Wire(SInt((fmt.eBits + 1).W))
      val overflow = Wire(Bool())
      // Round/sticky bits for the inexact flag; rounding has already been
      // applied above.
      val roundBitAfterShift = Wire(Bool())
      val stickyBitAfterShift = Wire(Bool())
      resManFinal := Mux1H(
        Seq(case1, case2, case3),
        Seq(case1RoundedMan, case2RoundedMan, case3RoundedMan)
      )
      expAdj := Mux1H(
        Seq(case1, case2, case3),
        Seq(case1Exp, case2Exp, case3Exp)
      )
      roundBitAfterShift := Mux1H(
        Seq(case1, case2, case3),
        Seq(case1Round, case2Round, case3Round)
      )
      stickyBitAfterShift := Mux1H(
        Seq(case1, case2, case3),
        Seq(case1Sticky, case2Sticky, case3Sticky)
      )
      overflow := Mux1H(
        Seq(case1, case2, case3),
        Seq(case1Overflow, case2Overflow, case3Overflow)
      )

      // Both operands subnormal: the far path only sees this for addition,
      // and the exact sum has no hidden leading one.
      val bothSubnormal = step1.isSubnormalOrZeroA && step1.isSubnormalOrZeroB
      when(bothSubnormal) {
        resManFinal := adderResult(fmt.mBits + 2, 3)
        expAdj := Mux(
          adderResult(fmt.mBits + 3),
          1.S,
          0.S
        )
        roundBitAfterShift := false.B
        stickyBitAfterShift := false.B
        overflow := false.B
      }
    }
  }

  // Close case: expDiff <= 1 and subtraction
  val step2_close = prefix("step2_close") {
    new {
      // Interpret the biased exponent of Y as a signed value for
      // normalization.
      val expY = step1.expYBiased.pad(fmt.eBits + 1).asSInt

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

      // The close path's single rounding case has one guard bit and no lower
      // sticky positions, so injection is a single bit at that guard bit.
      val closeInjection = Wire(Bool())
      closeInjection := false.B
      when(
        io.roundingMode === RoundingMode.RNE ||
          io.roundingMode === RoundingMode.RNA
      ) {
        closeInjection := true.B
      }.elsewhen(io.roundingMode === RoundingMode.RUP) {
        when(resSign === 0.U) {
          closeInjection := true.B
        }
      }.elsewhen(io.roundingMode === RoundingMode.RDN) {
        when(resSign === 1.U) {
          closeInjection := true.B
        }
      }

      when(sumIsZero) {
        resMan := 0.U
        resExp := 0.S
        // result is exact
        roundBitAfterShift := 0.U
        stickyBitAfterShift := 0.U
      }.elsewhen(sumAbsolute(fmt.mBits + 1)) {
        // Leading one at mBits+1; shift right by one and keep bit 0 as round.
        resExp := expY + 1.S

        // Inject the rounding bit at the guard position and truncate.
        roundBitAfterShift := sumAbsolute(0)
        stickyBitAfterShift := 0.U
        val injected = sumAbsolute +& closeInjection.asUInt
        val injectedMan = injected(fmt.mBits, 1)
        // It is impossible to overflow, because of subtraction.
        resMan := Mux(
          io.roundingMode === RoundingMode.RNE && injected(0) === 0.U,
          Cat(injectedMan(fmt.mBits - 1, 1), 0.U(1.W)),
          injectedMan
        )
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
        val expNorm = expY -& leadingZeros
          .pad(log2Ceil(fmt.mBits + 2) + 1)
          .asSInt

        // Check if the result is in the subnormal range.
        val outputSubnormal = expNorm < 1.S
        when(outputSubnormal) {
          // Subnormal result: shift to the subnormal quantum.  The exact sum
          // is already aligned to expY, so no round/sticky bits are needed.
          val leftShift = (expY - 1.S).asUInt
          resMan := (sumAbsolute << leftShift)(fmt.mBits - 1, 0)
          resExp := 0.S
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
      // The close path is subtraction and cannot overflow.
      val overflow = Mux(useFar, step2_far.overflow, false.B)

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
      when(step3.overflow) {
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
        resExp := step3.expAdj.asUInt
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
        io.flags.overflow := step3.overflow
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
