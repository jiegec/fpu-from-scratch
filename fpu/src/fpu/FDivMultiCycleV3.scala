package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FDivMultiCycleV3: multi-cycle divider for normal, subnormal, zero,
  * infinity, and NaN operands, with five rounding modes.
  *
  * V3 keeps the radix-2 SRT recurrence of FDivV7 but runs it as a three-state
  * machine using [[FDivMultiCycleIO]], executing three radix-2 SRT digit steps
  * per iteration cycle:
  *
  *   - input processing captures one Decoupled request, classifies the
  *     operands, normalizes subnormal significands, and initializes the
  *     carry-save residual;
  *   - quotient iteration advances three quotient digits and their partial
  *     remainders per cycle (the final cycle advances one or two when the
  *     total digit count mBits + 2 is not divisible by three);
  *   - output processing normalizes, rounds, resolves flags and drives one
  *     Valid response.
  *
  * Only one division is in flight at a time: `input.ready` is asserted only
  * in the input state, and the next request can be accepted after the output
  * cycle has completed.  NaNs are canonicalized to a positive quiet NaN.
  *
  * Flags:
  *
  * {{{
  * invalid        -- sNaN input, 0 / 0, or infinity / infinity
  * divide_by_zero -- finite non-zero / zero
  * overflow       -- rounded exponent exceeds eMax
  * underflow      -- tiny (per io.input.bits.tininessMode) and inexact
  * inexact        -- a discarded bit is non-zero, or overflow
  * }}}
  */
class FDivMultiCycleV3(val fmt: FloatFmt) extends Module {
  val io = IO(new FDivMultiCycleIO(fmt))

  // ------------------------------------------------------------------
  // Radix-2 SRT division
  // ------------------------------------------------------------------
  // A and B are the (mBits + 1)-bit significands, with
  //   A, B in [2^mBits, 2^(mBits + 1)).
  // Keep a redundant residual R with
  //   -B <= R < B.
  // For R' = 2R - qB, the three quotient digits have overlapping
  // legal ranges:
  //   q = -1: 2R in [-2B, 0)  gives R' = 2R + B in [-B, B)
  //   q =  0: 2R in [-B,  B)  gives R' = 2R     in [-B, B)
  //   q = +1: 2R in [ 0, 2B)  gives R' = 2R - B in [-B, B)
  //
  // Since A / B lies in (1/2, 2), the first digit (weight 1) can be
  // peeled as q0 = +1.  Its residual is
  //   R(0) = A - B,  which lies in (-B, B).
  // Each iteration cycle then produces one of the remaining mBits + 2
  // fractional digits.
  //
  // Carry-save form (no shifted carry vector):
  //   R = sum + 2 * carry
  // An equal-width 3:2 CSA computes
  //   sum   = a ^ b ^ c
  //   carry = (a & b) | (a & c) | (b & c)
  // so a + b + c = sum + 2 * carry.  The update is a CSA over:
  //   q = -1: (2*sum, 4*carry,  B)
  //   q =  0: (2*sum, 4*carry,  0)
  //   q = +1: (2*sum + 1, 4*carry, ~B)  because ~B + 1 = -B
  // Thus no carry propagation is needed inside the loop.
  //
  // Widths:
  //   true residual R : mBits + 2 bits (since -B <= R < B and
  //                     B < 2^(mBits + 1)).
  //   sum             : mBits + 3 bits.
  //   carry           : mBits + 2 bits (stored subset).
  // CSA returns sum and carry both at the operand width mBits + 3.
  // The highest bit read from sum is mBits + 2 (its 4-bit estimate
  // slice); the highest bit read from carry is mBits + 1 (its 4-bit
  // estimate slice).  Carry bit mBits + 2 has weight 2^(mBits + 3)
  // in 2*carry, so discarding it preserves R modulo 2^(mBits + 3).
  // Updates are bitwise CSA and left shifts, so bits above mBits + 2
  // cannot affect any bit used below.  The iteration registers store raw
  // two's-complement bit patterns as UInt; signed interpretation is
  // only applied to the 4-bit estimate and the final residual slice.
  //
  // High-bit digit selection:
  //   u = 2^(mBits - 1)
  //   sumTop   = sum[mBits + 2 : mBits - 1]
  //            = low 4 bits of floor(sum / u)
  //   carryTop = carry[mBits + 1 : mBits - 2]
  //            = low 4 bits of floor(2 * carry / u)
  // Let TS = floor(sum / u) + floor(2 * carry / u) be the untruncated
  // estimate.  Each floor loses less than one unit, so
  //   0 <= R / u - TS < 2.
  // Because -B <= R < B and B < 2^(mBits + 1),
  //   R / u in (-4, 4),  hence TS in (-6, 4),
  // which fits in signed 4 bits.  Adding the two raw 4-bit slices
  // modulo 16 therefore yields the exact signed TS (modulo-16
  // wraparound of the components changes the floors by multiples of
  // 16 for sum and 32 for carry, which vanish modulo 16).
  //
  // Digit choice from TS:
  //   TS >= 0  -> q = +1, because R / u >= 0 so R >= 0;
  //   TS < -1  -> q = -1, because TS <= -2 and R / u < TS + 2 <= 0;
  //   TS = -1  -> q =  0, because R / u in [-1, 1), while q = 0 is
  //               legal for |R| < B/2, i.e. |R / u| < B / 2^mBits,
  //               and B >= 2^mBits makes that bound at least 1.
  // These choices preserve -B <= R < B.
  //
  // Quotient digits:
  //   q0 = +1 is index 0; indices 1..mBits+2 are the fractional
  //   signed digits.  posReg - negReg is their signed-digit value,
  //   with q0 at bit mBits + 2.  The final residual sign supplies
  //   the borrow:
  //     floor(Q * 2^(mBits + 2))
  //       = posBits - negBits - (finalR < 0)
  //       = posBits + ~negBits + (finalR >= 0)
  //   which is one N-bit addition.
  //
  // Final residual and sticky:
  //   R = sum + 2*carry fits in mBits + 2 signed bits, so the final
  //   residual is the low mBits + 2 bits of
  //     sum[mBits + 1 : 0] + (carry[mBits : 0] << 1).
  //   The corrected remainder is zero iff finalR is 0 or -B, so
  //   compare finalR against 0 and -B without another adder.

  // Three control states: input decode, radix-2 SRT iterations, output
  // normalization/rounding.  There are mBits + 2 radix-2 digits in total and
  // each iteration cycle produces three of them, except the final cycle when
  // the total digit count is not divisible by three (e.g. fp32 has 25 digits
  // = 8 * 3 + 1, so its last cycle produces one digit).
  val sInput :: sIterate :: sOutput :: Nil = Enum(3)
  val state = RegInit(sInput)
  val totalDigits = fmt.mBits + 2
  val iterCycles = (totalDigits + 2) / 3
  val digitsMod3 = totalDigits % 3
  val lastCycle = (iterCycles - 1).U
  val iter = RegInit(0.U(log2Ceil(iterCycles).W))

  // Carry-save residual R = sum + 2 * carry and the signed quotient digit
  // masks.  Each iteration shifts one new digit into the accumulating masks.
  val sumReg = RegInit(0.U((fmt.mBits + 3).W))
  val carryReg = RegInit(0.U((fmt.mBits + 2).W))
  val posReg = RegInit(0.U((fmt.mBits + 3).W))
  val negReg = RegInit(0.U((fmt.mBits + 3).W))

  // Operand metadata retained across the iterative state.
  val manBReg = RegInit(0.U((fmt.mBits + 1).W))
  val expDiffReg = RegInit(0.S((fmt.eBits + 2).W))
  val resSignReg = RegInit(false.B)
  val roundingModeReg = RegInit(RoundingMode.RNE)
  val tininessModeReg = RegInit(TininessMode.Before)
  val isZeroAReg = RegInit(false.B)
  val isZeroBReg = RegInit(false.B)
  val isInfAReg = RegInit(false.B)
  val isInfBReg = RegInit(false.B)
  val isNaNAReg = RegInit(false.B)
  val isNaNBReg = RegInit(false.B)
  val isSNaNAReg = RegInit(false.B)
  val isSNaNBReg = RegInit(false.B)

  val in = io.input.bits

  val step1 = prefix("step1") {
    new {
      // Extract the sign, biased exponent, and fraction fields.
      val (signA, expA, manA) = fmt.decompose(in.a)
      val (signB, expB, manB) = fmt.decompose(in.b)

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

  // Initial residual R(0) = A - B = A + ~B + 1.  Use one 3:2 CSA so
  // no separate wide subtractor is needed on the input path.
  val initB = step1.manBActual.pad(fmt.mBits + 3)
  val initNegB = ~initB
  val initA = step1.manAActual.pad(fmt.mBits + 3)
  val (initSum, initCarry) =
    csa(initA, initNegB, 1.U((fmt.mBits + 3).W))
  val expDiff = step1.expAActual -& step1.expBActual

  // Handshake completes in the input state: latch the decoded metadata and
  // initialize R(0), the signed-digit accumulators (q0 = +1) and the counter.
  io.input.ready := state === sInput

  when(state === sInput) {
    when(io.input.valid) {
      sumReg := initSum
      carryReg := initCarry(fmt.mBits + 1, 0)
      posReg := 1.U
      negReg := 0.U
      manBReg := step1.manBActual
      expDiffReg := expDiff
      resSignReg := step1.resSign
      roundingModeReg := in.roundingMode
      tininessModeReg := in.tininessMode
      isZeroAReg := step1.isZeroA
      isZeroBReg := step1.isZeroB
      isInfAReg := step1.isInfA
      isInfBReg := step1.isInfB
      isNaNAReg := step1.isNaNA
      isNaNBReg := step1.isNaNB
      isSNaNAReg := step1.isSNaNA
      isSNaNBReg := step1.isSNaNB
      iter := 0.U
      state := sIterate
    }
  }

  // The high-bit estimate chooses q in {-1, 0, +1}; the carry-save residual
  // is updated in parallel for all three candidates and selected by the
  // digit.
  val bUInt = manBReg.pad(fmt.mBits + 3)
  val negBUInt = ~bUInt

  /** Advance the radix-2 SRT recurrence by one digit.
    *
    * Returns the next carry-save residual and the quotient masks after
    * shifting in one digit.
    */
  def srtStep(
      sumIn: UInt,
      carryIn: UInt,
      posIn: UInt,
      negIn: UInt
  ): (UInt, UInt, UInt, UInt) = {
    // Operands to the update CSA: 2*sum + 4*carry - qB.
    val sumShift = Cat(sumIn(fmt.mBits + 1, 0), 0.U(1.W))
    val carryShift = Cat(carryIn(fmt.mBits, 0), 0.U(2.W))
    // Raw 4-bit slices for the high-bit estimate.
    val sumTop = sumIn(fmt.mBits + 2, fmt.mBits - 1)
    val carryTop = carryIn(fmt.mBits + 1, fmt.mBits - 2)
    // Low 4 bits of the two floor values.  Their sum modulo 16 is
    // the signed 4-bit TS described above.
    val estimate = (sumTop +& carryTop)(3, 0).asSInt
    // Precompute all three CSA candidates in parallel with digit
    // selection.  For q = +1, add 1 to the shifted sum and use ~B,
    // since (2 * sum + 1) + 4 * carry + ~B = 2R - B.
    val sumShiftPlusOne = Cat(sumIn(fmt.mBits + 1, 0), 1.U(1.W))
    val (sumPos, carryPos) = csa(sumShiftPlusOne, carryShift, negBUInt)
    val (sumNeg, carryNeg) = csa(sumShift, carryShift, bUInt)
    val (sumZero, carryZero) =
      csa(sumShift, carryShift, 0.U((fmt.mBits + 3).W))
    val digitPositive = estimate >= 0.S
    val digitNegative = estimate < -1.S
    // q = +1 / -1 / 0
    val nextSum = Mux(
      digitPositive, sumPos,
      Mux(digitNegative, sumNeg, sumZero)
    )
    val nextCarry = Mux(
      digitPositive, carryPos(fmt.mBits + 1, 0),
      Mux(
        digitNegative,
        carryNeg(fmt.mBits + 1, 0),
        carryZero(fmt.mBits + 1, 0)
      )
    )
    // Append this digit to the signed-digit quotient masks.  Starting with
    // q0 = +1 in posReg, shifting left places q0 at bit mBits + 2 after
    // all mBits + 2 digits.
    val nextPos = Cat(posIn(fmt.mBits + 1, 0), digitPositive.asUInt)
    val nextNeg = Cat(negIn(fmt.mBits + 1, 0), digitNegative.asUInt)
    (nextSum, nextCarry, nextPos, nextNeg)
  }

  // Three radix-2 SRT digit steps per iteration cycle.  Each step consumes the
  // previous step's residual/digit masks.  If the total number of digits is
  // not divisible by three, the final cycle performs only the required one or
  // two steps so the quotient masks are shifted exactly mBits + 2 times.
  val (sum1, carry1, pos1, neg1) =
    srtStep(sumReg, carryReg, posReg, negReg)
  val (sum2, carry2, pos2, neg2) =
    srtStep(sum1, carry1, pos1, neg1)
  val (sum3, carry3, pos3, neg3) =
    srtStep(sum2, carry2, pos2, neg2)
  val lastSingleStep =
    if (digitsMod3 == 1) iter === lastCycle else false.B
  val lastTwoSteps =
    if (digitsMod3 == 2) iter === lastCycle else false.B
  val nextSum =
    Mux(lastSingleStep, sum1, Mux(lastTwoSteps, sum2, sum3))
  val nextCarry =
    Mux(lastSingleStep, carry1, Mux(lastTwoSteps, carry2, carry3))
  val nextPos =
    Mux(lastSingleStep, pos1, Mux(lastTwoSteps, pos2, pos3))
  val nextNeg =
    Mux(lastSingleStep, neg1, Mux(lastTwoSteps, neg2, neg3))

  when(state === sIterate) {
    sumReg := nextSum
    carryReg := nextCarry
    posReg := nextPos
    negReg := nextNeg
    when(iter === lastCycle) {
      state := sOutput
    }.otherwise {
      iter := iter + 1.U
    }
  }

  // A Valid response occupies exactly the output state; the following cycle
  // returns to input processing so a new division starts only after this one
  // has completed.
  when(state === sOutput) {
    state := sInput
  }

  // Final residual R = sum + 2*carry, kept modulo the signed
  // mBits + 2-bit residual width.
  val finalS =
    (sumReg(fmt.mBits + 1, 0) +
      Cat(carryReg(fmt.mBits, 0), 0.U(1.W))).asSInt
  val rNegative = finalS(fmt.mBits + 1)
  // resMan = posDigits - negDigits - (rNegative ? 1 : 0), computed as a
  // single N-bit addition using the carry-in:
  //   pos + ~neg + (rNegative ? 0 : 1)
  val resSum = posReg + (~negReg) + (!rNegative).asUInt
  val rawResMan = resSum(fmt.mBits + 2, 0)
  // Corrected residual is zero iff finalS is 0 or -B; precompute -B in
  // the same mBits + 2 residual width and compare, avoiding a second
  // full adder after the final CPA.
  val bSmall = Cat(0.U(1.W), manBReg)
  val negBSmall = (0.U((fmt.mBits + 2).W) - bSmall).asSInt
  val remainderNonZero = finalS =/= 0.S && finalS =/= negBSmall

  val step3 = prefix("step3") {
    new {
      // Normalize the quotient into [1, 2). When A >= B, q0 is 1 and the
      // quotient lies in [1, 2). When A < B, q0 is 0, q1 is always 1,
      // and the quotient lies in (1/2, 1); drop q1 and decrement the
      // exponent by one.
      val msb = rawResMan(fmt.mBits + 2)
      // rawResMan contains q0..q(mBits + 2). The normalized mantissa
      // consists of q1..q(mBits) when q0 == 1, or q2..q(mBits + 1)
      // otherwise.
      val resMan = Mux(
        msb,
        rawResMan(fmt.mBits + 1, 2),
        rawResMan(fmt.mBits, 1)
      )
      // The quotient exponent before normalization is expA - expB.
      // expDiffReg/expAdj: SInt(eBits + 2).
      // expAdj is the adjusted unbiased exponent.
      val expAdj = Mux(msb, expDiffReg, expDiffReg - 1.S)
    }
  }

  val outRes = Wire(UInt(fmt.width.W))
  val outFlags = Wire(new FloatFlags)

  val step4 = prefix("step4") {
    new {
      // Compute the round and sticky bits for the normalized mantissa.
      // q(mBits + 1) is the round bit when q0 == 1, and q(mBits + 2) is
      // the round bit when q0 == 0.
      val roundBit = Mux(step3.msb, rawResMan(1), rawResMan(0))
      // For q0 == 1 the round bit is q(mBits + 1), so the sticky bit
      // includes q(mBits + 2) and the final remainder.  For q0 == 0 the
      // round bit is q(mBits + 2), so only the final remainder matters.
      val stickyBit = Mux(
        step3.msb,
        rawResMan(0) || remainderNonZero,
        remainderNonZero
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
        roundingModeReg,
        resSignReg,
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
            roundingModeReg,
            resSignReg,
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
      outFlags := FloatFlags.zero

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
        when(roundingModeReg === RoundingMode.RDN) {
          // Toward negative infinity.
          when(resSignReg === 0.U) {
            // Positive result: maxFinite.
            resExp := fmt.expMaxFinite
            resManFinal := fmt.manMaxFinite
          }.otherwise {
            // Negative result: infinity.
            resExp := fmt.expInf
            resManFinal := fmt.manInf
          }
        }.elsewhen(roundingModeReg === RoundingMode.RUP) {
          // Toward positive infinity.
          when(resSignReg === 0.U) {
            // Positive result: infinity.
            resExp := fmt.expInf
            resManFinal := fmt.manInf
          }.otherwise {
            // Negative result: maxFinite.
            resExp := fmt.expMaxFinite
            resManFinal := fmt.manMaxFinite
          }
        }.elsewhen(roundingModeReg === RoundingMode.RTZ) {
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
      when(isZeroAReg) {
        // A is zero.
        when(isZeroBReg || isNaNBReg) {
          // 0 / 0 or 0 / NaN: qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid for 0 / 0, or when B is an sNaN.
          outFlags.invalid := isZeroBReg || isSNaNBReg
        }.otherwise {
          // 0 / finite, or 0 / infinity: signed zero.
          finalSign := resSignReg
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }
      }.elsewhen(isInfAReg) {
        // A is infinity.
        when(isInfBReg || isNaNBReg) {
          // infinity / infinity, or infinity / NaN: qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid for infinity / infinity, or when B is an sNaN.
          outFlags.invalid := isInfBReg || isSNaNBReg
        }.otherwise {
          // infinity / finite, or infinity / zero: signed infinity.
          finalSign := resSignReg
          finalExp := fmt.expInf
          finalMan := fmt.manInf
        }
      }.elsewhen(isNaNAReg) {
        // A is NaN: canonical qNaN.
        finalSign := false.B
        finalExp := fmt.expQNaN
        finalMan := fmt.manQNaN
        // Invalid when A or B is an sNaN.
        outFlags.invalid := isSNaNAReg || isSNaNBReg
      }.otherwise {
        // A is finite non-zero.
        when(isZeroBReg) {
          // finite / zero: signed infinity.
          finalSign := resSignReg
          finalExp := fmt.expInf
          finalMan := fmt.manInf
          outFlags.divide_by_zero := true.B
        }.elsewhen(isInfBReg) {
          // finite / infinity: signed zero.
          finalSign := resSignReg
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }.elsewhen(isNaNBReg) {
          // finite / NaN: canonical qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid when B is an sNaN.
          outFlags.invalid := isSNaNBReg
        }.otherwise {
          // Both operands are finite non-zero.
          finalSign := resSignReg
          finalExp := resExp
          finalMan := resManFinal
          // Overflow is always inexact; otherwise any discarded bit is.
          outFlags.overflow := overflow
          outFlags.inexact := step4.roundBitAfterShift ||
            step4.stickyBitAfterShift || overflow
          // IEEE 754 raises underflow only for a tiny result that is also
          // inexact; an exact subnormal has no underflow.
          when(tininessModeReg === TininessMode.Before) {
            outFlags.underflow := step4.tinyAfterShift && outFlags.inexact
          }.otherwise {
            outFlags.underflow := tinyAfterRound && outFlags.inexact
          }
        }
      }
      outRes := fmt.compose(
        finalSign,
        finalExp,
        finalMan
      )

      // outFlags is assigned by the branches above.
    }
  }
  io.output.valid := state === sOutput
  io.output.bits.res := outRes
  io.output.bits.flags := outFlags
}
