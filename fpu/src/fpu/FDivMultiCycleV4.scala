package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FDivMultiCycleV4: multi-cycle divider for normal, subnormal, zero,
  * infinity, and NaN operands, with five rounding modes.
  *
  * V4 is based on V3 and executes one radix-4 SRT step followed by one
  * radix-2 SRT step per iteration cycle, producing three binary quotient bits
  * per cycle.  The radix-4 step follows FDivV8:
  *
  *   - normalized significands A, B lie in [2^mBits, 2^(mBits + 1)).
  *   - The leading digit d0 is 1 or 2 so the true signed residual
  *     R(0) = A - d0 * B lies in [-B/2, B/2].  The residual is kept as a
  *     signed two's-complement word (not carry-save).
  *   - For 4R = 8r / 2, digit d in {-2, -1, 0, +1, +2} is selected from
  *     the comparisons of 8r against B and 3B (FDivV8 thresholds), and the
  *     residual updates to R' = 4R - d * B, remaining in [-B/2, B/2].
  *   - The radix-2 step selects q in {-1, 0, +1} from 4R against +/-B and
  *     updates R' = 2R - q * B, also keeping the residual in [-B/2, B/2].
  *
  * Quotient digits are accumulated as signed-digit bit masks: one radix-4
  * digit occupies two adjacent mask positions and one radix-2 digit occupies
  * one.  There are mBits + 2 binary fractional digits in total, so the
  * iteration takes ceil((mBits + 2) / 3) cycles.  When the digit count is not
  * divisible by three, the final cycle performs only the SRT4 step (remainder
  * 2) or only the SRT2 step (remainder 1).
  *
  * The three states match V1/V2/V3: input processing, quotient iteration, and
  * output processing with rounding, normalization, flags and one Valid
  * response.  Only one division is in flight at a time.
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
class FDivMultiCycleV4(val fmt: FloatFmt) extends Module {
  val io = IO(new FDivMultiCycleIO(fmt))

  // ------------------------------------------------------------------
  // Radix-4 SRT followed by radix-2 SRT
  // ------------------------------------------------------------------
  // A and B are the (mBits + 1)-bit significands, with
  //   A, B in [2^mBits, 2^(mBits + 1)).
  // The quotient A / B lies in (1/2, 2).  V4 combines one radix-4 SRT digit
  // (two binary quotient bits) with one radix-2 SRT digit (one binary bit)
  // per iteration cycle, for three fractional quotient bits per cycle.
  //
  // True signed residual:
  //   R' = radix * R - digit * B
  // The residual stays in [-B/2, B/2] throughout:
  //   - Initial digit d0 in {1, 2} is chosen so R(0) = A - d0 * B lies in
  //     [-B/2, B/2].
  //   - The radix-4 digit d in {-2, -1, 0, +1, +2} uses the FDivV8 high-bit
  //     comparisons, choosing d from 8R against +/-B and +/-3B, and updates
  //     R' = 4R - d * B.  With |R| <= B/2, |4R| <= 2B and the selected digit
  //     leaves R' in [-B/2, B/2].
  //   - The radix-2 digit q in {-1, 0, +1} chooses from 4R against +/-B and
  //     updates R' = 2R - q * B, again preserving |R'| <= B/2.
  //
  // Quotient digits are stored as signed-digit masks posReg/negReg:
  //   radix-4 d = 2  -> +1 at the high bit only
  //   radix-4 d = 1  -> +1 at the low bit only
  //   radix-4 d = -1 -> -1 at the low bit only
  //   radix-4 d = -2 -> -1 at the high bit only
  //   radix-2 q = +1 -> +1 at its single bit; -1 -> -1 at its single bit.
  // q0 (the integer digit d0 in {1, 2}) is initially loaded into posReg and
  // shifted into its final position by all remaining binary digits.
  //
  // Final quotient and remainder:
  //   posReg - negReg is the signed-digit quotient value; the final residual
  //   sign supplies a borrow:
  //     floor(A / B * 2^(mBits + 2))
  //       = posBits - negBits - (R < 0)
  //       = posBits + ~negBits + (R >= 0)
  //   The exact remainder is zero iff the final true residual is zero.

  // Three control states: input decode, radix-4/radix-2 SRT iterations, and
  // output normalization/rounding.  There are mBits + 2 binary fractional
  // digits in total and each iteration cycle produces three of them, except
  // the final cycle when the total digit count is not divisible by three
  // (e.g. fp32 has 25 digits = 8 * 3 + 1).
  val sInput :: sIterate :: sOutput :: Nil = Enum(3)
  val state = RegInit(sInput)
  val totalDigits = fmt.mBits + 2
  val iterCycles = (totalDigits + 2) / 3
  val digitsMod3 = totalDigits % 3
  val lastCycle = (iterCycles - 1).U
  val iter = RegInit(0.U(log2Ceil(iterCycles).W))

  // True signed residual (range [-B/2, B/2]), quotient bit masks, and widths.
  // The masks are two bits wider than V3 because the leading radix-4 digit d0
  // can be 2 (represented as +1 at the extra high bit).
  val remW = fmt.mBits + 4
  val cmpW = remW + 3
  val maskW = fmt.mBits + 4
  val remReg = RegInit(0.S(remW.W))
  val posReg = RegInit(0.U(maskW.W))
  val negReg = RegInit(0.U(maskW.W))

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

  // Leading radix-4 digit d0 in {1, 2}, chosen as in FDivV8 so the initial
  // residual R(0) = A - d0 * B lies in [-B/2, B/2].  d0 = 2 when
  // 2A >= 3B, otherwise d0 = 1.
  val aWide = step1.manAActual.pad(remW)
  val bWide = step1.manBActual.pad(remW)
  val d0IsTwo = (aWide << 1) >= ((bWide << 1) + bWide)
  val aSigned = step1.manAActual.pad(remW).asSInt
  val bSigned = step1.manBActual.pad(remW).asSInt
  val bTwice = Cat(bSigned.asUInt, 0.U(1.W)).asSInt
  val initRemWide = Mux(
    d0IsTwo,
    aSigned.pad(remW + 1) - bTwice,
    aSigned.pad(remW + 1) - bSigned.pad(remW + 1)
  )
  val initRem = initRemWide(remW - 1, 0).asSInt
  val expDiff = step1.expAActual -& step1.expBActual

  // Handshake completes in the input state: latch the decoded metadata and
  // initialize R(0), the signed-digit accumulators (q0 = d0 in {1, 2}) and
  // the counter.
  io.input.ready := state === sInput

  when(state === sInput) {
    when(io.input.valid) {
      remReg := initRem
      posReg := Mux(d0IsTwo, 2.U(maskW.W), 1.U(maskW.W))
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

  // Radix-4 and radix-2 SRT digit helpers.  Both operate on the true signed
  // residual and append/select their digit in the signed-digit quotient masks.
  val bCmp = manBReg.pad(cmpW).asSInt
  val b2Cmp = bCmp + bCmp
  val b3Cmp = b2Cmp + bCmp

  /** One radix-4 SRT step (two binary quotient bits).
    *
    * Digit selection follows FDivV8: compare 8R with B and 3B and choose
    * d in {-2, -1, 0, +1, +2}; update R' = 4R - d * B.
    */
  def srt4Step(
      remIn: SInt,
      posIn: UInt,
      negIn: UInt
  ): (SInt, UInt, UInt) = {
    val r8 = Cat(remIn.asUInt, 0.U(3.W)).asSInt
    val ge3B = r8 >= b3Cmp
    val geB = r8 >= bCmp
    val gtNegB = r8 > -bCmp
    val gtNeg3B = r8 > -b3Cmp
    val digit = Mux(
      ge3B, 2.S,
      Mux(geB, 1.S,
        Mux(gtNegB, 0.S,
          Mux(gtNeg3B, -1.S, -2.S)))
    )
    val r4 = Cat(remIn.asUInt, 0.U(2.W)).asSInt
    val r4Wide = r4.pad(cmpW)
    val nextRemWide = Mux(
      ge3B, r4Wide - b2Cmp,
      Mux(geB, r4Wide - bCmp,
        Mux(gtNegB, r4Wide,
          Mux(gtNeg3B, r4Wide + bCmp, r4Wide + b2Cmp)))
    )
    val nextRem = nextRemWide(remW - 1, 0).asSInt
    // Map the radix-4 digit onto two adjacent signed-bit positions:
    //   +2 -> +1 high; +1 -> +1 low; -1 -> -1 low; -2 -> -1 high.
    val nextPos = Cat(
      posIn(maskW - 3, 0),
      (digit === 2.S).asUInt,
      (digit === 1.S).asUInt
    )
    val nextNeg = Cat(
      negIn(maskW - 3, 0),
      (digit === -2.S).asUInt,
      (digit === -1.S).asUInt
    )
    (nextRem, nextPos, nextNeg)
  }

  /** One radix-2 SRT step (one binary quotient bit).
    *
    * With |R| <= B/2, choose q = +1 if 4R >= B, q = -1 if 4R < -B, else 0,
    * then update R' = 2R - q * B, preserving |R'| <= B/2.
    */
  def srt2Step(
      remIn: SInt,
      posIn: UInt,
      negIn: UInt
  ): (SInt, UInt, UInt) = {
    val r4 = Cat(remIn.asUInt, 0.U(2.W)).asSInt
    val r4Wide = r4.pad(cmpW)
    val digitPositive = r4Wide >= bCmp
    val digitNegative = r4Wide < -bCmp
    val r2 = Cat(remIn.asUInt, 0.U(1.W)).asSInt
    val r2Wide = r2.pad(cmpW)
    val nextRemWide = Mux(
      digitPositive, r2Wide - bCmp,
      Mux(digitNegative, r2Wide + bCmp, r2Wide)
    )
    val nextRem = nextRemWide(remW - 1, 0).asSInt
    val nextPos = Cat(posIn(maskW - 2, 0), digitPositive.asUInt)
    val nextNeg = Cat(negIn(maskW - 2, 0), digitNegative.asUInt)
    (nextRem, nextPos, nextNeg)
  }

  // One radix-4 step followed by one radix-2 step per iteration cycle.
  // For a final cycle that needs one remaining binary digit (digitsMod3 == 1)
  // only the SRT2 step runs; when two remain (digitsMod3 == 2) only the SRT4
  // step runs.
  val (rem4, pos4, neg4) = srt4Step(remReg, posReg, negReg)
  val (rem42, pos42, neg42) = srt2Step(rem4, pos4, neg4)
  val (rem2Only, pos2Only, neg2Only) = srt2Step(remReg, posReg, negReg)
  val lastOneBit =
    if (digitsMod3 == 1) iter === lastCycle else false.B
  val lastTwoBits =
    if (digitsMod3 == 2) iter === lastCycle else false.B
  val nextRem = Mux(lastOneBit, rem2Only, Mux(lastTwoBits, rem4, rem42))
  val nextPos = Mux(lastOneBit, pos2Only, Mux(lastTwoBits, pos4, pos42))
  val nextNeg = Mux(lastOneBit, neg2Only, Mux(lastTwoBits, neg4, neg42))

  when(state === sIterate) {
    remReg := nextRem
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

  // Final signed residual and quotient masks.  The residual is already the
  // true signed value R.  posReg - negReg is the signed-digit quotient; the
  // final residual sign supplies the borrow:
  //   floor(A / B * 2^(mBits + 2))
  //     = posBits - negBits - (R < 0)
  //     = posBits + ~negBits + (R >= 0)
  val rNegative = remReg < 0.S
  val resSum = posReg + (~negReg) + (!rNegative).asUInt
  val rawResMan = resSum(fmt.mBits + 2, 0)
  val remainderNonZero = remReg =/= 0.S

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
