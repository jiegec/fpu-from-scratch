package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FDivMultiCycleV5: multi-cycle divider for normal, subnormal, zero,
  * infinity, and NaN operands, with five rounding modes.
  *
  * V5 implements the Figure-3 style overlapped quotient selection using the
  * radix-4 SRT digit step from FDivMultiCycleV3.  Two radix-4 SRT digit
  * steps are executed per cycle, producing four quotient bits.  The
  * speculative first-stage candidate CSAs are narrowed to the bits needed by
  * the second-stage digit selectors; the datapath performs the actual
  * first-step update once with the selected first digit, then the second-step
  * update once with the selected second digit.
  *
  * It always runs full cycles; when mBits + 2 is not divisible by four, the
  * extra quotient bits stay in the extended quotient masks and are used by
  * the round/sticky logic in the same way as V3.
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
class FDivMultiCycleV5(val fmt: FloatFmt) extends Module {
  val io = IO(new FDivMultiCycleIO(fmt))

  // ------------------------------------------------------------------
  // Radix-4 SRT division with P-D digit selection
  // ------------------------------------------------------------------
  // A and B are the (mBits + 1)-bit significands, with
  //   A, B in [2^mBits, 2^(mBits + 1)).
  // The residual is kept in carry-save form:
  //   R = sum + 2 * carry,   -B <= R < B.
  // For R' = 4R - dB the maximal-redundancy digit set d in {-3..3}
  // preserves [-B, B).  A digit occupies two adjacent signed quotient bits:
  //   +3 = pos(1,1), +2 = pos(1,0), +1 = pos(0,1), 0 = none,
  //   -1 = neg(0,1), -2 = neg(1,0), -3 = neg(1,1).
  //
  // Update candidates use 4*sum + 8*carry:
  //   d = +m: (4*sum + 1) + 8*carry + ~(m*B)
  //   d = -m: 4*sum + 8*carry + m*B
  //   d = 0 : 4*sum + 8*carry
  // so no carry-propagating subtraction is needed.  The speculative control
  // path forms seven narrow candidate windows only to feed the second-stage
  // digit selectors; the datapath applies the selected digit once per step.
  //
  // P-D estimate:
  //   W = 2^(mBits - 1), z = 4R, zhat/W = h
  //   h = floor(sum / 2^(mBits-3)) + floor(carry / 2^(mBits-4))
  // The two 6-bit slices are added modulo 64, giving 0 <= z - zhat < 2W.
  // B is in [2W, 4W); its bits (mBits-1, mBits-2) select one of the three
  // P-D ranges [2W,2.5W), [2.5W,3W), [3W,4W).  The h thresholds for
  // the boundaries from digit -3 towards +3 are precomputed from those
  // bits at the input handshake and held in registers:
  //   region 00:  -6, -4, -2, 1, 3, 5
  //   region 01:  -7, -5, -2, 1, 4, 6
  //   region 1x:  -9, -6, -2, 1, 5, 8
  // Comparing h against these six thresholds gives monotonic
  // "digit >= boundary" flags, from which the 7-way one-hot digit and its
  // two quotient-mask bits are formed.
  //
  // Widths:
  //   sum   : mBits + 3 bits
  //   carry : mBits + 2 bits (stored subset; carry bit mBits + 2 has
  //           weight 2^(mBits+3) in 2*carry and is discarded modulo the
  //           stored residual width)
  //   pos/neg quotient masks : 4*iterCycles + 1 bits.
  //
  // The final residual and corrected remainder are computed exactly as in
  // the other multi-cycle versions: R is the low mBits+2 bits of
  // sum[mBits+1:0] + (carry[mBits:0] << 1), and the corrected remainder is
  // zero iff that value is 0 or -B.

  // Three control states: input decode, two-step radix-4 SRT iterations,
  // output normalization/rounding.  There are mBits + 2 meaningful
  // fractional digits and each iteration cycle produces four of them; when
  // this count is not divisible by four, the extra quotient bits are retained
  // for round/sticky selection.
  val sInput :: sIterate :: sOutput :: Nil = Enum(3)
  val state = RegInit(sInput)
  val totalDigits = fmt.mBits + 2
  val iterCycles = (totalDigits + 3) / 4
  val lastCycle = (iterCycles - 1).U
  val iter = RegInit(0.U(log2Ceil(iterCycles).W))

  // Carry-save residual R = sum + 2 * carry and the signed quotient digit
  // masks.  Each iteration shifts one new digit into the accumulating masks.
  val sumReg = RegInit(0.U((fmt.mBits + 3).W))
  val carryReg = RegInit(0.U((fmt.mBits + 2).W))
  val posReg = RegInit(0.U(((iterCycles * 4) + 1).W))
  val negReg = RegInit(0.U(((iterCycles * 4) + 1).W))
  // P-D digit-selection thresholds in h = zhat/W units, precomputed once
  // per division and held across all iteration cycles.
  val thNeg2Reg = RegInit(0.S(6.W))
  val thNeg1Reg = RegInit(0.S(6.W))
  val th0Reg = RegInit(0.S(6.W))
  val th1Reg = RegInit(0.S(6.W))
  val th2Reg = RegInit(0.S(6.W))
  val th3Reg = RegInit(0.S(6.W))

  // Operand metadata retained across the iterative state.
  val manBReg = RegInit(0.U((fmt.mBits + 1).W))
  // 3*B is precomputed once per division so the iterative SRT4 candidate
  // generation never has a wide B-adder on its critical path.
  val b3Reg = RegInit(0.U((fmt.mBits + 3).W))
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
  val initB3 = ((initB << 1) + initB)(fmt.mBits + 2, 0)
  val expDiff = step1.expAActual -& step1.expBActual

  // Select the P-D threshold set from B's two fractional bits.  The six
  // thresholds are the h boundaries for choosing a digit >= -2, -1, 0, 1, 2
  // and 3 respectively.
  val bTop1 = step1.manBActual(fmt.mBits - 1)
  val bTop2 = step1.manBActual(fmt.mBits - 2)
  val thNeg2In = Wire(SInt(6.W))
  val thNeg1In = Wire(SInt(6.W))
  val th0In = Wire(SInt(6.W))
  val th1In = Wire(SInt(6.W))
  val th2In = Wire(SInt(6.W))
  val th3In = Wire(SInt(6.W))
  when(!bTop1 && !bTop2) {
    // Top fractional bits 00: B/W in [2, 2.5).
    // Thresholds: -6, -4, -2, 1, 3, 5.
    thNeg2In := (-6).S.pad(6)
    thNeg1In := (-4).S.pad(6)
    th0In := (-2).S.pad(6)
    th1In := (1).S.pad(6)
    th2In := (3).S.pad(6)
    th3In := (5).S.pad(6)
  }.elsewhen(!bTop1 && bTop2) {
    // Top fractional bits 01: B/W in [2.5, 3).
    // Thresholds: -7, -5, -2, 1, 4, 6.
    thNeg2In := (-7).S.pad(6)
    thNeg1In := (-5).S.pad(6)
    th0In := (-2).S.pad(6)
    th1In := (1).S.pad(6)
    th2In := (4).S.pad(6)
    th3In := (6).S.pad(6)
  }.otherwise {
    // Top fractional bits 1x: B/W in [3, 4).
    // Thresholds: -9, -6, -2, 1, 5, 8.
    thNeg2In := (-9).S.pad(6)
    thNeg1In := (-6).S.pad(6)
    th0In := (-2).S.pad(6)
    th1In := (1).S.pad(6)
    th2In := (5).S.pad(6)
    th3In := (8).S.pad(6)
  }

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
      b3Reg := initB3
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
      thNeg2Reg := thNeg2In
      thNeg1Reg := thNeg1In
      th0Reg := th0In
      th1Reg := th1In
      th2Reg := th2In
      th3Reg := th3In
      state := sIterate
    }
  }

  /** Return the one-hot radix-4 digit from six-bit sum/carry top slices. */
  def srt4DigitSelectFromTops(sumTop: UInt, carryTop: UInt): UInt = {
    // 6-bit estimate h of zhat/W, with z = 4R and W = 2^(mBits-1).
    val estimate = (sumTop +& carryTop)(5, 0).asSInt

    val geNeg2 = estimate >= thNeg2Reg
    val geNeg1 = estimate >= thNeg1Reg
    val ge0 = estimate >= th0Reg
    val ge1 = estimate >= th1Reg
    val ge2 = estimate >= th2Reg
    val ge3 = estimate >= th3Reg
    Cat(
      !geNeg2,
      geNeg2 && !geNeg1,
      geNeg1 && !ge0,
      ge0 && !ge1,
      ge1 && !ge2,
      ge2 && !ge3,
      ge3
    )
  }

  /** Return the six-bit top slices used by the next radix-4 digit selector. */
  def srt4DigitSelect(sumIn: UInt, carryIn: UInt): UInt = {
    srt4DigitSelectFromTops(
      sumIn(fmt.mBits + 2, fmt.mBits - 3),
      carryIn(fmt.mBits + 1, fmt.mBits - 4)
    )
  }

  /** Compute the narrow top windows of the seven speculative CSA candidates.
    *
    * Only the bits needed by the second-stage digit selectors are generated:
    * the selector itself takes six sum bits and six carry bits, but those
    * slices are offset by one bit position because R = sum + 2*carry.  The
    * selector uses sum[W-1:W-6] and carry[W-2:W-7], so their union is a
    * seven-bit window; the second selector consumes sum[6:1] and carry[5:0]
    * of that window.  The low datapath bits are not duplicated.
    */
  def srt4CandidateTops(
      sumIn: UInt,
      carryIn: UInt
  ): Seq[(UInt, UInt)] = {
    // Seven-bit window at the same bit positions as the full update.  The
    // two six-bit selector slices overlap in six positions but are offset by
    // one bit, so their union spans seven positions.
    val sumShiftTop = sumIn(fmt.mBits, fmt.mBits - 6)
    val carryShiftTop = carryIn(fmt.mBits - 1, fmt.mBits - 7)
    val bU = manBReg.pad(fmt.mBits + 3)
    val b2U = Cat(bU(fmt.mBits + 1, 0), 0.U(1.W))
    val b3U = b3Reg
    val b1Top = bU(fmt.mBits + 2, fmt.mBits - 4)
    val b2Top = b2U(fmt.mBits + 2, fmt.mBits - 4)
    val b3Top = b3U(fmt.mBits + 2, fmt.mBits - 4)

    // The +1 of the positive update only changes bit 0, outside this window.
    val (sumP3, carryP3) = csa(sumShiftTop, carryShiftTop, ~b3Top)
    val (sumP2, carryP2) = csa(sumShiftTop, carryShiftTop, ~b2Top)
    val (sumP1, carryP1) = csa(sumShiftTop, carryShiftTop, ~b1Top)
    val (sumZ, carryZ) = csa(sumShiftTop, carryShiftTop, 0.U(7.W))
    val (sumN1, carryN1) = csa(sumShiftTop, carryShiftTop, b1Top)
    val (sumN2, carryN2) = csa(sumShiftTop, carryShiftTop, b2Top)
    val (sumN3, carryN3) = csa(sumShiftTop, carryShiftTop, b3Top)

    Seq(
      (sumP3(6, 1), carryP3(5, 0)),
      (sumP2(6, 1), carryP2(5, 0)),
      (sumP1(6, 1), carryP1(5, 0)),
      (sumZ(6, 1), carryZ(5, 0)),
      (sumN1(6, 1), carryN1(5, 0)),
      (sumN2(6, 1), carryN2(5, 0)),
      (sumN3(6, 1), carryN3(5, 0))
    )
  }

  /** Apply one selected radix-4 digit to the carry-save residual. */
  def srt4Update(
      sumIn: UInt,
      carryIn: UInt,
      digitSel: UInt
  ): (UInt, UInt) = {
    val sumShift = Cat(sumIn(fmt.mBits, 0), 0.U(2.W))
    val sumShiftPlusOne = Cat(sumIn(fmt.mBits, 0), 1.U(2.W))
    val carryShift = Cat(carryIn(fmt.mBits - 1, 0), 0.U(3.W))
    val bU = manBReg.pad(fmt.mBits + 3)
    val b2U = Cat(bU(fmt.mBits + 1, 0), 0.U(1.W))
    val b3U = b3Reg

    // Positive digits add 1 to 4*sum and use the complement of m*B;
    // non-positive digits use 4*sum and the selected multiple directly.
    val sumOperand = Mux(
      digitSel(0) || digitSel(1) || digitSel(2),
      sumShiftPlusOne,
      sumShift
    )
    val cOperand = Mux1H(
      (0 until 7).map(i => digitSel(i)),
      Seq(~b3U, ~b2U, ~bU, 0.U((fmt.mBits + 3).W), bU, b2U, b3U)
    )
    val (nextSum, nextCarry) = csa(sumOperand, carryShift, cOperand)
    (nextSum, nextCarry(fmt.mBits + 1, 0))
  }

  // Figure-3 style overlapped quotient selection:
  //   - first selector chooses sel1;
  //   - seven narrow speculative first-remainder windows feed seven second
  //     selectors, whose results are selected by sel1;
  //   - the datapath still runs the actual first update and second update
  //     once each, in sequence, using sel1 and sel2.
  val candidateTops = srt4CandidateTops(sumReg, carryReg)
  val sel2Candidates = candidateTops.map { case (s, c) =>
    srt4DigitSelectFromTops(s, c)
  }
  val sel1 = srt4DigitSelect(sumReg, carryReg)
  val sel1Bits = (0 until 7).map(i => sel1(i))
  val sel2 = Mux1H(sel1Bits, sel2Candidates)
  val (sum1, carry1) = srt4Update(sumReg, carryReg, sel1)
  val (nextSum, nextCarry) = srt4Update(sum1, carry1, sel2)

  // Append both radix-4 digits (four quotient bits) to the signed masks.
  val posHigh1 = sel1(0) || sel1(1)
  val posLow1 = sel1(0) || sel1(2)
  val negHigh1 = sel1(5) || sel1(6)
  val negLow1 = sel1(4) || sel1(6)
  val posHigh2 = sel2(0) || sel2(1)
  val posLow2 = sel2(0) || sel2(2)
  val negHigh2 = sel2(5) || sel2(6)
  val negLow2 = sel2(4) || sel2(6)
  val nextPos = Cat(
    posReg(iterCycles * 4 - 4, 0),
    posHigh1.asUInt,
    posLow1.asUInt,
    posHigh2.asUInt,
    posLow2.asUInt
  )
  val nextNeg = Cat(
    negReg(iterCycles * 4 - 4, 0),
    negHigh1.asUInt,
    negLow1.asUInt,
    negHigh2.asUInt,
    negLow2.asUInt
  )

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
  // Extended quotient includes all generated quotient bits, including the
  // extra bits when totalDigits is not divisible by four.
  val rawResMan = resSum(iterCycles * 4, 0)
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
      val msb = rawResMan(iterCycles * 4)
      // rawResMan contains q0..q(iterCycles * 4). The normalized mantissa consists
      // of q1..q(mBits) when q0 == 1, or q2..q(mBits + 1) otherwise. Any
      // extra generated digits lie below the mantissa/round position and
      // are included in sticky in step4.
      val resMan = Mux(
        msb,
        rawResMan(iterCycles * 4 - 1, iterCycles * 4 - fmt.mBits),
        rawResMan(iterCycles * 4 - 2, iterCycles * 4 - fmt.mBits - 1)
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
      // Find the round bit at the original mBits precision in the extended
      // quotient.  When q0 == 1 the round bit is q(mBits + 1); when q0 == 0
      // it is q(mBits + 2).  All generated quotient bits below that round
      // bit, including extra bits beyond mBits + 2, fold into sticky.
      val roundPosQ0One = iterCycles * 4 - fmt.mBits - 1
      val roundPosQ0Zero = iterCycles * 4 - fmt.mBits - 2
      val roundBit = Mux(
        step3.msb,
        rawResMan(roundPosQ0One),
        rawResMan(roundPosQ0Zero)
      )
      val stickyBit = Mux(
        step3.msb,
        rawResMan(roundPosQ0One - 1, 0).orR || remainderNonZero,
        (if (roundPosQ0Zero == 0) false.B
         else rawResMan(roundPosQ0Zero - 1, 0).orR) || remainderNonZero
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
