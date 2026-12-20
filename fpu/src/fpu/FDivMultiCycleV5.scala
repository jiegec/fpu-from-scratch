package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FDivMultiCycleV5: multi-cycle divider for normal, subnormal, zero,
  * infinity, and NaN operands, with five rounding modes.
  *
  * V5 is based on V4 and executes two carry-save radix-4 SRT steps per
  * iteration cycle, producing four binary quotient bits per cycle.  The
  * radix-4 step is V4's carry-save implementation with signed quotient
  * digits {-3..3} and residual R = sum + 2 * carry kept in [-B, B).
  *
  * There are mBits + 2 meaningful fractional quotient digits.  V5 always
  * completes ceil((mBits + 2) / 4) full cycles, so when that count is not
  * divisible by four, up to three extra quotient bits are generated.  Those
  * bits are not discarded by taking an early partial-cycle result; they stay
  * in the extended quotient masks, and the rounding logic finds the round
  * bit at the original precision while accumulating all lower quotient bits
  * plus the final residual into sticky.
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

  // Three control states: input decode, two-step radix-4 SRT iterations,
  // output normalization/rounding.  There are mBits + 2 meaningful
  // fractional digits.  V5 always runs ceil((mBits + 2) / 4) complete
  // cycles; extra digits (0..3) remain in the extended quotient masks and are
  // consumed by the round/sticky logic instead of being cut off early.
  val sInput :: sIterate :: sOutput :: Nil = Enum(3)
  val state = RegInit(sInput)
  val targetDigits = fmt.mBits + 2
  val iterCycles = (targetDigits + 3) / 4
  val totalDigits = iterCycles * 4
  val maskW = totalDigits + 1
  val lastCycle = (iterCycles - 1).U
  val iter = RegInit(0.U(log2Ceil(iterCycles).W))

  // Carry-save residual R = sum + 2 * carry and the signed quotient digit
  // masks.  Each iteration shifts one new digit into the accumulating masks.
  val sumReg = RegInit(0.U((fmt.mBits + 3).W))
  val carryReg = RegInit(0.U((fmt.mBits + 2).W))
  val posReg = RegInit(0.U(maskW.W))
  val negReg = RegInit(0.U(maskW.W))
  // Radix-4 digit-selection thresholds, precomputed once per division and
  // held across all iteration cycles.
  val thUp1Reg = RegInit(0.U(5.W))
  val thUp3Reg = RegInit(0.U(5.W))
  val thUp5Reg = RegInit(0.U(5.W))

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

  // The radix-4 digit boundaries are at 8R = m*B for m = 1, 3, 5.
  // With v = 2^(mBits - 4) and TS estimating R/v, the boundaries in
  // integer-estimate units are t = ceil(m*B/(8v)) = ceil(m*bFix/32), where
  // bFix = floor(4B/v) is the top 7 bits of the normalized significand B
  // (64..127).  The estimate error is at most one unit, while the digit
  // overlap margin is B/(8v) >= 2 units, so these thresholds are exact.
  val bFixIn = step1.manBActual(fmt.mBits, fmt.mBits - 6)
  val bFixWide = bFixIn.pad(11)
  val b3In = (bFixWide << 1) + bFixWide
  val b5In = (bFixWide << 2) + bFixWide
  val t1In = bFixIn(6, 5).pad(3) + bFixIn(4, 0).orR.asUInt
  val t3In = b3In(9, 5) + b3In(4, 0).orR.asUInt
  val t5In = b5In(9, 5) + b5In(4, 0).orR.asUInt

  // Handshake completes in the input state: latch the decoded metadata and
  // initialize R(0), the signed-digit accumulators (q0 = +1) and the counter.
  io.input.ready := state === sInput
  val loadInput = state === sInput && io.input.valid

  when(state === sInput) {
    when(io.input.valid) {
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
      // Store t-1 (1..19, fits 5 bits).  The same threshold serves the
      // positive side (TS >= t-1) and, via the inverted low bits, the
      // negative side (TS >= -t  <=>  ~low6(TS) <= t-1).
      thUp1Reg := (t1In - 1.U).pad(5)
      thUp3Reg := (t3In - 1.U).pad(5)
      thUp5Reg := (t5In - 1.U).pad(5)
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

  /** Compute the seven parallel carry-save radix-4 candidates and their
    * one-hot digit selection for one SRT4 step.
    *
    * The returned candidate order is +3,+2,+1,0,-1,-2,-3.  The caller may
    * either select immediately (srt4Step) or feed every candidate into a
    * speculative next step.
    */
  def srt4Candidates(
      sumIn: UInt,
      carryIn: UInt
  ): (Seq[UInt], Seq[UInt], Seq[Bool]) = {
    val w = fmt.mBits + 3
    val vBit = fmt.mBits - 4

    // High-slice estimate: TS is floor(R/v) or floor(R/v)-1, so n = TS + 1
    // approximates R/v with error at most one unit.  The thresholds
    // thUp<th> = ceil(m*bFix/32)-1 and thDn<th> = -ceil(m*bFix/32) are the
    // radix-4 digit boundaries in estimate units, precomputed once per
    // division in the input state.
    val sumTop = sumIn(w - 1, vBit)
    val carryTop = carryIn(w - 2, vBit - 1)
    val estimate = (sumTop +& carryTop)(6, 0).asSInt

    // CSA update operands for R' = 4R - d*B: 4*sum, 8*carry, and -d*B.
    val sumShift = Cat(sumIn(w - 3, 0), 0.U(2.W))
    val carryShift = Cat(carryIn(w - 4, 0), 0.U(3.W))
    val bU = manBReg.pad(w)
    val b2U = Cat(bU(w - 2, 0), 0.U(1.W))
    val b3U = b3Reg

    // Share a^b and a&b across the seven CSA candidates:
    // csa(a, b, c) has sum = (a^b)^c and carry = (a&b) | ((a^b)&c).
    // Note sumShiftPlusOne differs from sumShift only in bit 0 (whose value
    // is 0), and carryShift has its low 3 bits zero, so the positive and
    // base candidates share both p and g.
    val pBase = sumShift ^ carryShift
    val gBase = sumShift & carryShift
    val pPlus = pBase ^ 1.U(w.W)
    val nP3 = ~b3U
    val nP2 = ~b2U
    val nP1 = ~bU
    val sumP3 = pPlus ^ nP3
    val carryP3 = gBase | (pPlus & nP3)
    val sumP2 = pPlus ^ nP2
    val carryP2 = gBase | (pPlus & nP2)
    val sumP1 = pPlus ^ nP1
    val carryP1 = gBase | (pPlus & nP1)
    val sumZ = pBase
    val carryZ = gBase
    val sumN1 = pBase ^ bU
    val carryN1 = gBase | (pBase & bU)
    val sumN2 = pBase ^ b2U
    val carryN2 = gBase | (pBase & b2U)
    val sumN3 = pBase ^ b3U
    val carryN3 = gBase | (pBase & b3U)

    // Digit thresholds: 8R against +/-B, +/-3B and +/-5B.
    // Signed 7-bit comparisons become 5-bit unsigned comparisons plus sign
    // and high-bit guards: positive thresholds require sign = 0; negative
    // thresholds hold automatically when sign = 0.
    val estU = estimate.asUInt
    val estNeg = estU(6)
    val estMag = estU(5, 0)
    val invMag = ~estMag
    val geB =
      !estNeg && (estMag(5) || estMag(4, 0) >= thUp1Reg)
    val ge3B =
      !estNeg && (estMag(5) || estMag(4, 0) >= thUp3Reg)
    val ge5B =
      !estNeg && (estMag(5) || estMag(4, 0) >= thUp5Reg)
    val gtNegB =
      !estNeg || (!invMag(5) && invMag(4, 0) <= thUp1Reg)
    val gtNeg3B =
      !estNeg || (!invMag(5) && invMag(4, 0) <= thUp3Reg)
    val gtNeg5B =
      !estNeg || (!invMag(5) && invMag(4, 0) <= thUp5Reg)

    val digitSel = Seq(
      ge5B,
      ge3B && !ge5B,
      geB && !ge3B,
      gtNegB && !geB,
      gtNeg3B && !gtNegB,
      gtNeg5B && !gtNeg3B,
      !gtNeg5B
    )
    val candidateSums = Seq(sumP3, sumP2, sumP1, sumZ, sumN1, sumN2, sumN3)
    val candidateCarries = Seq(
      carryP3, carryP2, carryP1, carryZ, carryN1, carryN2, carryN3
    )
    (candidateSums, candidateCarries, digitSel)
  }

  /** Advance the carry-save radix-4 SRT recurrence by one digit. */
  def srt4Step(
      sumIn: UInt,
      carryIn: UInt,
      posIn: UInt,
      negIn: UInt
  ): (UInt, UInt, UInt, UInt) = {
    val w = fmt.mBits + 3
    val (candidateSums, candidateCarries, digitSel) =
      srt4Candidates(sumIn, carryIn)
    val nextSum = Mux1H(digitSel, candidateSums)
    val nextCarry =
      Mux1H(digitSel, candidateCarries.map(_(w - 2, 0)))

    // Digit +3,+2,+1,0,-1,-2,-3 occupies two adjacent signed quotient bits.
    val posHigh = digitSel(0) || digitSel(1)
    val posLow = digitSel(0) || digitSel(2)
    val negHigh = digitSel(5) || digitSel(6)
    val negLow = digitSel(4) || digitSel(6)
    val nextPos = Cat(
      posIn(maskW - 3, 0),
      posHigh.asUInt,
      posLow.asUInt
    )
    val nextNeg = Cat(
      negIn(maskW - 3, 0),
      negHigh.asUInt,
      negLow.asUInt
    )
    (nextSum, nextCarry, nextPos, nextNeg)
  }

  // Two radix-4 SRT steps per iteration cycle, producing four binary
  // quotient bits.  The second step is evaluated speculatively for all seven
  // first-step candidates in parallel, then the final result is selected by
  // the first digit.  This removes the second digit-selection chain from the
  // critical path (at the cost of seven second-step SRT4 networks).
  // Every cycle is full: when targetDigits is not a multiple of four, the
  // extra quotient bits are retained in the masks and used by step4.
  val (sumCands1, carryCands1, sel1) =
    srt4Candidates(sumReg, carryReg)
  val posShift1 = posReg(maskW - 3, 0)
  val negShift1 = negReg(maskW - 3, 0)
  val firstPos = Seq(
    Cat(posShift1, 1.U(1.W), 1.U(1.W)), // +3
    Cat(posShift1, 1.U(1.W), 0.U(1.W)), // +2
    Cat(posShift1, 0.U(1.W), 1.U(1.W)), // +1
    Cat(posShift1, 0.U(1.W), 0.U(1.W)), //  0
    Cat(posShift1, 0.U(1.W), 0.U(1.W)), // -1
    Cat(posShift1, 0.U(1.W), 0.U(1.W)), // -2
    Cat(posShift1, 0.U(1.W), 0.U(1.W))  // -3
  )
  val firstNeg = Seq(
    Cat(negShift1, 0.U(1.W), 0.U(1.W)), // +3
    Cat(negShift1, 0.U(1.W), 0.U(1.W)), // +2
    Cat(negShift1, 0.U(1.W), 0.U(1.W)), // +1
    Cat(negShift1, 0.U(1.W), 0.U(1.W)), //  0
    Cat(negShift1, 0.U(1.W), 1.U(1.W)), // -1
    Cat(negShift1, 1.U(1.W), 0.U(1.W)), // -2
    Cat(negShift1, 1.U(1.W), 1.U(1.W))  // -3
  )
  val branches = (0 until 7).map { i =>
    srt4Step(sumCands1(i), carryCands1(i), firstPos(i), firstNeg(i))
  }
  val nextSum = Mux1H(sel1, branches.map(_._1))
  val nextCarry = Mux1H(sel1, branches.map(_._2))
  val nextPos = Mux1H(sel1, branches.map(_._3))
  val nextNeg = Mux1H(sel1, branches.map(_._4))

  // The residual registers only need to hold their value while an output
  // response is valid or an input is being awaited; both are followed by an
  // input handshake that reloads R(0).  Updating them every cycle selects
  // between init and next with a single mux (no per-register clock-enable),
  // keeping the iteration path out of an extra state-enable gate.
  sumReg := Mux(loadInput, initSum, nextSum)
  carryReg := Mux(loadInput, initCarry(fmt.mBits + 1, 0), nextCarry)
  posReg := Mux(loadInput, 1.U, nextPos)
  negReg := Mux(loadInput, 0.U, nextNeg)

  when(state === sIterate) {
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
  // extra bits when targetDigits is not divisible by four.
  val rawQ = resSum(totalDigits, 0)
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
      val msb = rawQ(totalDigits)
      // rawQ contains q0..q(totalDigits). The normalized mantissa consists
      // of q1..q(mBits) when q0 == 1, or q2..q(mBits + 1) otherwise. Any
      // extra generated digits lie below the mantissa/round position and
      // are included in sticky in step4.
      val resMan = Mux(
        msb,
        rawQ(totalDigits - 1, totalDigits - fmt.mBits),
        rawQ(totalDigits - 2, totalDigits - fmt.mBits - 1)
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
      val roundPosQ0One = totalDigits - fmt.mBits - 1
      val roundPosQ0Zero = totalDigits - fmt.mBits - 2
      val roundBit = Mux(
        step3.msb,
        rawQ(roundPosQ0One),
        rawQ(roundPosQ0Zero)
      )
      val stickyBelowRound = Mux(
        step3.msb,
        rawQ(roundPosQ0One - 1, 0).orR,
        if (roundPosQ0Zero == 0) false.B
        else rawQ(roundPosQ0Zero - 1, 0).orR
      )
      val stickyBit = stickyBelowRound || remainderNonZero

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
