package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMul V9: normal, subnormal, zero, infinity, and NaN operands, with five
  * rounding modes.
  *
  * V9 places the mantissa with a single variable right shift, so the left shift
  * that normalizes a subnormal operand is never built:
  *
  *   - a subnormal operand keeps its significand unnormalized and the operand
  *     exponent stays biased, so the product exponent is expABiased +
  *     expBBiased - bias and a subnormal result uses field 0;
  *   - the left shift that would normalize the subnormal significand
  *     (manLeftShift) is subtracted from the right shift instead, so the same
  *     shifter also serves subnormal results, whose exponent is pinned to eMin
  *     and whose LSB weight is therefore fixed at 2^(eMin - mBits);
  *   - the shift amount depends only on the exponents and manLeftShift, so it
  *     is ready before the product and the shifter starts as soon as the
  *     product does. The carry that normalizes a product in [2, 4) is applied
  *     after the shift, by taking the mantissa one bit higher;
  *   - the carry itself is one selected bit of the product, because the
  *     product's MSB is either at 2^(mBits + i) or at 2^(mBits + i + 1), where
  *     2^i is the MSB of the (single) subnormal significand;
  *   - two zero bits below the product make the same shift deliver the round
  *     bit and one bit finer than the round bit, which is what tininess after
  *     rounding needs. The sticky bits are the OR of the product shifted the
  *     other way;
  *   - the subnormal decision is split in two: step3 takes a carry-free one to
  *     pick the shift, and step4 settles it with the carry for the result
  *     exponent and for tininess.
  */
class FMulV9(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Split the operands into sign, exponent, and mantissa.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Classify the operands; special values are selected in step 6.
      val (isZeroA, isSubnormalA, isInfA, isNaNA, isQNaNA, isSNaNA) =
        fmt.classify(expA, manA)
      val (isZeroB, isSubnormalB, isInfB, isNaNB, isQNaNB, isSNaNB) =
        fmt.classify(expB, manB)

      // Biased exponent of the operand: its exponent field, except that a
      // subnormal uses eMin = 1 - bias, whose biased value is 1.
      // expABiased/expBBiased: UInt(eBits); range [0, 2 * bias] (0 only for a
      // zero operand, whose datapath result is never used).
      val isSubnormalOrZeroA = expA === 0.U
      val isSubnormalOrZeroB = expB === 0.U
      val expABiased = expA + isSubnormalOrZeroA
      val expBBiased = expB + isSubnormalOrZeroB

      // Select the subnormal mantissa whose leading zeros determine the
      // exponent correction.  If both operands are subnormal, the result is
      // already known to be zero or the smallest subnormal, so one operand is
      // sufficient for the main datapath.  manSubnormal is mBits wide.
      val manSubnormal = Mux(isSubnormalA, manA, manB)
      // manLeftShift is the number of left shifts needed to move the highest
      // set bit of manSubnormal to bit mBits.  The same value is taken out of
      // the product exponent in step3 and out of the right shift in step4, so
      // no left shift is ever built.
      // The scan has to be gated: manSubnormal still holds manB when neither
      // operand is subnormal, while step3 uses manLeftShift unconditionally.
      // range: [0, mBits]
      val manLeftShift = WireInit(0.U(log2Ceil(fmt.mBits + 1).W))
      when(isSubnormalA || isSubnormalB) {
        for (i <- 0 until fmt.mBits) {
          when(manSubnormal(i) === 1.U) {
            // The last matching assignment wins, so the highest set bit
            // determines the shift: bit i moves to bit mBits after shifting by
            // mBits - i.
            manLeftShift := (fmt.mBits - i).U
          }
        }
      }

      // Keep the subnormal mantissa unnormalized; for normal inputs, restore
      // the hidden leading one.  manAActual is mBits + 1 bits wide.
      val manAActual = Cat(!isSubnormalOrZeroA, manA)
      val manBActual = Cat(!isSubnormalOrZeroB, manB)

      // Result sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Multiply the mantissas (including the hidden one).  mul is 2 * mBits +
      // 2 bits wide and lies in [2^mBits, 2^(2*mBits + 2)).
      val mul = step1.manAActual * step1.manBActual
      // Biased product exponent.  Both biased exponents are eBits wide;
      // use +& to preserve the extra carry bit. Subtract bias to drop the extra bias added.
      // So expMul is bias larger than the actual exponent.
      // range: [2 - bias, 3 * bias]
      val expMul = Wire(SInt((fmt.eBits + 2).W))
      expMul := (step1.expABiased +& step1.expBBiased)
        .pad(fmt.eBits + 2)
        .asSInt - fmt.bias.S
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normal x normal: the product is in [1, 4) x 2^(expA + expB).
      // Normal x subnormal: the subnormal significand stays unnormalized, so
      // the product is scaled down by 2^manLeftShift.  The left shift that
      // would normalize it is never materialized: the same amount is taken out
      // of the right shift in step4, so one right shift places the mantissa.

      // Biased exponent of the product as if the subnormal significand had been
      // normalized.  A normal x subnormal product can be as small as
      // 2^(2*eMin - mBits), so keep one extra exponent bit.  The subnormal
      // boundary eMin - 1 is biased 0.
      // range: [2 - bias - mBits, 3*bias]
      val expMulAfterShift = Wire(SInt((fmt.eBits + 2).W))
      expMulAfterShift := step2.expMul - step1.manLeftShift
        .pad(fmt.eBits + 2)
        .asSInt

      // The right shift R follows from where the result LSB has to land: the
      // product occupies bits [2*mBits - 1, 0] of mul >> R, so its LSB has
      // weight 2^(expMul - 2*mBits + R).
      //   Normal result: the LSB has weight 2^(expMulAdj - mBits), and
      //     expMulAdj is expMul - manLeftShift plus the carry, so
      //     R = mBits + carry - manLeftShift.
      //   Subnormal result: the LSB weight is fixed at 2^(eMin - mBits), so
      //     R = mBits + 1 - bias - expMul.
      // Both candidates come from the exponents and manLeftShift alone, so the
      // shifter starts as soon as the product is ready.  Only the normal result
      // depends on the carry, and only by one bit, so the carry is left out
      // here and step4 takes the mantissa one bit higher when it is set.
      // Normal shift candidate, without the carry.
      // range: [0, mBits]
      val normalRightShift = fmt.mBits.U - step1.manLeftShift
      // Subnormal shift candidate.  step2.expMul is already biased, so
      // mBits + 1 - bias - expMul with an unbiased expMul is mBits + 1 - expMul
      // here.  The subtraction wraps when the product is normal, and the value
      // is unused then.
      // range: [1, mBits + bias - 1]
      val subnormalRightShift = Wire(SInt((fmt.eBits + 2).W))
      subnormalRightShift := (fmt.mBits + 1).S((fmt.eBits + 2).W) - step2.expMul
      // Set while the normalized product's biased exponent, without the carry,
      // is at or below 0 (unbiased eMin - 1), i.e. while the product is below
      // the smallest normal.  Such a result has its exponent pinned to eMin, so
      // its LSB weight is fixed at 2^(eMin - mBits); the subnormal shift
      // candidate is the larger one exactly then, and this single comparison
      // picks the shift.
      // It deliberately ignores the carry, since the shifter must not wait for
      // it.  A product exactly on the boundary therefore counts as subnormal
      // here; the bit that the carry adds is already part of this shift amount,
      // and step4 decides the actual result with the carry in hand.
      val outputSubnormal = Wire(Bool())
      outputSubnormal := expMulAfterShift <= 0.S
      // range: [0, mBits + bias - 1] (fp32: [0, 149])
      val rightShift = Wire(UInt((fmt.eBits + 2).W))
      rightShift := Mux(
        outputSubnormal,
        subnormalRightShift.asUInt,
        normalRightShift.pad(fmt.eBits + 2)
      )
    }
  }

  val step4 = prefix("step4") {
    new {
      // This step turns the shifted product into the fields that step5 and
      // step6 need: the truncated mantissa with its round and sticky bits, the
      // biased exponent, and the same three values one bit finer for tininess
      // after rounding.

      // The single right shift.  Two zero bits hang below the product so that
      // the shift also puts the bits just below the mantissa window on fixed
      // positions; window, round, and sticky then need no comparison per
      // product bit.  With shifted(j) = mul(j + rightShift - 2), a normal
      // shift gives the layout
      //   shifted(mBits + 2)      implicit leading one of a normal result
      //   shifted(mBits + 1 : 2)  result mantissa, mBits bits
      //   shifted(1)              round bit (1/2 LSB)
      //   shifted(0)              one bit finer than the round bit, i.e. the
      //                           round bit of the unbounded-precision rounding
      //                           that tininess after rounding has to use
      // and everything below the round bit is the sticky part.  Taking the
      // mantissa one bit higher when the carry is set moves all of it up by one
      // bit.
      val shifted = Cat(step2.mul, 0.U(2.W)) >> step3.rightShift

      // carry: set when the product is in [2, 4) rather than [1, 2).  That is
      // one product bit.  With both operands normal the product spans
      // [2^(2*mBits), 2^(2*mBits + 2)), so it is bit 2*mBits + 1.  With a
      // subnormal operand whose significand has its MSB at 2^i, the product's
      // MSB is at 2^(mBits + i) or one bit above it, so the carry is bit
      // mBits + 1 + i.
      // Either way it is a single product bit, selected without a shifter, so
      // it is ready as soon as the product is, in parallel with the shift
      // above.  The priority scan over manSubnormal is repeated here rather
      // than sharing step1.manLeftShift, so that neither scan waits for the
      // other.
      val carry = Wire(Bool())
      carry := step2.mul(fmt.mBits * 2 + 1)
      when(step1.isSubnormalA || step1.isSubnormalB) {
        carry := false.B
        for (i <- 0 until fmt.mBits) {
          when(step1.manSubnormal(i) === 1.U) {
            carry := step2.mul(fmt.mBits + 1 + i)
          }
        }
      }

      // Set for every exact product below 2^eMin, which is the tininess-before-
      // rounding candidate used in step6 and also decides the result exponent.
      // This settles the boundary that step3 left open: a product exactly on it
      // is normal when the carry lifts it.
      val tinyAfterShift = step3.expMulAfterShift < 0.S ||
        (step3.expMulAfterShift === 0.S && !carry)
      // Set when the carry moves the mantissa one bit up.  The boundary shift
      // already includes that bit, so only a normal shift sees it here; a
      // subnormal result does not use it.
      val shiftOne = !step3.outputSubnormal && carry

      // resManAfterShift: mBits, without the implicit leading one, which sits
      // on bit mBits + 2 of the shifted word, or on bit mBits + 3 when the
      // carry moved the mantissa up.
      val resManAfterShift =
        Mux(
          shiftOne,
          shifted(fmt.mBits + 2, 3),
          shifted(fmt.mBits + 1, 2)
        )

      // RS: roundBit is the first discarded bit (1/2 LSB); sticky is the OR of
      // all remaining discarded bits.  This is sufficient for all five
      // rounding modes.
      val roundBitNoShiftOne = shifted(1)
      // One bit further up when the shift is one bit more.
      val roundBitAfterShift =
        Mux(shiftOne, shifted(2), roundBitNoShiftOne)

      // sticky = all product bits below round (index < rightShift - 1).
      // Shifting the product up by what the right shift discarded moves
      // exactly those bits to the top of the word, so their OR needs no
      // comparison per bit.  rightShift can be larger than the product is
      // wide, so the amount is clamped to 0: every product bit is below the
      // round bit then, and ORing the whole product is the right answer.
      val stickyShift = Wire(UInt(log2Ceil(2 * fmt.mBits + 3).W))
      stickyShift := Mux(
        step3.rightShift > (fmt.mBits * 2 + 3).U,
        0.U,
        (fmt.mBits * 2 + 3).U - step3.rightShift
      )
      // The product with the discarded low bits lifted to the top of the word.
      // The amount reaches 2*mBits + 3, one past the top product bit, so the
      // shift needs one extra bit and the slice drops what leaves the product.
      val mulLeftShifted = Wire(UInt((fmt.mBits * 2 + 2).W))
      mulLeftShifted := (step2.mul << stickyShift)(fmt.mBits * 2 + 1, 0)
      val stickyNoShiftOne = mulLeftShifted.orR
      // With the shift one bit more, the round bit joins the sticky.
      val stickyBitAfterShift =
        Mux(
          shiftOne,
          stickyNoShiftOne | roundBitNoShiftOne,
          stickyNoShiftOne
        )

      // The same rounding one bit finer, i.e. at the unbounded exponent.
      // Tininess after rounding needs it because IEEE 754 rounds at the
      // destination precision before testing for tininess, which is one bit
      // finer than the subnormal LSB.  It only changes the outcome when the
      // coarser mantissa is all ones, i.e. when the product is within one
      // subnormal LSB of the smallest normal, and shiftOne is clear there, so
      // the finer values are fixed slices as well: round is one bit below the
      // output round bit, and the mantissa window is one bit lower.
      val roundBitForTiny = shifted(0)
      // The lifted product holds the coarser round bit in its top bit, so
      // dropping that bit leaves the OR of the bits below the finer round bit.
      val stickyBitForTiny = mulLeftShifted(fmt.mBits * 2, 0).orR
      val resManForTiny = shifted(fmt.mBits, 1)

      // Biased exponent of the normalized product, i.e. the exponent field of a
      // normal result before the rounding carry.  step6 adds the carry to it
      // and compares the sum against the overflow bound.
      // A subnormal result pins it to 0, its exponent field, because the field
      // does not follow expMulAdj there.  The tininess test takes its binade
      // from step3.expMulAfterShift instead, which this pinning would hide.
      // The carry of a subnormal result is not meaningful either: it is read
      // from a product bit position that assumes the normal shift, which the
      // shift for the fixed subnormal LSB replaced.
      // range: [0, 3 * bias + 1]
      val expMulAdj =
        step3.expMulAfterShift + Mux(carry, 1.S, 0.S)
      val expMulAdjAfterShift =
        Mux(tinyAfterShift, 0.S, expMulAdj)
    }
  }

  val step5 = prefix("step5") {
    new {
      // Decide whether to increment the truncated mantissa.  The increment can
      // carry into the exponent; bits shifted out by the subnormal adjustment
      // are already reflected in the RS bits.
      val increment = Common.roundingLogic(
        io.roundingMode,
        step1.resSign,
        step4.roundBitAfterShift,
        step4.stickyBitAfterShift,
        step4.resManAfterShift(0)
      )
    }
  }

  val step6 = prefix("step6") {
    new {
      // Add the rounding increment; it may carry out of the mantissa
      // (e.g. 11...11 + 1 = 10...00).  Use +& for the extra carry bit.
      // resManAfterPlus: mBits + 1 bits; carryAfterPlus is bit mBits.
      val resManAfterPlus =
        Mux(
          step5.increment,
          step4.resManAfterShift +& 1.U,
          step4.resManAfterShift
        )
      val carryAfterPlus = resManAfterPlus(fmt.mBits)

      // Overflow when the exponent after the rounding carry passes eMax.
      // carryAfterPlus is 0 or 1, so the test
      //   expMulAdjAfterShift + carryAfterPlus > eMax + bias
      // splits into a comparison that needs the carry and one that does not.
      // The carry-independent part starts as soon as the exponent is known,
      // before the rounding add finishes.
      val overflowBound = (fmt.eMax + fmt.bias).S
      val overflowWithoutCarry = step4.expMulAdjAfterShift > overflowBound
      val overflowWithCarry = step4.expMulAdjAfterShift === overflowBound
      val overflow =
        overflowWithoutCarry || (overflowWithCarry && carryAfterPlus)
      // resManFinal: mBits; overflow uses all ones for maxFinite.
      val resManFinal = Wire(UInt(fmt.mBits.W))

      // Tininess after rounding.
      //
      // IEEE 754 rounds at the destination precision with an unbounded
      // exponent before testing for tininess.  A result at or above the
      // smallest normal is never tiny, and one below half the smallest normal
      // stays tiny at any precision, so only the binade that ends at the
      // smallest normal can round up into it.  In that binade the increment is
      // recomputed one bit finer than step4 rounds at the subnormal LSB.
      val tinyAfterRound = Wire(Bool())
      when(!step4.tinyAfterShift) {
        // At or above the smallest normal: never tiny.
        tinyAfterRound := false.B
      }.elsewhen(step3.expMulAfterShift < 0.S) {
        // Below that binade: rounding cannot reach the smallest normal.
        tinyAfterRound := true.B
      }.otherwise {
        // Only an all-ones significand can carry into 2.0.  IEEE 754 rounds at
        // the unbounded exponent before testing for tininess, i.e. one bit
        // finer than the subnormal LSB, so use resManForTiny and friends
        // instead of the mantissa above; rounding at the subnormal LSB would
        // round a tie up to the smallest normal and report the result as not
        // tiny.
        when(step4.resManForTiny === ((BigInt(1) << fmt.mBits) - 1).U) {
          // Recompute the increment at that finer precision.  This is the
          // rounding that can cross into the smallest normal.
          val incrementForTiny = Common.roundingLogic(
            io.roundingMode,
            step1.resSign,
            step4.roundBitForTiny,
            step4.stickyBitForTiny,
            step4.resManForTiny(0)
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

      // Start with all flags clear.
      io.flags := FloatFlags.zero

      // resExp: UInt(eBits).  In the normal/subnormal path this is the
      // biased exponent [0, 2*bias] (fp32: [0, 254]); overflow overrides it
      // with the infinity exponent.
      val resExp = Wire(UInt(fmt.eBits.W))

      // Handle exponent overflow.  Select infinity or the largest finite
      // value from the rounding mode and result sign:
      //   RNE: infinity
      //   RNA: infinity
      //   RUP: +infinity, -maxFinite
      //   RDN: +maxFinite, -infinity
      //   RTZ: maxFinite
      // maxFinite has biased exponent 2^eBits-2 and all-ones mantissa.
      when(overflow) {
        // Overflow result depends on the rounding mode and sign.
        when(io.roundingMode === RoundingMode.RDN) {
          // Toward negative infinity.
          when(step1.resSign === 0.U) {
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
          when(step1.resSign === 0.U) {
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
        // The biased exponent is precomputed; only the rounding carry is left.
        // It also promotes a rounded subnormal result from field 0 to 1, i.e.
        // to the smallest normal.
        // carryAfterPlus is added as an unsigned 0 or 1: converting the one-bit
        // Bool to SInt sign-extends it, so a carry would subtract instead.
        resExp := (step4.expMulAdjAfterShift +
          Mux(carryAfterPlus, 1.S, 0.S)).asUInt
        resManFinal := Mux(
          carryAfterPlus,
          0.U,
          resManAfterPlus(fmt.mBits - 1, 0)
        )
      }

      // Select the final result from the special-value cases.  NaN has
      // priority, then infinity, then zero; otherwise use the finite path.
      // Every branch below assigns all three fields.
      // Widths: finalSign 1 bit, finalExp eBits, finalMan mBits.
      val finalSign = Wire(Bool())
      val finalExp = Wire(UInt(fmt.eBits.W))
      val finalMan = Wire(UInt(fmt.mBits.W))
      when(step1.isZeroA) {
        // A is zero.
        when(step1.isInfB || step1.isNaNB) {
          // 0 * infinity, or 0 * NaN: qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid only for infinity (0 * inf) or an sNaN.
          io.flags.invalid := step1.isInfB || step1.isSNaNB
        }.otherwise {
          // 0 * finite, or 0 * zero: signed zero.
          finalSign := step1.resSign
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }
      }.elsewhen(step1.isInfA) {
        // A is infinity.
        when(step1.isZeroB || step1.isNaNB) {
          // infinity * 0, or infinity * NaN: qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid only for zero (inf * 0) or an sNaN.
          io.flags.invalid := step1.isZeroB || step1.isSNaNB
        }.otherwise {
          // infinity * finite, or infinity * infinity: signed infinity.
          finalSign := step1.resSign
          finalExp := fmt.expInf
          finalMan := fmt.manInf
        }
      }.elsewhen(step1.isNaNA) {
        // A is NaN: canonical qNaN.
        finalSign := false.B
        finalExp := fmt.expQNaN
        finalMan := fmt.manQNaN
        // Invalid when A or B is an sNaN.
        io.flags.invalid := step1.isSNaNA || step1.isSNaNB
      }.otherwise {
        // A is finite non-zero.
        when(step1.isZeroB) {
          // finite * zero: signed zero.
          finalSign := step1.resSign
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }.elsewhen(step1.isInfB) {
          // finite * infinity: signed infinity.
          finalSign := step1.resSign
          finalExp := fmt.expInf
          finalMan := fmt.manInf
        }.elsewhen(step1.isNaNB) {
          // finite * NaN: canonical qNaN.
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          // Invalid when B is an sNaN.
          io.flags.invalid := step1.isSNaNB
        }.otherwise {
          // Both operands are finite non-zero.
          finalSign := step1.resSign
          finalExp := resExp
          finalMan := resManFinal
          // Overflow when the rounded exponent is above eMax.
          io.flags.overflow := overflow
          // Inexact when any bit was discarded, or on overflow.
          io.flags.inexact := step4.roundBitAfterShift || step4.stickyBitAfterShift || overflow
          // IEEE 754 raises underflow only for a tiny result that is also
          // inexact; an exact subnormal has no underflow.
          when(io.tininessMode === TininessMode.Before) {
            io.flags.underflow := step4.tinyAfterShift && io.flags.inexact
          }.otherwise {
            io.flags.underflow := tinyAfterRound && io.flags.inexact
          }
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
