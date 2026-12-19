package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FDiv V2: divider for normal operands with normal results.
  *
  * Supports both operand signs and all five rounding modes. Overflow and
  * underflow are outside the supported domain and are not handled.
  */
class FDivV2(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FDivIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Extract the sign, biased exponent, and fraction fields.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Convert the biased exponents to unbiased exponents. For normal
      // inputs, expAActual/expBActual are SInt(eBits) values in
      // [1 - bias, bias]; for fp32 this is [-126, 127].
      val expAActual = expA.asSInt - fmt.bias.S
      val expBActual = expB.asSInt - fmt.bias.S

      // Restore the implicit leading one. The resulting significands are
      // mBits + 1 bits wide and lie in [2^mBits, 2^(mBits + 1)).
      val manAActual = manA + (BigInt(1) << fmt.mBits).U
      val manBActual = manB + (BigInt(1) << fmt.mBits).U

      // Result sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Restoring division of the (mBits + 1)-bit significands A and B.
      // Generate mBits + 3 quotient bits: q0 is the integer bit,
      // q1..q(mBits + 1) are the fractional bits, and q(mBits + 2) is
      // the extra round bit needed when q0 == 0. After each iteration,
      // manAIter holds the remainder r with 0 <= r < B, which fits in
      // mBits + 1 bits.
      val manAIter = Wire(Vec(fmt.mBits + 4, UInt((fmt.mBits + 1).W)))
      val resIter = Wire(Vec(fmt.mBits + 3, Bool()))
      // First quotient bit: q0 = (A >= B), with remainder A - q0 * B.
      manAIter(0) := step1.manAActual
      when(manAIter(0) >= step1.manBActual) {
        resIter(0) := true.B
        manAIter(1) := manAIter(0) - step1.manBActual
      }.otherwise {
        resIter(0) := false.B
        manAIter(1) := manAIter(0)
      }
      for (i <- 1 until (fmt.mBits + 3)) {
        // Compare 2 * r with B. The shift is performed only in the
        // comparison and subtraction expressions, so the stored
        // remainder stays in [0, B) and needs no extra bit.
        when((manAIter(i) << 1) >= step1.manBActual) {
          resIter(i) := true.B
          manAIter(i + 1) := (manAIter(i) << 1) - step1.manBActual
        }.otherwise {
          resIter(i) := false.B
          manAIter(i + 1) := manAIter(i) << 1
        }
      }

      // Concatenate all quotient bits q0..q(mBits + 2), with q0 as the MSB.
      val resMan = Cat(resIter)
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the quotient into [1, 2). When A >= B, q0 is 1 and the
      // quotient lies in [1, 2). When A < B, q0 is 0, q1 is always 1,
      // and the quotient lies in (1/2, 1); drop q1 and decrement the
      // exponent by one.
      val msb = step2.resMan(fmt.mBits + 2)
      // step2.resMan contains q0..q(mBits + 2). The normalized mantissa
      // consists of q1..q(mBits) when q0 == 1, or q2..q(mBits + 1)
      // otherwise.
      val resMan = Mux(
        msb,
        step2.resMan(fmt.mBits + 1, 2),
        step2.resMan(fmt.mBits, 1)
      )

      // The quotient exponent before normalization is expA - expB.
      // expDiff/expAdj: SInt(eBits + 2).
      val expDiff = Wire(SInt((fmt.eBits + 2).W))
      expDiff := step1.expAActual -& step1.expBActual
      // expAdj is the adjusted unbiased exponent.
      val expAdj = Mux(msb, expDiff, expDiff - 1.S)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Compute the round and sticky bits for the normalized mantissa.
      // q(mBits + 1) is the round bit when q0 == 1, and q(mBits + 2) is
      // the round bit when q0 == 0.
      val roundBit = Mux(step3.msb, step2.resMan(1), step2.resMan(0))
      // The sticky bit is the OR of all bits below the round bit, which is
      // set iff the remainder after the round bit is nonzero.
      val stickyBit = Mux(
        step3.msb,
        step2.manAIter(fmt.mBits + 2).orR,
        step2.manAIter(fmt.mBits + 3).orR
      )
    }
  }

  val step5 = prefix("step5") {
    new {
      // Decide whether to increment the truncated mantissa. The increment can
      // carry into the exponent.
      val increment = Common.roundingLogic(
        io.roundingMode,
        step1.resSign,
        step4.roundBit,
        step4.stickyBit,
        step3.resMan(0)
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
          step3.resMan +& 1.U,
          step3.resMan
        )
      val carryAfterPlus = resManAfterPlus(fmt.mBits)

      // On carry, increment the exponent and clear the mantissa.
      val expDivAdjAfterPlus =
        Mux(
          carryAfterPlus,
          step3.expAdj + 1.S,
          step3.expAdj
        )
      val resManFinal =
        Mux(carryAfterPlus, 0.U, resManAfterPlus(fmt.mBits - 1, 0))

      // Add the bias and pack the result. Within the supported domain,
      // the biased exponent lies in [1, 2 * bias] (fp32: [1, 254]).
      val resExp = expDivAdjAfterPlus + fmt.bias.S

      io.res := fmt.compose(
        step1.resSign,
        // Keep the low eBits bits of the exponent; an out-of-range
        // exponent wraps and is outside the supported domain.
        resExp.asUInt(fmt.eBits - 1, 0),
        resManFinal
      )

      // Exception flags are not implemented.
      io.flags := FloatFlags.zero
    }
  }
}
