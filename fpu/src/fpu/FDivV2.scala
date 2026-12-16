package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FDiv V2: divider for normal operands and normal results.
  *
  * V2 TODO.
  */
class FDivV2(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FAddIO(fmt))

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
      val manAActual = manA + (1 << fmt.mBits).U
      val manBActual = manB + (1 << fmt.mBits).U
    }
  }

  val step2 = prefix("step2") {
    new {
      // Restoring division of the (mBits + 1)-bit significands A and B.
      // Generate mBits + 2 quotient bits: q0 is the integer bit and the
      // remaining mBits + 1 bits are fractional bits. After the first
      // step, manAIter holds a remainder r with 0 <= r < B, so r fits in
      // mBits + 1 bits.
      val manAIter = Wire(Vec(fmt.mBits + 2, UInt((fmt.mBits + 1).W)))
      val resIter = Wire(Vec(fmt.mBits + 2, Bool()))
      // First quotient bit: q0 = (A >= B), with remainder A - q0 * B.
      manAIter(0) := step1.manAActual
      when(manAIter(0) >= step1.manBActual) {
        resIter(0) := true.B
        manAIter(1) := manAIter(0) - step1.manBActual
      }.otherwise {
        resIter(0) := false.B
        manAIter(1) := manAIter(0)
      }
      for (i <- 1 until (fmt.mBits + 2)) {
        // Compare 2 * r with B. The shift is performed only in the
        // comparison and subtraction expressions, so the stored
        // remainder stays in [0, B) and needs no extra bit.
        when((manAIter(i) << 1) >= step1.manBActual) {
          resIter(i) := true.B
          if (i < fmt.mBits + 1) {
            manAIter(i + 1) := (manAIter(i) << 1) - step1.manBActual
          }
        }.otherwise {
          resIter(i) := false.B
          if (i < fmt.mBits + 1) {
            manAIter(i + 1) := manAIter(i) << 1
          }
        }
      }

      // Concatenate the quotient bits q0..q(mBits + 1), with q0 as the MSB.
      val resMan = Cat(resIter)

      // Compute round and sticky bit, although we are in division.
      // Round: is the remainder >= B / 2?
      // Sticky: is the remainder > B / 2?
      val lastA = manAIter(fmt.mBits + 1)
      val stickyBit = (lastA << 1) > step1.manBActual
      val roundBit = (lastA << 1) === step1.manBActual || stickyBit
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the quotient into [1, 2). When A >= B, q0 is 1 and the
      // quotient lies in [1, 2). When A < B, q0 is 0, q1 is always 1,
      // and the quotient lies in (1/2, 1); drop q1 and decrement the
      // exponent by one.
      val msb = step2.resMan(fmt.mBits + 1)
      // step2.resMan is q0..q(mBits + 1). The normalized mantissa is
      // q1..q(mBits + 1) when q0 == 1, or q2..q(mBits + 1) otherwise.
      val resMan = Mux(
        msb,
        step2.resMan(fmt.mBits, 1),
        step2.resMan(fmt.mBits - 1, 0)
      )
      // Handle round/sticky bits if MSB = 1
      val roundBit = Mux(msb, step2.resMan(0), step2.roundBit)
      val stickyBit =
        Mux(msb, step2.roundBit | step2.stickyBit, step2.stickyBit)

      // The quotient exponent before normalization is expA - expB.
      val expDiff = step1.expAActual -& step1.expBActual
      // expAdj is the adjusted unbiased exponent, SInt(eBits). It is
      // allowed to wrap when the result is outside the supported range.
      val expAdj = Mux(msb, expDiff, expDiff -& 1.S)

      // Compute result sign
      val sign = step1.signA ^ step1.signB

      // handle rounding increment
      val increment = Common.roundingLogic(
        io.roundingMode,
        sign,
        roundBit,
        stickyBit,
        resMan(0)
      )
      val resManAfterPlus = Mux(increment, resMan + 1.U, resMan)
      val carryAfterPlus = resManAfterPlus(fmt.mBits + 1)

      // On carry, increment the exponent and clear the mantissa.
      val expMulAdjAfterPlus =
        Mux(
          carryAfterPlus,
          expAdj + 1.S,
          expAdj
        )
      val resManFinal =
        Mux(carryAfterPlus, 0.U, resManAfterPlus(fmt.mBits - 1, 0))
    }
  }

  val step4 = prefix("step4") {
    new {
      // Add the bias and pack the result. Within the supported domain,
      // the biased exponent lies in [1, 2 * bias] (fp32: [1, 254]).
      val resExp = step3.expMulAdjAfterPlus + fmt.bias.S

      // The result is always positive.
      io.res := fmt.compose(
        step3.sign,
        // Keep the low eBits bits of the exponent; an out-of-range
        // exponent wraps and is outside the supported domain.
        resExp.asUInt(fmt.eBits - 1, 0),
        step3.resManFinal
      )

      // Exception flags are not implemented.
      io.flags := FloatFlags.zero
    }
  }
}
