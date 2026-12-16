package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FDiv V1: positive normal operands and normal results only.
  *
  * Implements round-toward-zero (RTZ); the `roundingMode` input is ignored.
  * Overflow is not handled.
  */
class FDivV1(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FAddIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Split the operands into sign, exponent, and mantissa.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Convert the biased exponent field to an unbiased exponent.
      // expAActual/expBActual are SInt(eBits), ranging over [eMin, eMax] =
      // [1 - bias, bias] for normal inputs.  For fp32: 8 bits, [-126, 127].
      val expAActual = expA.asSInt - fmt.bias.S
      val expBActual = expB.asSInt - fmt.bias.S

      // Restore the implicit leading one.  manAActual and manBActual are
      // mBits+1 bits wide and lie in [2^mBits, 2^(mBits+1)).
      val manAActual = manA + (1 << fmt.mBits).U
      val manBActual = manB + (1 << fmt.mBits).U
    }
  }

  val step2 = prefix("step2") {
    new {
      // Divide mBits + 1 bits A by mBits + 1 bits B
      // We left shift B by one, so A is smaller than B in all iterations.
      val manBPadded = step1.manBActual << 1
      // Loop mBits + 2 times, every iteration generates a new result
      // Why mBits + 2 times? due to MSB can be zero when A < B, an extra bit may be required, but only one bit.
      // In every iteration: check if the current A << 1 is larger than or equal to B; If so, the
      // correspondent bit in divisor is 1, and the next A is A << 1 - B;
      // Otherwise, the correspondent bi in divisor is 0, and the next A is A << 1.
      val manAIter = Wire(Vec(fmt.mBits + 2, UInt((fmt.mBits + 1).W)))
      val resIter = Wire(Vec(fmt.mBits + 2, Bool()))
      // The input of the first iteration is the vanilla A.
      manAIter(0) := step1.manAActual
      for (i <- 0 until fmt.mBits + 2) {
        when((manAIter(i) << 1) >= step1.manBActual) {
          // Case 1: (A << 1) >= B, then res bit is 1, subtract B
          resIter(i) := true.B
          if (i < fmt.mBits + 1) {
            manAIter(i + 1) := (manAIter(i) << 1) - step1.manBActual
          }
        }.otherwise {
          // Case 2: (A << 1) < B, then res bit is 0, left shift A by 1.
          resIter(i) := false.B
          if (i < fmt.mBits + 1) {
            manAIter(i + 1) := manAIter(i) << 1
          }
        }
      }

      // The result is the concatenation of each bit generated in each iteration.
      // width: mBits+2 bits.
      val resMan = Cat(resIter)
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the result into [1, 2). If A < B, the result can be within (1/2, 1) range.
      // So, we might need to left shift by one.

      val msb = step2.resMan(fmt.mBits + 1)
      // resMan stores the mBits mantissa bits below the leading one.  It is
      // resMan[mBits:1] when msb == 1 and sum[mBits-1:0] otherwise.
      val resMan = Mux(
        msb,
        step2.resMan(fmt.mBits, 1),
        step2.resMan(fmt.mBits - 1, 0)
      )
      // The exponent of the dividend is expA - expB.
      val expDiff = step1.expAActual -& step1.expBActual
      // expAdj is the adjusted unbiased exponent, SInt(eBits).
      // Underflow/overflow are ignored.
      val expAdj = Mux(msb, expDiff, expDiff -& 1.S)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Add the bias and pack the result.  For a normal result, the biased
      // exponent is in [1, 2*bias] (fp32: [1, 254]).
      val resExp = step3.expAdj + fmt.bias.S

      // Always positive.
      val resSign = false.B
      io.res := fmt.compose(
        resSign,
        // Keep the low eBits bits as the exponent field.  Overflow is not
        // handled here.
        resExp.asUInt(fmt.eBits - 1, 0),
        step3.resMan
      )

      // Exception flags are not implemented.
      io.flags := FloatFlags.zero
    }
  }
}
