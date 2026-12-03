package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMul V1: normal operands and normal results only.
  *
  * Implements round-toward-zero (RTZ); the `roundingMode` input is ignored.
  * Overflow is not detected or saturated.
  */
class FMulV1(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Split the operands into sign, exponent, and mantissa.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Convert the biased exponent field to an unbiased exponent.
      // For normal values this is in [1 - bias, bias].
      val expAUnbiased = expA.asSInt - fmt.bias.S
      val expBUnbiased = expB.asSInt - fmt.bias.S

      // Restore the implicit leading one.  The result is mBits + 1 bits wide.
      val manAActual = manA + (1 << fmt.mBits).U
      val manBActual = manB + (1 << fmt.mBits).U

      // Result sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Multiply the (mBits + 1)-bit mantissas.  The product is 2 * mBits + 2
      // bits wide.
      val mul = step1.manAActual * step1.manBActual
      // Add the unbiased exponents.  +& preserves the carry.
      // range: [2 - 2 * bias, 2 * bias]
      val expMul = step1.expAUnbiased +& step1.expBUnbiased
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the product into [1, 2).
      //
      // If the product is in [2, 4), the carry bit is set: shift right by one
      // (dropping the low bit is exact for RTZ) and increment the exponent.
      //
      // Example with mBits = 2: 1.1b * 1.1b = 10.01b.
      // mul = 0b110 * 0b110 = 0b100100, carry = mul[5] = 1,
      // mulAdj = mul[5:1] = 0b10010, expMulAdj = expMul + 1.
      val carry = step2.mul(fmt.mBits * 2 + 1)
      // Keep the leading one and the mBits result bits (2 * mBits + 1 bits).
      val mulAdj = Mux(
        carry,
        step2.mul(fmt.mBits * 2 + 1, 1),
        step2.mul(fmt.mBits * 2, 0)
      )
      // The exponent before normalization is in [2 - 2 * bias, 2 * bias];
      // the carry adds one.  Underflow/overflow are ignored.
      val expMulAdj = Mux(carry, step2.expMul + 1.S, step2.expMul)

      // Round toward zero: drop the leading one and all bits below the result
      // mantissa.
      //
      // Example with mBits = 2: 1.1b * 1.0b = 1.1b.
      // mul = 0b11000, so resMan = mulAdj[3:2] = 0b10.
      val resMan = mulAdj(fmt.mBits * 2 - 1, fmt.mBits)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Add the bias and pack the result.  For a normal result the biased
      // exponent is in [1, 2 * bias]; out-of-range results are not handled.
      val resExp = step3.expMulAdj + fmt.bias.S

      io.res := fmt.compose(
        step1.resSign,
        // Keep only the eBits exponent field; ignore out-of-range values.
        resExp.asUInt(fmt.eBits - 1, 0),
        step3.resMan
      )
    }
  }
}
