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
      // expAActual/expBActual: SInt(eBits), range [eMin, eMax] =
      // [1 - bias, bias] for normal inputs.  For fp32: 8 bits, [-126, 127].
      val expAActual = expA.asSInt - fmt.bias.S
      val expBActual = expB.asSInt - fmt.bias.S

      // Restore the implicit leading one.  manAActual is mBits + 1 bits and
      // lies in [2^mBits, 2^(mBits + 1)).
      val manAActual = manA + (BigInt(1) << fmt.mBits).U
      val manBActual = manB + (BigInt(1) << fmt.mBits).U

      // Result sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Multiply the mantissas (including the hidden one).  mul is 2*mBits + 2
      // bits wide and lies in [2^(2*mBits), 2^(2*mBits + 2)).
      val mul = step1.manAActual * step1.manBActual
      // Add the unbiased exponents.  +& preserves the carry.
      // expMul: eBits + 1 signed bits; normal inputs use
      // [2*eMin, 2*eMax] (fp32: 9 bits, [-252, 254]).
      val expMul = Wire(SInt((fmt.eBits + 1).W))
      expMul := step1.expAActual +& step1.expBActual
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the product into [1, 2).
      //
      // If the product is in [2, 4), the carry bit is set: shift right by one
      // (dropping the low bit is okay for RTZ) and increment the exponent.
      //
      // Example with mBits = 2: 1.10b * 1.10b = 10.01b.
      // mul = 0b110 * 0b110 = 0b100100, carry = mul[5] = 1,
      // mulAdj = mul[5:1] = 0b10010, expMulAdj = expMul + 1.
      val carry = step2.mul(fmt.mBits * 2 + 1)
      // mulAdj: 2*mBits + 1 bits, including the leading one.  It is
      // mul[2*mBits + 1 : 1] when carry == 1 and mul[2*mBits : 0] otherwise.
      val mulAdj = Mux(
        carry,
        step2.mul(fmt.mBits * 2 + 1, 1),
        step2.mul(fmt.mBits * 2, 0)
      )
      // expMulAdj: eBits + 1 signed bits; range [2*eMin, 2*eMax + 1]
      // = [2 - 2*bias, 2*bias + 1] (fp32: [-252, 255]).
      // Underflow/overflow are ignored.
      val expMulAdj = Mux(carry, step2.expMul + 1.S, step2.expMul)

      // RTZ: drop the leading one and all bits below the result mantissa.
      // resMan is mBits, mulAdj[2*mBits - 1 : mBits].
      //
      // Example with mBits = 2: 1.10b * 1.00b = 1.10b.
      // mul = 0b11000, so resMan = mulAdj[3:2] = 0b10.
      val resMan = mulAdj(fmt.mBits * 2 - 1, fmt.mBits)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Add the bias and pack the result.  resExp is eBits + 1 signed bits;
      // for a normal result the biased exponent is in [1, 2*bias]
      // (fp32: [1, 254]).
      val resExp = step3.expMulAdj + fmt.bias.S

      io.res := fmt.compose(
        step1.resSign,
        // Keep the low eBits bits as the exponent field; results outside the
        // normal range are not handled here.
        resExp.asUInt(fmt.eBits - 1, 0),
        step3.resMan
      )

      // Not implemented.
      io.flags := FloatFlags.zero
    }
  }
}
