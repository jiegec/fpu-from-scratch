package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FAdd V1: positive normal operands and normal results only.
  *
  * Implements round-toward-zero (RTZ); the `roundingMode` input is ignored.
  * Overflow is not handled.
  */
class FAddV1(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FAddIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Split the operands into sign, exponent, and mantissa.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Sort A and B by exponent: the larger exponent becomes X and the
      // smaller becomes Y (A becomes X on ties), so expX >= expY.
      // signX/signY are 1 bit, expX/expY are eBits, and manX/manY are mBits.
      val signX = Wire(UInt(1.W))
      val expX = Wire(UInt(fmt.eBits.W))
      val manX = Wire(UInt(fmt.mBits.W))
      val signY = Wire(UInt(1.W))
      val expY = Wire(UInt(fmt.eBits.W))
      val manY = Wire(UInt(fmt.mBits.W))
      when(expA < expB) {
        // B has the larger exponent field.
        signX := signB
        expX := expB
        manX := manB
        signY := signA
        expY := expA
        manY := manA
      }.otherwise {
        // A has the larger or equal exponent field.
        signX := signA
        expX := expA
        manX := manA
        signY := signB
        expY := expB
        manY := manB
      }

      // Convert the biased exponent field to an unbiased exponent.
      // expXActual/expYActual are SInt(eBits), ranging over [eMin, eMax] =
      // [1 - bias, bias] for normal inputs.  For fp32: 8 bits, [-126, 127].
      val expXActual = expX.asSInt - fmt.bias.S
      val expYActual = expY.asSInt - fmt.bias.S

      // Restore the implicit leading one.  manXActual and manYActual are
      // mBits+1 bits wide and lie in [2^mBits, 2^(mBits+1)).
      val manXActual = manX + (BigInt(1) << fmt.mBits).U
      val manYActual = manY + (BigInt(1) << fmt.mBits).U
    }
  }

  val step2 = prefix("step2") {
    new {
      // Align Y to X by right-shifting it by expXActual - expYActual.
      // rightShift: UInt(eBits).
      val rightShift = (step1.expXActual - step1.expYActual).asUInt
      // manYAfterShift is mBits+1 bits wide.  V1 is RTZ, so the bits shifted
      // out of Y are simply discarded.
      val manYAfterShift = step1.manYActual >> rightShift
      // Add the aligned mantissas.  +& preserves the carry bit, so sum is
      // mBits+2 bits wide.
      val sum = step1.manXActual +& manYAfterShift
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the sum into [1, 2).  carry = sum[mBits+1] is set when the
      // sum is in [2, 4).
      //
      // Example with mBits = 2: 1.10b + 1.10b = 11.00b.
      // sum = 0b110 + 0b110 = 0b1100, carry = sum[3] = 1,
      // resMan = sum[2:1] = 0b10, expAdj = expXActual + 1.
      val carry = step2.sum(fmt.mBits + 1)
      // resMan stores the mBits mantissa bits below the leading one.  It is
      // sum[mBits:1] when carry == 1 and sum[mBits-1:0] otherwise.
      val resMan = Mux(
        carry,
        step2.sum(fmt.mBits, 1),
        step2.sum(fmt.mBits - 1, 0)
      )
      // expAdj is the adjusted unbiased exponent, SInt(eBits).
      // Underflow/overflow are ignored.
      val expAdj = Mux(carry, step1.expXActual + 1.S, step1.expXActual)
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
