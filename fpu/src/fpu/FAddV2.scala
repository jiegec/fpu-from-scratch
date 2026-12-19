package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FAdd V2: positive normal operands and normal results only, with five
  * rounding modes.
  *
  * Compared with V1, V2 keeps two rounding bits for every discarded part:
  * `roundBit` is the first discarded bit (half an LSB), and `stickyBit` is the
  * OR of all lower discarded bits. This is enough for RNE, RUP, RDN, and RNA in
  * addition to RTZ. Overflow is not handled.
  */
class FAddV2(val fmt: FloatFmt) extends RawModule {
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
      // manYAfterShift is mBits+1 bits wide.  The shifted-out part of Y
      // contributes roundBit (the first discarded bit) and stickyBit (the OR
      // of all lower discarded bits).
      val manYAfterShift = step1.manYActual >> rightShift

      // roundBit is Y's first discarded bit, at position rightShift-1.
      val roundBit = WireInit(false.B)
      for (i <- 0 until (fmt.mBits + 1)) {
        when(rightShift === (i + 1).U) {
          roundBit := step1.manYActual(i)
        }
      }

      // stickyBit is the OR of all Y bits below the round bit.
      val stickyBit = (Seq
        .tabulate(fmt.mBits + 1) { i =>
          Mux(rightShift > (i + 1).U, step1.manYActual(i), false.B)
        })
        .reduce(_ || _)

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
      // When carry == 1, sum[0] is the first discarded bit after the
      // addition; otherwise the first discarded bit comes from Y's alignment.
      val roundBit = Mux(carry, step2.sum(0), step2.roundBit)
      // When carry == 1, Y's old round bit is below sum[0], so it becomes
      // sticky.
      val stickyBit =
        Mux(carry, step2.stickyBit | step2.roundBit, step2.stickyBit)
      // Decide whether to increment the truncated mantissa.  The increment is
      // one bit and may carry out of the mantissa.
      val increment = Common.roundingLogic(
        io.roundingMode,
        step1.signA,
        roundBit,
        stickyBit,
        resMan(0)
      )
      // resManAfterPlus: mBits+1.
      val resManAfterPlus = resMan +& increment

      // On mantissa carry, clear the mantissa and increment the exponent.
      // resManFinal: mBits.
      val carryAfterPlus = resManAfterPlus(fmt.mBits)
      val resManFinal =
        Mux(carryAfterPlus, 0.U(fmt.mBits.W), resManAfterPlus(fmt.mBits - 1, 0))

      // expAdj is the adjusted unbiased exponent, SInt(eBits).
      // Underflow/overflow are ignored.
      val expAdj =
        Mux(carry || carryAfterPlus, step1.expXActual + 1.S, step1.expXActual)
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
        step3.resManFinal
      )

      // Exception flags are not implemented.
      io.flags := FloatFlags.zero
    }
  }
}
