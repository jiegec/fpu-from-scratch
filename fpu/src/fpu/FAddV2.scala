package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FAdd V2: positive normal operands only, with five rounding modes.
  *
  * Compared with V1, V2 adds round/sticky (RS) bits and supports RNE, RUP, RDN,
  * and RNA in addition to RTZ. Overflow is ignored.
  */
class FAddV2(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FAddIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Split the operands into sign, exponent, and mantissa.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Sort A and B by exponent: the larger becomes X, the smaller becomes Y.
      // so expX >= expY.
      val signX = Wire(UInt(1.W))
      val expX = Wire(UInt(fmt.eBits.W))
      val manX = Wire(UInt(fmt.mBits.W))
      val signY = Wire(UInt(1.W))
      val expY = Wire(UInt(fmt.eBits.W))
      val manY = Wire(UInt(fmt.mBits.W))
      when(expA < expB) {
        // B is the larger one
        signX := signB
        expX := expB
        manX := manB
        signY := signA
        expY := expA
        manY := manA
      }.otherwise {
        // A is the larger one
        signX := signA
        expX := expA
        manX := manA
        signY := signB
        expY := expB
        manY := manB
      }

      // Convert the biased exponent field to an unbiased exponent.
      // expXActual/expYActual: SInt(eBits), range [eMin, eMax] =
      // [1 - bias, bias] for normal inputs.  For fp32: 8 bits, [-126, 127].
      val expXActual = expX.asSInt - fmt.bias.S
      val expYActual = expY.asSInt - fmt.bias.S

      // Restore the implicit leading one.  manXActual is mBits + 1 bits and
      // lies in [2^mBits, 2^(mBits + 1)).
      val manXActual = manX + (1 << fmt.mBits).U
      val manYActual = manY + (1 << fmt.mBits).U
    }
  }

  val step2 = prefix("step2") {
    new {
      // Align Y to match the exponent X: right shift Y by expXActual - expYActual
      val rightShift = (step1.expXActual - step1.expYActual).asUInt
      // Compute the mantissa part: the low bits of manYActual are dropped and contribute to roundBit and stickyBit.
      val manYAfterShift = step1.manYActual >> rightShift

      // round = step1.manYActual (rightShift - 1).
      val roundBit = WireInit(false.B)
      for (i <- 0 until (fmt.mBits + 1)) {
        when(rightShift === (i + 1).U) {
          roundBit := step1.manYActual(i)
        }
      }

      // stickyBit = all manYActual bits below (index < rightShift - 1)
      val stickyBit = (Seq
        .tabulate(fmt.mBits + 1) { i =>
          Mux(rightShift > (i + 1).U, step1.manYActual(i), false.B)
        })
        .reduce(_ || _)

      // Sum up the mantissa after shift.
      // Use +& to handle potential carry.
      // width: mBits + 2 bits
      val sum = step1.manXActual +& manYAfterShift
    }
  }

  val step3 = prefix("step3") {
    new {
      // Normalize the sum into [1, 2).
      //
      // If the sum is in [2, 4), the carry bit is set: shift right by one
      // (dropping the low bit is okay for RTZ) and increment the exponent.
      //
      // Example with mBits = 2: 1.10b + 1.10b = 11.00b.
      // sum = 0b110 + 0b110 = 0b1100, carry = sum[3] = 1,
      // resMan = sum[2:1] = 0b10, expAdj = expXActual + 1.
      val carry = step2.sum(fmt.mBits + 1)
      // resMan: mBits bits, without the leading one.  It is
      // sum[mBits : 1] when carry == 1 and sum[mBits - 1 : 0] otherwise.
      val resManRaw = Mux(
        carry,
        step2.sum(fmt.mBits, 1),
        step2.sum(fmt.mBits - 1, 0)
      )
      // When carry == 1, sum[0] is the discarded bit after the addition.
      // Otherwise the discarded bits are the ones shifted out of Y.
      val roundBit = Mux(carry, step2.sum(0), step2.roundBit)
      // When carry == 1 the old aligned round bit is itself below sum[0].
      val stickyBit =
        Mux(carry, step2.stickyBit | step2.roundBit, step2.stickyBit)
      val increment = FMul.roundingLogic(
        io.roundingMode,
        step1.signA,
        roundBit,
        stickyBit,
        resManRaw(0)
      )
      val resManPlus = resManRaw +& increment

      // Rounding may carry out of the mantissa and increment the exponent.
      // Note that carry and roundCarry cannot happen at the same time.
      val roundCarry = resManPlus(fmt.mBits)
      val resMan =
        Mux(roundCarry, 0.U(fmt.mBits.W), resManPlus(fmt.mBits - 1, 0))

      // expAdj: eBits signed bits.
      // Underflow/overflow are ignored.
      val expAdj =
        Mux(carry || roundCarry, step1.expXActual + 1.S, step1.expXActual)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Add the bias and pack the result.  resExp is eBits + 1 signed bits;
      // for a normal result the biased exponent is in [1, 2*bias]
      // (fp32: [1, 254]).
      val resExp = step3.expAdj + fmt.bias.S

      // Always positive.
      val resSign = false.B
      io.res := fmt.compose(
        resSign,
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
