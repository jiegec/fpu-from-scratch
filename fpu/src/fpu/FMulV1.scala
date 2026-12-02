package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMul V1: only support normal numbers, round towards zero, ignore overflow
  */
class FMulV1(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Decompose input
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Recover actual exp
      // e.g. fp32: bias = 127
      // range: [1 - bias, bias] for normal
      val expAUnbiased = expA.asSInt - fmt.bias.S
      val expBUnbiased = expB.asSInt - fmt.bias.S

      // Recover leading one
      // e.g. fp32: man += 1 << 23
      // width: mBits + 1, with leading one
      val manAActual = manA + (1 << fmt.mBits).U
      val manBActual = manB + (1 << fmt.mBits).U

      // Compute sign
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Do the actual multiplication
      // width: 2 * mBits + 2
      val mul = step1.manAActual * step1.manBActual
      // range: [2 - 2 * bias, 2 * bias]
      val expMul = step1.expAUnbiased +& step1.expBUnbiased
    }
  }

  val step3 = prefix("step3") {
    new {
      // Adjust exponent and mantissa
      // Case 1: carry == 1, e.g. 1.1 * 1.1 = 10.01, the exponent must be adjusted,
      // 10.01 becomes 1.001, it's save to do so due to rounding towards zero,
      // e.g. if mBits == 2, then manAActual = 0b110,
      // manBActual = 0b110, mul = 0b110 * 0b110 = 0b100100, expMul = 0,
      // the carry is mul & 0b100000 != 0,
      // then mulAdj = 0b10010, expMulAdj = 1
      // Case 2: carry == 0, e.g. 1.1 * 1.0 = 1.1, the exponent remains
      val carry = step2.mul(fmt.mBits * 2 + 1)
      // width: 2 * mBits + 1, including the leading one
      val mulAdj = Mux(
        carry,
        step2.mul(fmt.mBits * 2 + 1, 1),
        step2.mul(fmt.mBits * 2, 0)
      )
      // range: [2 - 2 * bias, 2 * bias + 1]
      // ignore underflow/overflow for now
      val expMulAdj = Mux(carry, step2.expMul + 1.S, step2.expMul)

      // Round towards zero: simply drop lower bits and drop leading one
      // e.g. compute 1.1 * 1.0 and mBits = 2, then manAActual = 0b110, manBActual = 0b100,
      // then mul = 0b11000, expMul = 0, the mantissa should be (mul >> 2) & 0b11
      // width: mBits, without the leading one
      val resMan = mulAdj(fmt.mBits * 2 - 1, fmt.mBits)
    }
  }

  val step4 = prefix("step4") {
    new {
      // Convert back
      // range: [2 - bias, 3 * bias + 1]
      // ignore underflow/overflow for v1
      val resExp = step3.expMulAdj + fmt.bias.S

      io.res := fmt.compose(
        step1.resSign,
        resExp.asUInt(fmt.eBits - 1, 0),
        step3.resMan
      )
    }
  }
}
