package fpu

import circt.stage.ChiselStage
import chisel3._
import chisel3.util._
import chisel3.dontTouch
import java.io.File

class FMulIO(val fmt: FloatFmt) extends Bundle {
  val a = Input(UInt(fmt.width.W))
  val b = Input(UInt(fmt.width.W))
  val roundingMode = Input(RoundingMode())

  val res = Output(UInt(fmt.width.W))
}

/** FMul V1: only support normal numbers, round towards zero, ignore overflow
  */
class FMulV1(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  /* Decompose input */
  val (signA, expA, manA) = fmt.decompose(io.a)
  val (signB, expB, manB) = fmt.decompose(io.b)

  /* Recover actual exp */
  /* e.g. fp32: bias = 127 */
  val expAUnbiased = expA - fmt.bias.U
  val expBUnbiased = expB - fmt.bias.U

  /* Recover leading one */
  /* e.g. fp32: man += 1 << 23 */
  val manAActual = manA + (1 << fmt.mBits).U
  val manBActual = manB + (1 << fmt.mBits).U

  /* Do the actual multiplication */
  val mul = manAActual * manBActual
  val expMul = expAUnbiased + expBUnbiased

  /* Adjust exponent and mantissa */
  /* Case 1: carry == 1, e.g. 1.1 * 1.1 = 10.01, the exponent must be adjusted,
   * 10.01 becomes 1.001,
   * e.g. if mBits == 2, then manAActual = 0b110,
   * manBActual = 0b110, mul = 0b110 * 0b110 = 0b100100, expMul = 0,
   * the carry is mul & 0b100100 == 1,
   * then mulAdj = 0b10010, expMulAdj = 1 */
  /* Case 2: carry == 0, e.g. 1.1 * 1.0 = 1.1, the exponent remains */
  val carry = mul(fmt.mBits * 2 + 1)
  val mulAdj = Mux(carry, mul >> 1, mul)
  val expMulAdj = Mux(carry, expMul + 1.U, expMul)

  /* Convert back to fp */
  val resSig = signA ^ signB
  val resExp = expMulAdj + fmt.bias.U
  /* Round towards zero: simply drop lower bits and drop leading one */
  /* e.g. compute 1.1 * 1.0 and mBits = 2, then manAActual = 0b110, manBActual = 0b100,
   * then mul = 0b10000, expMul = 0, the mantissa should be (mul >> 2) & 0b11 */
  val resMan = mulAdj(fmt.mBits * 2 - 1, fmt.mBits)

  io.res := fmt.compose(resSig, resExp, resMan)
}

/** FMul V2: only support normal numbers, support four rounding modes, ignore
  * overflow.
  *
  * V2 vs V1: support all four rounding modes instead of RTZ
  */
class FMulV2(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  /* Decompose input */
  val (signA, expA, manA) = fmt.decompose(io.a)
  val (signB, expB, manB) = fmt.decompose(io.b)

  /* Recover actual exp */
  /* e.g. fp32: bias = 127 */
  val expAUnbiased = expA - fmt.bias.U
  val expBUnbiased = expB - fmt.bias.U

  /* Recover leading one */
  /* e.g. fp32: man += 1 << 23 */
  val manAActual = manA + (1 << fmt.mBits).U
  val manBActual = manB + (1 << fmt.mBits).U

  /* Do the actual multiplication */
  val mul = manAActual * manBActual
  val expMul = expAUnbiased + expBUnbiased

  /* Handle the carry into MSB, here are two cases: */
  /* Case 1: carry == 1, e.g. 1.1 * 1.1 = 10.01, the exponent must be adjusted,
   * 10.01 becomes 1.001 */
  /* Case 2: carry == 0, e.g. 1.1 * 1.0 = 1.1, the exponent remains */
  val carry = mul(fmt.mBits * 2 + 1)
  val mulAdj = Mux(carry, mul >> 1, mul)
  val expMulAdj = Mux(carry, expMul + 1.U, expMul)
  /* Drop leading one and low bits, take mid mBits bits */
  val resMan = mulAdj(fmt.mBits * 2 - 1, fmt.mBits)

  /* Compute sign */
  val resSig = signA ^ signB

  /* Compute rounding first, before we adjust exponent and mantissa again:
   * when rounding, the +1 to mantissa can make exp +1;
   * also consider the one bit which might be shifted out in adjustment above */
  val droppedBits = mulAdj(fmt.mBits - 1, 0)
  val extraLowBit = Mux(carry, mul(0), 0.U)
  val allZero =
    droppedBits === 0.U && extraLowBit === 0.U /* Are dropped bits all zero? */
  val exactHalf =
    droppedBits === (1 << (fmt.mBits - 1)).U && extraLowBit === 0.U /* Exact half i.e. 0.5 LSB? */
  val lessThanHalf =
    droppedBits(fmt.mBits - 1) === 0.U /* Less than half? */

  /* Now, compute rounding correctly */
  val plusOne = Wire(Bool())
  plusOne := DontCare
  switch(io.roundingMode) {
    is(RoundingMode.RDN) {
      /* Round down */
      when(resSig === 0.U) {
        /* Result is positive, round down means truncate */
        plusOne := false.B
      }.otherwise {
        /* Result is negative, +1 if dropped bits not zero */
        plusOne := !allZero
      }
    }
    is(RoundingMode.RUP) {
      /* Round up */
      when(resSig === 0.U) {
        /* Result is positive, +1 if dropped bits not zero */
        plusOne := !allZero
      }.otherwise {
        /* Result is negative, round up means truncate */
        plusOne := false.B
      }
    }
    is(RoundingMode.RTZ) {
      /* Round to zero, simply truncate */
      plusOne := false.B
    }
    is(RoundingMode.RNE) {
      /* Round to Nearest, ties to Even */
      /* Case 1: less than half, truncate */
      when(lessThanHalf) {
        plusOne := false.B
      }.elsewhen(exactHalf) {
        /* Case 2: exact half, ties to even */
        when(resMan(0) === 0.U) {
          /* Already even, good */
          plusOne := false.B
        }.otherwise {
          /* Odd, +1 */
          plusOne := true.B
        }
      }.otherwise {
        /* Case 3: more than half, +1 */
        plusOne := true.B
      }
    }
  }

  /* Now, add one, which might carry (e.g. 11...11 + 1 = 10...00),
   * use +& for extended width */
  val resManAfterPlus = Mux(plusOne, resMan +& 1.U, resMan)
  val carryAfterPlus = resManAfterPlus(fmt.mBits)

  /* Exponent and mantissa must be adjusted: if carryAfterPlus == 1, exp ++, man = 0 */
  val expMulAdjAfterPlus = Mux(carryAfterPlus, expMulAdj + 1.U, expMulAdj)
  val resManFinal = Mux(carryAfterPlus, 0.U, resManAfterPlus(fmt.mBits - 1, 0))

  /* Convert back */
  val resExp = expMulAdjAfterPlus + fmt.bias.U

  io.res := fmt.compose(resSig, resExp, resManFinal)
}

object FMul {
  def main(args: Array[String]): Unit = {
    val out = "generated"
    new File(out).mkdirs()
    for (fmt <- FloatFmt.allFmts) {
      var dir = s"$out/sv/${fmt.name}"
      ChiselStage.emitSystemVerilogFile(
        new FMulV1(fmt),
        Array("--target-dir", dir),
        Array("--disable-all-randomization")
      )
      ChiselStage.emitSystemVerilogFile(
        new FMulV2(fmt),
        Array("--target-dir", dir),
        Array("--disable-all-randomization")
      )
      println(s"emitted $dir")
    }
  }
}
