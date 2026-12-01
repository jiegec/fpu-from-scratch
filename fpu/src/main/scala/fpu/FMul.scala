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
   * 10.01 becomes 1.001 */
  /* Case 2: carry == 0, e.g. 1.1 * 1.0 = 1.1, the exponent remains */
  val carry = mul(fmt.mBits * 2 + 1)
  val mulAdj = Mux(carry, mul >> 1, mul)
  val expMulAdj = Mux(carry, expMul + 1.U, expMul)

  /* Convert back, drop leading one */
  val resSig = signA ^ signB
  val resExp = expMulAdj + fmt.bias.U
  val resMan = mulAdj(fmt.mBits * 2 - 1, fmt.mBits)

  io.res := fmt.compose(resSig, resExp, resMan)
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
      println(s"emitted $dir")
    }
  }
}
