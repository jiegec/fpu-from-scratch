package fpu

import circt.stage.ChiselStage
import chisel3._
import chisel3.util._
import java.io.File

/** Inputs and result of a combinational floating-point multiplier.
  *
  * @param fmt format of the operands and the result
  */
class FMulIO(val fmt: FloatFmt) extends Bundle {
  /** Raw bits of the first operand. */
  val a = Input(UInt(fmt.width.W))

  /** Raw bits of the second operand. */
  val b = Input(UInt(fmt.width.W))

  /** Rounding mode input. */
  val roundingMode = Input(RoundingMode())

  /** Raw bits of the result. */
  val res = Output(UInt(fmt.width.W))
}

object FMul {
  /** Emit SystemVerilog for every supported format into generated/sv/<format>/. */
  def main(args: Array[String]): Unit = {
    val out = "generated"
    new File(out).mkdirs()
    for (fmt <- FloatFmt.allFmts) {
      // e.g. generated/sv/fp32/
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
      ChiselStage.emitSystemVerilogFile(
        new FMulV3(fmt),
        Array("--target-dir", dir),
        Array("--disable-all-randomization")
      )
      println(s"emitted $dir")
    }
  }
}
