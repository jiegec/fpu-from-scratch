package fpu

import circt.stage.ChiselStage
import chisel3._
import chisel3.util._
import java.io.File

/** Inputs and result of a combinational floating-point adder.
  *
  * @param fmt
  *   format of the operands and the result
  */
class FAddIO(val fmt: FloatFmt) extends Bundle {

  /** Raw bits of the first operand. */
  val a = Input(UInt(fmt.width.W))

  /** Raw bits of the second operand. */
  val b = Input(UInt(fmt.width.W))

  /** Rounding mode input. */
  val roundingMode = Input(RoundingMode())

  /** Tininess mode input. */
  val tininessMode = Input(TininessMode())

  /** Raw bits of the result. */
  val res = Output(UInt(fmt.width.W))

  /** Exception flags. */
  val flags = Output(new FloatFlags)
}

object FAdd {
  /** Emit SystemVerilog for every supported format into generated/sv/<format>/.
    */
  def main(args: Array[String]): Unit = {
    val out = "generated"
    new File(out).mkdirs()
    val versions: Seq[FloatFmt => RawModule] = Seq(
      fmt => new FAddV1(fmt),
      fmt => new FAddV2(fmt),
      fmt => new FAddV3(fmt),
      fmt => new FAddV4(fmt),
      fmt => new FAddV5(fmt),
      fmt => new FAddV6(fmt),
      fmt => new FAddV7(fmt),
      fmt => new FAddV8(fmt),
      fmt => new FAddV9(fmt),
      fmt => new FAddV10(fmt),
      fmt => new FAddV11(fmt),
    )
    for (fmt <- FloatFmt.allFmts) {
      // e.g. generated/sv/fp32/
      val dir = s"$out/sv/${fmt.name}"
      for (gen <- versions) {
        ChiselStage.emitSystemVerilogFile(
          gen(fmt),
          Array("--target-dir", dir),
          Array("--disable-all-randomization")
        )
      }
      println(s"emitted $dir")
    }
  }
}
