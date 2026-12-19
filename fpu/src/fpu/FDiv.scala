package fpu

import circt.stage.ChiselStage
import chisel3._
import chisel3.util._
import java.io.File

/** Inputs and result of a combinational floating-point divider.
  *
  * @param fmt
  *   format of the operands and the result
  */
class FDivIO(val fmt: FloatFmt) extends Bundle {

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

class FDivMultiCycleReq(val fmt: FloatFmt) extends Bundle {

  /** Raw bits of the first operand. */
  val a = Input(UInt(fmt.width.W))

  /** Raw bits of the second operand. */
  val b = Input(UInt(fmt.width.W))

  /** Rounding mode input. */
  val roundingMode = Input(RoundingMode())

  /** Tininess mode input. */
  val tininessMode = Input(TininessMode())
}

class FDivMultiCycleResp(val fmt: FloatFmt) extends Bundle {

  /** Raw bits of the result. */
  val res = Output(UInt(fmt.width.W))

  /** Exception flags. */
  val flags = Output(new FloatFlags)
}

/** Inputs and result of a multi-cycle floating-point divider.
  *
  * @param fmt
  *   format of the operands and the result
  */
class FDivMultiCycleIO(val fmt: FloatFmt) extends Bundle {
  val input = Flipped(Decoupled(new FDivMultiCycleReq(fmt)))
  val output = Valid(new FDivMultiCycleResp(fmt))
}

object FDiv {

  /** Emit SystemVerilog for every supported format into generated/sv/<format>/.
    */
  def main(args: Array[String]): Unit = {
    val out = "generated"
    new File(out).mkdirs()
    val versions: Seq[FloatFmt => RawModule] = Seq(
      fmt => new FDivV1(fmt),
      fmt => new FDivV2(fmt),
      fmt => new FDivV3(fmt),
      fmt => new FDivV4(fmt),
      fmt => new FDivV5(fmt),
      fmt => new FDivV6(fmt),
      fmt => new FDivV7(fmt),
      fmt => new FDivV8(fmt)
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
