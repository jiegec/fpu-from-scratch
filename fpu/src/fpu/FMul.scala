package fpu

import circt.stage.ChiselStage
import chisel3._
import chisel3.util._
import java.io.File

class FMulIO(val fmt: FloatFmt) extends Bundle {
  val a = Input(UInt(fmt.width.W))
  val b = Input(UInt(fmt.width.W))
  val roundingMode = Input(RoundingMode())

  val res = Output(UInt(fmt.width.W))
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
      ChiselStage.emitSystemVerilogFile(
        new FMulV3(fmt),
        Array("--target-dir", dir),
        Array("--disable-all-randomization")
      )
      println(s"emitted $dir")
    }
  }
}
