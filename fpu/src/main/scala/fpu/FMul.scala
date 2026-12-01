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

class FMulV1(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))
  io.res := DontCare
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
