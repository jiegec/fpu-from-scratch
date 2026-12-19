package fudianemit

import chisel3._
import chisel3.util._
import _root_.circt.stage.ChiselStage

/** fudian FMUL with the local FMulIO port names.
  *
  * fudian has no tininess-mode input (it always detects tininess after
  * rounding), so io_tininessMode is accepted but ignored.
  */
class FudianFMULEmitter(
    fmtName: String,
    expWidth: Int,
    precision: Int,
    width: Int,
    lowPad: Int
) extends Module {
  override def desiredName = s"FudianFMUL_$fmtName"

  val io = IO(new Bundle {
    val a = Input(UInt(width.W))
    val b = Input(UInt(width.W))
    val roundingMode = Input(UInt(3.W))
    val tininessMode = Input(Bool())
    val res = Output(UInt(width.W))
    val flags_invalid = Output(Bool())
    val flags_divide_by_zero = Output(Bool())
    val flags_overflow = Output(Bool())
    val flags_underflow = Output(Bool())
    val flags_inexact = Output(Bool())
  })

  val coreA = if (lowPad == 0) io.a else io.a(width - 1, lowPad)
  val coreB = if (lowPad == 0) io.b else io.b(width - 1, lowPad)

  // Local FMulIO: RNE=0, RTZ=1, RUP=2, RDN=3, RNA=4.
  // fudian: RNE=0, RTZ=1, RDN=2, RUP=3, RMM=4.  Only RUP/RDN are swapped.
  val fdRm = Mux(
    io.roundingMode === 2.U,
    3.U(3.W),
    Mux(io.roundingMode === 3.U, 2.U(3.W), io.roundingMode)
  )

  val fmul = Module(new _root_.fudian.FMUL(expWidth, precision))
  fmul.io.a := coreA
  fmul.io.b := coreB
  fmul.io.rm := fdRm

  io.res :=
    (if (lowPad == 0) fmul.io.result
     else Cat(fmul.io.result, 0.U(lowPad.W)))
  // fudian fflags = {invalid, div0, overflow, underflow, inexact}
  io.flags_invalid := fmul.io.fflags(4)
  io.flags_divide_by_zero := fmul.io.fflags(3)
  io.flags_overflow := fmul.io.fflags(2)
  io.flags_underflow := fmul.io.fflags(1)
  io.flags_inexact := fmul.io.fflags(0)
  dontTouch(io.tininessMode)
}

object FudianFMULEmit {
  val designs = Seq(
    // name, expWidth, precision, total width, low padding bits
    ("bf16", 8, 8, 16, 0),
    ("fp16", 5, 11, 16, 0),
    ("tf32", 8, 11, 32, 13),
    ("fp32", 8, 24, 32, 0),
    ("fp64", 11, 53, 64, 0)
  )

  def emit(outRoot: os.Path): Unit = {
    for ((name, exp, precision, width, lowPad) <- designs) {
      val out = outRoot / name
      os.makeDir.all(out)
      ChiselStage.emitSystemVerilogFile(
        new FudianFMULEmitter(name, exp, precision, width, lowPad),
        Array("--target-dir", out.toString),
        Array("--disable-all-randomization")
      )
    }
  }
}
