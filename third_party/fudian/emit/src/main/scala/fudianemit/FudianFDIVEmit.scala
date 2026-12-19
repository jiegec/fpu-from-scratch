package fudianemit

import chisel3._
import chisel3.util._
import _root_.circt.stage.ChiselStage

/** fudian FDIV with a simple valid/ready interface. */
class FudianFDIVEmitter(
    fmtName: String,
    expWidth: Int,
    precision: Int,
    width: Int,
    lowPad: Int
) extends Module {
  override def desiredName = s"FudianFDIV_$fmtName"

  val io = IO(new Bundle {
    val in_valid = Input(Bool())
    val in_ready = Output(Bool())
    val out_valid = Output(Bool())
    val out_ready = Input(Bool())
    val sqrtOp = Input(Bool())
    val kill = Input(Bool())
    val a = Input(UInt(width.W))
    val b = Input(UInt(width.W))
    val roundingMode = Input(UInt(3.W))
    val res = Output(UInt(width.W))
    val flags_invalid = Output(Bool())
    val flags_divide_by_zero = Output(Bool())
    val flags_overflow = Output(Bool())
    val flags_underflow = Output(Bool())
    val flags_inexact = Output(Bool())
  })

  val coreA = if (lowPad == 0) io.a else io.a(width - 1, lowPad)
  val coreB = if (lowPad == 0) io.b else io.b(width - 1, lowPad)

  // Local RNE=0, RTZ=1, RUP=2, RDN=3, RNA=4.
  // fudian RNE=0, RTZ=1, RDN=2, RUP=3, RMM=4.
  val fdRm = Mux(
    io.roundingMode === 2.U,
    3.U(3.W),
    Mux(io.roundingMode === 3.U, 2.U(3.W), io.roundingMode)
  )

  val fdiv = Module(new _root_.fudian.FDIV(expWidth, precision))
  fdiv.io.a := coreA
  fdiv.io.b := coreB
  fdiv.io.rm := fdRm
  fdiv.io.specialIO.isSqrt := io.sqrtOp
  fdiv.io.specialIO.in_valid := io.in_valid
  fdiv.io.specialIO.out_ready := io.out_ready
  fdiv.io.specialIO.kill := io.kill

  io.in_ready := fdiv.io.specialIO.in_ready
  io.out_valid := fdiv.io.specialIO.out_valid
  io.res :=
    (if (lowPad == 0) fdiv.io.result
     else Cat(fdiv.io.result, 0.U(lowPad.W)))

  io.flags_invalid := fdiv.io.fflags(4)
  io.flags_divide_by_zero := fdiv.io.fflags(3)
  io.flags_overflow := fdiv.io.fflags(2)
  io.flags_underflow := fdiv.io.fflags(1)
  io.flags_inexact := fdiv.io.fflags(0)
}

object FudianFDIVEmit extends App {
  val designs = Seq(
    // name, expWidth, precision, total width, low padding bits
    ("fp32", 8, 24, 32, 0),
    ("fp64", 11, 53, 64, 0)
  )

  def emit(outRoot: os.Path): Unit = {
    for ((name, exp, precision, width, lowPad) <- designs) {
      val out = outRoot / s"fudian_fdiv_$name"
      os.makeDir.all(out)
      ChiselStage.emitSystemVerilogFile(
        new FudianFDIVEmitter(name, exp, precision, width, lowPad),
        Array("--target-dir", out.toString),
        Array("--disable-all-randomization")
      )
    }
  }
  val outRoot =
    if (args.nonEmpty) os.Path(args(0), os.pwd)
    else os.pwd / "generated" / "sv" / "fdiv"
  emit(outRoot)
}
