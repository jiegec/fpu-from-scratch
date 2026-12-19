package hardfloatemit

import chisel3._
import chisel3.util._
import _root_.circt.stage.ChiselStage

/** hardfloat DivSqrtRecFN_small, options=0/16, with raw IEEE operands. */
class HardfloatDivSqrtSmallEmitter(
    fmtName: String,
    expWidth: Int,
    sigWidth: Int,
    width: Int,
    lowPad: Int,
    options: Int,
    tag: String
) extends Module {
  override def desiredName = s"HardfloatDivSqrtSmall${tag}_$fmtName"

  val io = IO(new Bundle {
    val inReady = Output(Bool())
    val inValid = Input(Bool())
    val sqrtOp = Input(Bool())
    val a = Input(UInt(width.W))
    val b = Input(UInt(width.W))
    val roundingMode = Input(UInt(3.W))
    val detectTininess = Input(Bool())
    val outValid_div = Output(Bool())
    val outValid_sqrt = Output(Bool())
    val out = Output(UInt(width.W))
    val exceptionFlags = Output(UInt(5.W))
  })

  val coreA = if (lowPad == 0) io.a else io.a(width - 1, lowPad)
  val coreB = if (lowPad == 0) io.b else io.b(width - 1, lowPad)

  val hfRm = Mux(
    io.roundingMode === 2.U,
    3.U(3.W),
    Mux(io.roundingMode === 3.U, 2.U(3.W), io.roundingMode)
  )

  val ds = Module(new _root_.hardfloat.DivSqrtRecFN_small(expWidth, sigWidth, options))
  ds.io.a := _root_.hardfloat.recFNFromFN(expWidth, sigWidth, coreA)
  ds.io.b := _root_.hardfloat.recFNFromFN(expWidth, sigWidth, coreB)
  ds.io.sqrtOp := io.sqrtOp
  ds.io.roundingMode := hfRm
  ds.io.inValid := io.inValid
  ds.io.detectTininess := io.detectTininess.asUInt

  io.inReady := ds.io.inReady
  io.outValid_div := ds.io.outValid_div
  io.outValid_sqrt := ds.io.outValid_sqrt
  io.out := _root_.hardfloat.fNFromRecFN(expWidth, sigWidth, ds.io.out)
  io.exceptionFlags := ds.io.exceptionFlags
}

/** hardfloat DivSqrtRecF64, fixed FP64, with raw IEEE operands.
  * hardfloat's F64 divider takes the square-root argument on b, so this
  * wrapper feeds the same radicand to both a and b when sqrtOp is set.
  */
class HardfloatDivSqrtF64Emitter extends Module {
  override def desiredName = "HardfloatDivSqrtF64_fp64"

  val io = IO(new Bundle {
    val inReady = Output(Bool())
    val inValid = Input(Bool())
    val sqrtOp = Input(Bool())
    val a = Input(UInt(64.W))
    val b = Input(UInt(64.W))
    val roundingMode = Input(UInt(3.W))
    val detectTininess = Input(Bool())
    val outValid_div = Output(Bool())
    val outValid_sqrt = Output(Bool())
    val out = Output(UInt(64.W))
    val exceptionFlags = Output(UInt(5.W))
  })

  val hfRm = Mux(
    io.roundingMode === 2.U,
    3.U(3.W),
    Mux(io.roundingMode === 3.U, 2.U(3.W), io.roundingMode)
  )

  val recA = _root_.hardfloat.recFNFromFN(11, 53, io.a)
  val recB = _root_.hardfloat.recFNFromFN(11, 53, io.b)

  val ds = Module(new _root_.hardfloat.DivSqrtRecF64)
  ds.io.a := recA
  ds.io.b := Mux(io.sqrtOp, recA, recB)
  ds.io.sqrtOp := io.sqrtOp
  ds.io.roundingMode := hfRm
  ds.io.inValid := io.inValid
  ds.io.detectTininess := io.detectTininess.asUInt

  io.inReady := Mux(io.sqrtOp, ds.io.inReady_sqrt, ds.io.inReady_div)
  io.outValid_div := ds.io.outValid_div
  io.outValid_sqrt := ds.io.outValid_sqrt
  io.out := _root_.hardfloat.fNFromRecFN(11, 53, ds.io.out)
  io.exceptionFlags := ds.io.exceptionFlags
}

object HardfloatFDIVEmit extends App {
  val designs = Seq(
    ("fp32", 8, 24, 32, 0),
    ("fp64", 11, 53, 64, 0)
  )

  def emit(outRoot: os.Path): Unit = {
    for ((name, exp, sig, width, lowPad) <- designs) {
      for ((options, tag) <- Seq((0, "1"), (_root_.hardfloat.consts.divSqrtOpt_twoBitsPerCycle, "2"))) {
        val out = outRoot / s"hardfloat_small_${tag}_$name"
        os.makeDir.all(out)
        ChiselStage.emitSystemVerilogFile(
          new HardfloatDivSqrtSmallEmitter(name, exp, sig, width, lowPad, options, tag),
          Array("--target-dir", out.toString),
          Array("--disable-all-randomization")
        )
      }
    }
    val outF64 = outRoot / "hardfloat_f64_fp64"
    os.makeDir.all(outF64)
    ChiselStage.emitSystemVerilogFile(
      new HardfloatDivSqrtF64Emitter,
      Array("--target-dir", outF64.toString),
      Array("--disable-all-randomization")
    )
  }
  val outRoot =
    if (args.nonEmpty) os.Path(args(0), os.pwd)
    else os.pwd / "generated" / "sv" / "fdiv"
  emit(outRoot)
}
