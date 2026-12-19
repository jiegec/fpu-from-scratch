package hardfloatemit

import chisel3._
import chisel3.util._
import _root_.circt.stage.ChiselStage

/** hardfloat MulRecFN wrapped as a raw IEEE-754 multiplier with local
  * FMulIO port names.  The raw <-> RecFN conversions are included, so this is
  * exactly an IEEE-in / IEEE-out multiplier, not just the native RecFN core.
  */
class HardfloatFMULEmitter(
    fmtName: String,
    expWidth: Int,
    sigWidth: Int,
    width: Int,
    lowPad: Int
) extends Module {
  override def desiredName = s"HardfloatFMUL_$fmtName"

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
  // hardfloat: RNE=0, minMag=1, min=2, max=3, near_maxMag=4.
  // Only RUP/RDN are swapped.
  val hfRm = Mux(
    io.roundingMode === 2.U,
    3.U(3.W),
    Mux(io.roundingMode === 3.U, 2.U(3.W), io.roundingMode)
  )

  val mul = Module(new _root_.hardfloat.MulRecFN(expWidth, sigWidth))
  mul.io.a := _root_.hardfloat.recFNFromFN(expWidth, sigWidth, coreA)
  mul.io.b := _root_.hardfloat.recFNFromFN(expWidth, sigWidth, coreB)
  mul.io.roundingMode := hfRm
  // hardfloat: 0 = before rounding, 1 = after rounding.  The local
  // TininessMode enum uses the same encoding, so pass it through.
  mul.io.detectTininess := io.tininessMode.asUInt

  val coreRes = _root_.hardfloat.fNFromRecFN(
    expWidth,
    sigWidth,
    mul.io.out
  )
  io.res :=
    (if (lowPad == 0) coreRes else Cat(coreRes, 0.U(lowPad.W)))

  // hardfloat exceptionFlags = {invalid, infinite, overflow, underflow,
  // inexact}; infinite is divide-by-zero-like and is always false for mul.
  val flags = mul.io.exceptionFlags
  io.flags_invalid := flags(4)
  io.flags_divide_by_zero := flags(3)
  io.flags_overflow := flags(2)
  io.flags_underflow := flags(1)
  io.flags_inexact := flags(0)
}

object HardfloatFMULEmit {
  val designs = Seq(
    // name, expWidth, sigWidth (including hidden bit), total width, lowPad
    ("bf16", 8, 8, 16, 0),
    ("fp16", 5, 11, 16, 0),
    ("tf32", 8, 11, 32, 13),
    ("fp32", 8, 24, 32, 0),
    ("fp64", 11, 53, 64, 0)
  )

  def emit(outRoot: os.Path): Unit = {
    for ((name, exp, sig, width, lowPad) <- designs) {
      val out = outRoot / name
      os.makeDir.all(out)
      ChiselStage.emitSystemVerilogFile(
        new HardfloatFMULEmitter(name, exp, sig, width, lowPad),
        Array("--target-dir", out.toString),
        Array("--disable-all-randomization")
      )
    }
  }
}
