package fpu

import circt.stage.ChiselStage
import chisel3._
import chisel3.util._
import java.io.File

/** Inputs and result of a combinational floating-point multiplier.
  *
  * @param fmt
  *   format of the operands and the result
  */
class FMulIO(val fmt: FloatFmt) extends Bundle {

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

object FMul {

  /** Decide whether to add one to the truncated mantissa.
    *
    * `roundBit` is the first discarded bit (1/2 LSB), `stickyBit` is the OR of
    * the remaining discarded bits, and `lsb` is the LSB of the truncated
    * mantissa. RNE uses all three; RNA ignores `lsb` and rounds a tie away from
    * zero; the directed modes only need sign, round, and sticky.
    */
  def roundingLogic(
      roundingMode: RoundingMode.Type,
      sign: UInt,
      roundBit: Bool,
      stickyBit: Bool,
      lsb: Bool
  ): Bool = {
    assert(sign.getWidth == 1)
    // Categorize the dropped remainder once for all rounding modes.
    // Discarded bits are non-zero.
    val nonZero = roundBit || stickyBit
    // Exactly 1/2 LSB.
    val exactHalf = roundBit && !stickyBit
    // Below 1/2 LSB.
    val lessThanHalf = !roundBit

    val increment = Wire(Bool())
    when(roundingMode === RoundingMode.RDN) {
      // Toward negative infinity.
      when(sign(0)) {
        // Negative result: increment if any dropped bit is set.
        increment := nonZero
      }.otherwise {
        // Positive result: truncate.
        increment := false.B
      }
    }.elsewhen(roundingMode === RoundingMode.RUP) {
      // Toward positive infinity.
      when(sign(0)) {
        // Negative result: truncate.
        increment := false.B
      }.otherwise {
        // Positive result: increment if any dropped bit is set.
        increment := nonZero
      }
    }.elsewhen(roundingMode === RoundingMode.RTZ) {
      // Toward zero: always truncate.
      increment := false.B
    }.elsewhen(roundingMode === RoundingMode.RNA) {
      // Round to nearest, ties away from zero.
      when(lessThanHalf) {
        // Below half: truncate.
        increment := false.B
      }.otherwise {
        // Exact half or above: increment.
        increment := true.B
      }
    }.otherwise {
      // Round to nearest, ties to even.
      when(lessThanHalf) {
        // Below half: truncate.
        increment := false.B
      }.elsewhen(exactHalf) {
        // Exactly half: increment only when the kept LSB is odd.
        increment := lsb
      }.otherwise {
        // Above half: increment.
        increment := true.B
      }
    }
    increment
  }

  /** Emit SystemVerilog for every supported format into generated/sv/<format>/.
    */
  def main(args: Array[String]): Unit = {
    val out = "generated"
    new File(out).mkdirs()
    val versions: Seq[FloatFmt => RawModule] = Seq(
      fmt => new FMulV1(fmt),
      fmt => new FMulV2(fmt),
      fmt => new FMulV3(fmt),
      fmt => new FMulV4(fmt),
      fmt => new FMulV5(fmt),
      fmt => new FMulV6(fmt)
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
