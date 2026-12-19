package fpu

import chisel3._
import chisel3.util._

/** Inputs and result of a combinational floating-point fused multiply-add.
  *
  * Computes a * b + c with a single rounding.
  *
  * @param fmt
  *   format of the operands and the result
  */
class FMulAddIO(val fmt: FloatFmt) extends Bundle {

  /** Raw bits of the first multiplicand. */
  val a = Input(UInt(fmt.width.W))

  /** Raw bits of the second multiplicand. */
  val b = Input(UInt(fmt.width.W))

  /** Raw bits of the addend. */
  val c = Input(UInt(fmt.width.W))

  /** Rounding mode input. */
  val roundingMode = Input(RoundingMode())

  /** Tininess mode input. */
  val tininessMode = Input(TininessMode())

  /** Raw bits of the result. */
  val res = Output(UInt(fmt.width.W))

  /** Exception flags. */
  val flags = Output(new FloatFlags)
}

object FMulAdd {

  /** Emit SystemVerilog for every supported format into generated/sv/<format>/.
    */
  def main(args: Array[String]): Unit = {
    Common.emit(
      Seq(
        fmt => new FMulAddV1(fmt)
      )
    )
  }
}
