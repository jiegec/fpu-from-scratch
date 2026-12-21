package fpu

import chisel3._
import chisel3.util._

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

object FDivMultiCycle {

  /** Emit the multi-cycle divider for every supported format.
    */
  def main(args: Array[String]): Unit = {
    Common.emit(
      Seq(
        fmt => new FDivMultiCycleV1(fmt),
        fmt => new FDivMultiCycleV2(fmt),
        fmt => new FDivMultiCycleV3(fmt),
        fmt => new FDivMultiCycleV4(fmt),
        fmt => new FDivMultiCycleV5(fmt),
        fmt => new FDivMultiCycleV6(fmt),
        fmt => new FDivMultiCycleV7(fmt)
      )
    )
  }
}
