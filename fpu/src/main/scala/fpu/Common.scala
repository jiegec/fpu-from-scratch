package fpu

import chisel3._

object RoundingMode extends ChiselEnum {

  /** Round to Nearest, ties to Even */
  val RNE = Value

  /** Round Toward Zero */
  val RTZ = Value

  /** Round up */
  val RUP = Value

  /** Round down */
  val RDN = Value
}

final case class FloatFmt(
    name: String,
    width: Int,
    eBits: Int,
    mBits: Int
) {
  def bias: Int = (1 << (eBits - 1)) - 1
  def eMin: Int = 1 - bias
  def eMax: Int = (1 << eBits) - 2 - bias
}

object FloatFmt {
  val fp32 = FloatFmt("fp32", 32, 8, 23)
  val tf32 = FloatFmt("tf32", 32, 8, 10)
  val fp16 = FloatFmt("fp16", 16, 5, 10)
  val bf16 = FloatFmt("bf16", 16, 8, 7)
  val allFmts = Seq(fp32, tf32, fp16, bf16)
}
