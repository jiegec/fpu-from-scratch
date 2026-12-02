package fpu

import chisel3._
import chisel3.util._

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

  /** Decompose floating point number into (sign, exp, man) */
  def decompose(raw: UInt): (UInt, UInt, UInt) = {
    assert(raw.getWidth == width)
    val sign = raw(width - 1)
    val exp = raw(width - 2, width - 1 - eBits)
    val man = raw(width - 2 - eBits, width - 1 - eBits - mBits)
    (sign, exp, man)
  }

  /** Classify floating point number from (sign, exp, man) */
  def classify(sign: UInt, exp: UInt, man: UInt): (Bool, Bool, Bool, Bool) = {
    assert(sign.getWidth == 1)
    assert(exp.getWidth == eBits)
    assert(man.getWidth == mBits)
    val isZero = exp === 0.U && man === 0.U
    val isSubnormal = exp === 0.U && man =/= 0.U
    val isInf = exp === ((1 << eBits) - 1).U && man === 0.U
    val isNaN = exp === ((1 << eBits) - 1).U && man =/= 0.U
    (isZero, isSubnormal, isInf, isNaN)
  }

  /** Compose floating point number from (sign, exp, man) */
  def compose(sign: UInt, exp: UInt, man: UInt): UInt = {
    assert(sign.getWidth == 1)
    assert(exp.getWidth == eBits)
    assert(man.getWidth == mBits)
    Cat(sign, exp, man, 0.U((width - 1 - eBits - mBits).W))
  }
}

object FloatFmt {
  val fp32 = FloatFmt("fp32", 32, 8, 23)
  val tf32 = FloatFmt("tf32", 32, 8, 10)
  val fp16 = FloatFmt("fp16", 16, 5, 10)
  val bf16 = FloatFmt("bf16", 16, 8, 7)
  val allFmts = Seq(fp32, tf32, fp16, bf16)
}
