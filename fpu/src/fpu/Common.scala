package fpu

import circt.stage.ChiselStage
import chisel3._
import chisel3.util._
import java.io.File

object RoundingMode extends ChiselEnum {

  /** Round to nearest, ties to even. */
  val RNE = Value

  /** Round toward zero (truncate). */
  val RTZ = Value

  /** Round toward positive infinity. */
  val RUP = Value

  /** Round toward negative infinity. */
  val RDN = Value

  /** Round to nearest, ties away from zero. */
  val RNA = Value
}

/** Parameters and bit-level helpers for a binary floating-point format.
  *
  * @param name
  *   short format name, such as "fp32"
  * @param width
  *   total number of bits, including any padding
  * @param eBits
  *   number of exponent bits
  * @param mBits
  *   number of trailing mantissa bits
  *
  * Format summary (pad = width - 1 - eBits - mBits):
  *
  * {{{
  * format  width  eBits  mBits  pad  bias  eMin  eMax
  * fp32    32     8      23     0    127   -126  127
  * tf32    32     8      10     13   127   -126  127
  * fp16    16     5      10     0    15    -14   15
  * bf16    16     8      7      0    127   -126  127
  * }}}
  *
  * A normal value has a biased exponent in [1, 2^eBits - 2] and an implicit
  * leading one. Subnormals and zero have biased exponent 0; a subnormal uses
  * unbiased exponent eMin. The mantissa field is mBits bits wide; after
  * restoring the implicit leading one, the multiplier operates on mBits + 1
  * bits.
  *
  * The width checks below use Scala `assert`, so they run at elaboration time
  * and do not generate hardware assertions.
  */
final case class FloatFmt(
    name: String,
    width: Int,
    eBits: Int,
    mBits: Int
) {

  /** Exponent bias. */
  def bias: Int = (1 << (eBits - 1)) - 1

  /** Smallest unbiased exponent of a normal number. */
  def eMin: Int = 1 - bias

  /** Largest unbiased exponent of a normal number. */
  def eMax: Int = bias

  /** Split a raw bit pattern into (sign, exponent, mantissa).
    *
    * The fields are 1, eBits, and mBits bits wide. Any low padding bits (13
    * bits for tf32) are discarded.
    */
  def decompose(raw: UInt): (UInt, UInt, UInt) = {
    assert(raw.getWidth == width)
    val sign = raw(width - 1)
    val exp = raw(width - 2, width - 1 - eBits)
    val man = raw(width - 2 - eBits, width - 1 - eBits - mBits)
    (sign, exp, man)
  }

  /** Classify a value from its (exponent, mantissa) fields.
    *
    * @return
    *   (isZero, isSubnormal, isInf, isNaN, isQNaN, isSNaN)
    */
  def classify(exp: UInt, man: UInt): (Bool, Bool, Bool, Bool, Bool, Bool) = {
    assert(exp.getWidth == eBits)
    assert(man.getWidth == mBits)
    val isZero = exp === 0.U && man === 0.U
    val isSubnormal = exp === 0.U && man =/= 0.U
    val isInf = exp === ((1 << eBits) - 1).U && man === 0.U
    val isNaN = exp === ((1 << eBits) - 1).U && man =/= 0.U
    val isQNaN = isNaN && man(mBits - 1) === 1.U
    val isSNaN = isNaN && man(mBits - 1) === 0.U
    (isZero, isSubnormal, isInf, isNaN, isQNaN, isSNaN)
  }

  /** Pack (sign, exponent, mantissa) into a raw bit pattern.
    *
    * Any low padding bits are set to zero (13 bits for tf32).
    */
  def compose(sign: UInt, exp: UInt, man: UInt): UInt = {
    assert(sign.getWidth == 1)
    assert(exp.getWidth == eBits)
    assert(man.getWidth == mBits)
    Cat(sign, exp, man, 0.U((width - 1 - eBits - mBits).W))
  }

  /** Biased exponent field of zero. */
  def expZero: UInt = 0.U(eBits.W)

  /** Mantissa field of zero. */
  def manZero: UInt = 0.U(mBits.W)

  /** Biased exponent field of infinity. */
  def expInf: UInt = ((1 << eBits) - 1).U(eBits.W)

  /** Mantissa field of infinity. */
  def manInf: UInt = 0.U(mBits.W)

  /** Biased exponent field of a quiet NaN. */
  def expQNaN: UInt = ((1 << eBits) - 1).U(eBits.W)

  /** Mantissa field of a quiet NaN: only the MSB is set. */
  def manQNaN: UInt = (BigInt(1) << (mBits - 1)).U(mBits.W)

  /** Biased exponent field of the largest finite value. */
  def expMaxFinite: UInt = ((1 << eBits) - 2).U(eBits.W)

  /** Mantissa field of the largest finite value: all ones. */
  def manMaxFinite: UInt = ((BigInt(1) << mBits) - 1).U(mBits.W)
}

object FloatFmt {
  val fp32 = FloatFmt("fp32", 32, 8, 23)
  val tf32 = FloatFmt("tf32", 32, 8, 10)
  val fp16 = FloatFmt("fp16", 16, 5, 10)
  val bf16 = FloatFmt("bf16", 16, 8, 7)
  val fp64 = FloatFmt("fp64", 64, 11, 52)

  /** Formats emitted by the generators. */
  val allFmts = Seq(fp32, tf32, fp16, bf16, fp64)
}

/** IEEE-754 exception flags. */
class FloatFlags extends Bundle {

  /** Invalid operation. */
  val invalid = Bool()

  /** Division by zero. */
  val divide_by_zero = Bool()

  /** The rounded result exceeds the largest finite value. */
  val overflow = Bool()

  /** Tiny (per tininessMode) and inexact. */
  val underflow = Bool()

  /** At least one discarded bit was non-zero, or overflow occurred. */
  val inexact = Bool()
}

object FloatFlags {
  def zero: FloatFlags = {
    val res = Wire(new FloatFlags)
    res.invalid := false.B
    res.divide_by_zero := false.B
    res.overflow := false.B
    res.underflow := false.B
    res.inexact := false.B
    res
  }
}

/** Tininess-detection policy used for the underflow flag. */
object TininessMode extends ChiselEnum {

  /** Treat the exact result below the minimum normal magnitude as tiny. */
  val Before = Value

  /** Treat the rounded result below the minimum normal magnitude as tiny. */
  val After = Value
}

object Common {

  /** Emit the given module generators for every supported format into
    * generated/sv/<format>/.
    */
  def emit(versions: Seq[FloatFmt => RawModule]): Unit = {
    val out = "generated"
    new File(out).mkdirs()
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
}
