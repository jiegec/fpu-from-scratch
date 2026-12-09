package fpu

import chisel3._
import chisel3.util._

object BarrelShift {

  /** Right shift unsigned integer using variable shift amount. OR the dropped
    * bits as sticky bit.
    *
    * Returns (shifted, sticky)
    */
  def rightShiftWithSticky(
      data: UInt,
      shift: UInt,
      signed: Boolean = false
  ): (UInt, UInt) = {
    // barrel shifter:
    // If shift has 3 bits, then:
    // step 1:
    // value1 = Mux(shift(2), data >> 4, value)
    // sticky1 = Mux(shift(2), value(3, 0).orR, 0.U)
    // step 2:
    // value2 = Mux(shift(1), value1 >> 2, value1)
    // sticky2 = Mux(shift(1), value1(1, 0).orR, 0.U) | sticky1
    // step 3:
    // res = value3 = Mux(shift(0), value2 >> 1, value2)
    // sticky = sticky3 = Mux(shift(0), value2(0), 0.U) | sticky2
    val dataBits = data.getWidth
    val shiftBits = shift.getWidth
    val sign = data(dataBits - 1)
    // value and sticky of each step
    val value = Wire(Vec(shiftBits, UInt(dataBits.W)))
    val sticky = Wire(Vec(shiftBits, UInt(1.W)))
    for (i <- 0 until shiftBits) {
      val bit = shift(shiftBits - 1 - i)
      val shiftAmount = 1 << (shiftBits - 1 - i)

      // state from previous step
      val prevValue = if (i == 0) data else value(i - 1)
      val prevSticky = if (i == 0) false.B else sticky(i - 1)

      // handler shift overflow
      val shifted =
        if (shiftAmount >= dataBits) {
          if (signed) Fill(dataBits, sign) else 0.U(dataBits.W)
        } else if (signed) {
          // Explicit sign fill: Chisel's SInt >> Int emits a logical shift.
          Cat(Fill(shiftAmount, sign), prevValue(dataBits - 1, shiftAmount))
        } else {
          prevValue(dataBits - 1, shiftAmount)
        }
      val dropped =
        if (shiftAmount >= dataBits) prevValue.orR
        else prevValue(shiftAmount - 1, 0).orR

      value(i) := Mux(bit, shifted, prevValue)
      sticky(i) := Mux(bit, dropped, false.B) | prevSticky
    }
    (value(shiftBits - 1), sticky(shiftBits - 1))
  }

  /** Arithmetic right shift of a signed value, with the OR of the discarded low
    * bits as sticky. The result stays data-width, sign-extended.
    */
  def rightShiftWithStickySigned(data: SInt, shift: UInt): (UInt, UInt) =
    rightShiftWithSticky(data.asUInt, shift, signed = true)

  /** Arithmetic right shift of a signed value, without sticky generation. */
  def rightShift(data: UInt, shift: UInt, signed: Boolean = false): UInt = {
    val dataBits = data.getWidth
    val shiftBits = shift.getWidth
    val sign = data(dataBits - 1)
    val value = Wire(Vec(shiftBits, UInt(dataBits.W)))
    for (i <- 0 until shiftBits) {
      val bit = shift(shiftBits - 1 - i)
      val shiftAmount = 1 << (shiftBits - 1 - i)
      val prevValue = if (i == 0) data else value(i - 1)
      val shifted =
        if (shiftAmount >= dataBits) {
          if (signed) Fill(dataBits, sign) else 0.U(dataBits.W)
        } else if (signed) {
          Cat(Fill(shiftAmount, sign), prevValue(dataBits - 1, shiftAmount))
        } else {
          prevValue(dataBits - 1, shiftAmount)
        }
      value(i) := Mux(bit, shifted, prevValue)
    }
    value(shiftBits - 1)
  }

  def rightShiftSigned(data: SInt, shift: UInt): UInt =
    rightShift(data.asUInt, shift, signed = true)

}
