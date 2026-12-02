package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMul V3: only support normal & subnormal numbers, support four rounding
  * modes, ignore overflow.
  *
  * V3 vs V2: support subnormal numbers
  *
  * What to consider: recognize subnormal numbers and do not add leading one if
  * so, count leading zeros and re-normalize, beware that subnormal may become
  * normal after rounding
  */
class FMulV3(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulIO(fmt))

  val step1 = prefix("step1") {
    new {
      // Decompose input
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)

      // Classify input
      val (isZeroA, isSubnormalA, isInfA, isNanA) =
        fmt.classify(signA, expA, manA)
      val (isZeroB, isSubnormalB, isInfB, isNanB) =
        fmt.classify(signB, expB, manB)

      // Recover actual exp
      // e.g. fp32: bias = 127
      // Handle subnormal/zero: exp = 1 - bias
      // range: [1 - bias, bias]
      val expAUnbiased =
        Mux(
          isZeroA || isSubnormalA,
          1.S(fmt.eBits.W) - fmt.bias.S,
          expA.asSInt - fmt.bias.S
        )
      val expBUnbiased =
        Mux(
          isZeroB || isSubnormalB,
          1.S(fmt.eBits.W) - fmt.bias.S,
          expB.asSInt - fmt.bias.S
        )

      // Normalize if subnormal: find leading one in subnormal, shift it left
      // The leading one can reside in any bit of manAActual[mBits-1:0]
      // The highest bit wins, maximally shift left by mBits bits when manAActual != 0
      def normalizeSubnormal(man: UInt, exp: SInt): (UInt, SInt) = {
        val manLeftShift = WireInit(0.U(log2Ceil(fmt.mBits + 1).W))
        for (i <- 0 until fmt.mBits) {
          when(man(i) === 1.U) {
            // Find a bit of 1, the last wins
            // Need to left shift by mBits-i times to shift it to 1 << mBits
            manLeftShift := (fmt.mBits - i).U
          }
        }

        // Found bit, now normalize
        val resMan = (man << manLeftShift)(fmt.mBits, 0)
        // Avoid underflow, e.g. fp32, exp = 1 - 127 = -126, manLeftShift = 23,
        // then resExp = -126 - 23, need one extra bit to store
        // .pad is required, to avoid subtracting a negative value
        // range: [1 - bias - mBits, bias]
        val resExp = exp -& manLeftShift.pad(fmt.eBits + 1).asSInt
        (resMan, resExp)
      }

      val (manANormal, expANormal) = normalizeSubnormal(manA, expAUnbiased)
      val (manBNormal, expBNormal) = normalizeSubnormal(manB, expBUnbiased)

      // Recover leading one if normal, otherwise use normalized subnormal
      // e.g. fp32: man += 1 << 23
      // mBits+1 bits, with leading one
      val manAActual =
        Mux(isZeroA || isSubnormalA, manANormal, manA + (1 << fmt.mBits).U)
      // range: [1 - bias - mBits, bias]
      val expAActual = Mux(isZeroA || isSubnormalA, expANormal, expAUnbiased)
      val manBActual =
        Mux(isZeroB || isSubnormalB, manBNormal, manB + (1 << fmt.mBits).U)
      val expBActual = Mux(isZeroB || isSubnormalB, expBNormal, expBUnbiased)

      // Compute sign
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // Do the actual multiplication
      val mul = step1.manAActual * step1.manBActual
      // Use +& for one extra bit: expMul need eBits+2 bits:
      // minimum expMul is 2 * (1 - bias - mBits),
      // where bias = (1 << (eBits - 1)) - 1
      // e.g. fp32, minimum expMul is 2 * (1 - 127 - 23) = -298,
      // which needs 10 bits to store
      // range: [2 - 2 * bias - 2 * mBits, 2 * bias]
      val expMul = step1.expAActual +& step1.expBActual
    }
  }

  val step3 = prefix("step3") {
    new {
      // Handle the carry into MSB, here are two cases:
      // Case 1: carry == 1, e.g. 1.1 * 1.1 = 10.01, the exponent must be adjusted,
      // 10.01 becomes 1.001
      // Case 2: carry == 0, e.g. 1.1 * 1.0 = 1.1, the exponent remains
      val carry = step2.mul(fmt.mBits * 2 + 1)
      // Drop leading one and low bits, take mid mBits bits
      // split mul into two parts: result mantissa, and shifted bits (left padded)
      val resMan = Wire(UInt(fmt.mBits.W)) // without leading one
      val shiftedBits = Wire(UInt((fmt.mBits + 1).W))
      val expMulAdj = Wire(SInt((fmt.eBits + 2).W))
      when(carry) {
        // carry == 1
        resMan := step2.mul(fmt.mBits * 2, fmt.mBits + 1)
        shiftedBits := step2.mul(fmt.mBits, 0)
        expMulAdj := step2.expMul + 1.S
      }.otherwise {
        resMan := step2.mul(fmt.mBits * 2 - 1, fmt.mBits)
        shiftedBits := Cat(step2.mul(fmt.mBits - 1, 0), 0.U(1.W))
        expMulAdj := step2.expMul
      }
    }
  }

  val step4 = prefix("step4") {
    new {
      // Handle output subnormal case: if expMulAdj < 1 - bias, the output may be subnormal
      // Then, we need to shift right by 1 - bias - expMulAdj
      // expAUnbiased >= 1 - bias - mBits
      // expMulAdj >= 2 * (1 - bias - mBits)
      // shift amount <= (1 - bias) - 2 * (1 - bbias - mBits) = 2 * mBits + bias - 1
      // it is possible that all bits are shifted away!
      // we need to prepare whole 2*mBits+1 bits for shiftedBitsAfterShift
      // Compute new: result mantissa, and shifted bits (left padded)
      val resManAfterShift = Wire(UInt(fmt.mBits.W))
      val shiftedBitsAfterShift = Wire(UInt((2 * fmt.mBits + 1).W))
      val outputSubnormal = step3.expMulAdj < (1 - fmt.bias).S
      val expMulAdjAfterShift = Wire(SInt(fmt.eBits.W))
      val stickyShifted = WireInit(false.B)
      when(outputSubnormal) {
        val rightShift = (1 - fmt.bias).S - step3.expMulAdj
        val resManWithLeadingOne = step3.resMan + (1 << fmt.mBits).U
        resManAfterShift := resManWithLeadingOne >> rightShift.asUInt
        val combine =
          Cat(
            resManWithLeadingOne,
            step3.shiftedBits,
            0.U(fmt.mBits.W)
          ) // left padded
        shiftedBitsAfterShift := combine >> rightShift.asUInt
        // handle the bits shifted out
        when(rightShift.asUInt >= combine.getWidth.U) {
          // whole combine
          stickyShifted := combine.orR
        }.otherwise {
          // partial combine
          stickyShifted := (combine & ((1.U << rightShift.asUInt) - 1.U)).orR
        }
        expMulAdjAfterShift := (0 - fmt.bias).S // exp = 0 for subnormal
      }.otherwise {
        // do nothing
        resManAfterShift := step3.resMan
        shiftedBitsAfterShift := Cat(
          step3.shiftedBits,
          0.U(fmt.mBits.W)
        ) // left pad
        expMulAdjAfterShift := step3.expMulAdj
      }
    }
  }

  val step5 = prefix("step5") {
    new {
      // Compute rounding first, before we adjust exponent and mantissa again:
      // when rounding, the +1 to mantissa can make exp +1;
      // also consider the one bit which might be shifted out due to carry and one or more bits shifted out due to subnoral
      // Guard, round, sticky
      // Guard: 1/2 LSB
      val guardBit = step4.shiftedBitsAfterShift(2 * fmt.mBits)
      // Round: 1/4 LSB
      val roundBit =
        step4.shiftedBitsAfterShift(2 * fmt.mBits - 1)
      // Sticky: OR-reduce of the rest bits
      val stickyBit =
        step4
          .shiftedBitsAfterShift(2 * fmt.mBits - 2, 0)
          .orR || step4.stickyShifted
      val allZero =
        !guardBit && !roundBit && !stickyBit // Are dropped bits all zero?
      val exactHalf =
        guardBit && !roundBit && !stickyBit // Exact half i.e. 0.5 LSB?
      val lessThanHalf =
        !guardBit // Less than half?

      // Now, compute rounding correctly
      val plusOne = Wire(Bool())
      plusOne := DontCare
      switch(io.roundingMode) {
        is(RoundingMode.RDN) {
          // Round down
          when(step1.resSign === 0.U) {
            // Result is positive, round down means truncate
            plusOne := false.B
          }.otherwise {
            // Result is negative, +1 if dropped bits not zero
            plusOne := !allZero
          }
        }
        is(RoundingMode.RUP) {
          // Round up
          when(step1.resSign === 0.U) {
            // Result is positive, +1 if dropped bits not zero
            plusOne := !allZero
          }.otherwise {
            // Result is negative, round up means truncate
            plusOne := false.B
          }
        }
        is(RoundingMode.RTZ) {
          // Round to zero, simply truncate
          plusOne := false.B
        }
        is(RoundingMode.RNE) {
          // Round to Nearest, ties to Even
          // Case 1: less than half, truncate
          when(lessThanHalf) {
            plusOne := false.B
          }.elsewhen(exactHalf) {
            // Case 2: exact half, ties to even
            when(step4.resManAfterShift(0) === 0.U) {
              // Already even, good
              plusOne := false.B
            }.otherwise {
              // Odd, +1
              plusOne := true.B
            }
          }.otherwise {
            // Case 3: more than half, +1
            plusOne := true.B
          }
        }
      }
    }
  }

  val step6 = prefix("step6") {
    new {
      // Now, add one, which might carry (e.g. 11...11 + 1 = 10...00),
      // use +& for extended width
      val resManAfterPlus =
        Mux(
          step5.plusOne,
          step4.resManAfterShift +& 1.U,
          step4.resManAfterShift
        )
      val carryAfterPlus = resManAfterPlus(fmt.mBits)

      // Exponent and mantissa must be adjusted: if carryAfterPlus == 1, exp ++, man = 0
      // It also works if subnormal is rounded to normal (1.0)
      val expMulAdjAfterPlus =
        Mux(
          carryAfterPlus,
          step4.expMulAdjAfterShift + 1.S,
          step4.expMulAdjAfterShift
        )
      val resManFinal =
        Mux(carryAfterPlus, 0.U, resManAfterPlus(fmt.mBits - 1, 0))

      // Convert back
      val resExp = expMulAdjAfterPlus + fmt.bias.S

      // Truncate exp, assuming it is within range now
      io.res := fmt.compose(
        step1.resSign,
        resExp.asUInt(fmt.eBits - 1, 0),
        resManFinal
      )
    }
  }
}
