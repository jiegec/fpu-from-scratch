package fpu

import chisel3._
import chisel3.util._
import chisel3.experimental.prefix

/** FMulAdd V1: full input domain (zero, normal, subnormal, infinity, NaN),
  * full result domain (including overflow), and five rounding modes.
  *
  * The product is formed with the FMulV9 exact-product datapath.  Its exact
  * mantissa and the addend mantissa are normalized to the same wide internal
  * width and then combined with the FAddV11 far/close path structure.  The
  * FAddV11 rounding injection is applied once after the final normalization.
  */
class FMulAddV1(val fmt: FloatFmt) extends RawModule {
  val io = IO(new FMulAddIO(fmt))

  // Width of the exact product, and of the wide normalized path word.
  val prodWidth = 2 * fmt.mBits + 2
  val pathWidth = prodWidth + 4

  val step1 = prefix("step1") {
    new {
      // Split the operands into sign, exponent, and mantissa.
      val (signA, expA, manA) = fmt.decompose(io.a)
      val (signB, expB, manB) = fmt.decompose(io.b)
      val (signC, expC, manC) = fmt.decompose(io.c)

      // Classify all three operands.  Special values are selected at the end.
      val (isZeroA, isSubnormalA, isInfA, isNaNA, isQNaNA, isSNaNA) =
        fmt.classify(expA, manA)
      val (isZeroB, isSubnormalB, isInfB, isNaNB, isQNaNB, isSNaNB) =
        fmt.classify(expB, manB)
      val (isZeroC, isSubnormalC, isInfC, isNaNC, isQNaNC, isSNaNC) =
        fmt.classify(expC, manC)

      // FMulV9 exponent convention: subnormal and zero fields use biased eMin,
      // i.e. field 1.
      val isSubnormalOrZeroA = expA === 0.U
      val isSubnormalOrZeroB = expB === 0.U
      val isSubnormalOrZeroC = expC === 0.U
      val expABiased = expA + isSubnormalOrZeroA
      val expBBiased = expB + isSubnormalOrZeroB
      val expCBiased = expC + isSubnormalOrZeroC

      // Restore the hidden leading one for normal inputs.
      val manAActual = Cat(!isSubnormalOrZeroA, manA)
      val manBActual = Cat(!isSubnormalOrZeroB, manB)
      val manCActual = Cat(!isSubnormalOrZeroC, manC)

      // Product sign.
      val resSign = signA ^ signB
    }
  }

  val step2 = prefix("step2") {
    new {
      // FMulV9 exact product.
      val mul = step1.manAActual * step1.manBActual

      // Normalize the product by shifting its leading bit to the top of the
      // exact product word.  A normal operand needs zero left shift; a
      // subnormal operand needs its own leading-zero shift.  Both shifts add,
      // and the carry bit decides whether one more normalization shift is
      // needed.
      val shiftWidth = log2Ceil(2 * fmt.mBits + 1)
      val manALeftShift = Wire(UInt(shiftWidth.W))
      manALeftShift := 0.U
      when(step1.isSubnormalOrZeroA) {
        for (i <- 0 until fmt.mBits) {
          when(step1.manAActual(i) === 1.U) {
            manALeftShift := (fmt.mBits - i).U
          }
        }
      }
      val manBLeftShift = Wire(UInt(shiftWidth.W))
      manBLeftShift := 0.U
      when(step1.isSubnormalOrZeroB) {
        for (i <- 0 until fmt.mBits) {
          when(step1.manBActual(i) === 1.U) {
            manBLeftShift := (fmt.mBits - i).U
          }
        }
      }
      val manLeftShift = Wire(UInt(shiftWidth.W))
      manLeftShift := manALeftShift + manBLeftShift

      val prodShifted = Wire(UInt(prodWidth.W))
      prodShifted := (mul << manLeftShift)(prodWidth - 1, 0)
      val prodCarry = prodShifted(prodWidth - 1)
      val prodNorm = Wire(UInt(prodWidth.W))
      prodNorm := Mux(
        prodCarry,
        prodShifted,
        (prodShifted << 1)(prodWidth - 1, 0)
      )

      // FMulV9 product exponent: expA+expB-bias, minus the left shift, plus
      // the carry that lifts the product into [2,4).
      val expMul = Wire(SInt((fmt.eBits + 2).W))
      expMul := (step1.expABiased +& step1.expBBiased)
        .pad(fmt.eBits + 2)
        .asSInt - fmt.bias.S
      val prodExp = Wire(SInt((fmt.eBits + 2).W))
      prodExp := expMul - manLeftShift.pad(fmt.eBits + 2).asSInt +
        Mux(prodCarry, 1.S, 0.S)

      // Normalize the addend the same way.  For zero C the exponent is forced
      // to the product exponent and its mantissa stays zero.
      val manCLeftShift = Wire(UInt(shiftWidth.W))
      manCLeftShift := 0.U
      when(step1.isSubnormalOrZeroC) {
        for (i <- 0 until fmt.mBits) {
          when(step1.manCActual(i) === 1.U) {
            manCLeftShift := (fmt.mBits - i).U
          }
        }
      }
      val cNorm = Wire(UInt((fmt.mBits + 1).W))
      cNorm := (step1.manCActual << manCLeftShift)(fmt.mBits, 0)
      val cExpRaw = Wire(SInt((fmt.eBits + 2).W))
      cExpRaw := step1.expCBiased.pad(fmt.eBits + 2).asSInt -
        manCLeftShift.pad(fmt.eBits + 2).asSInt
      val cExp = Wire(SInt((fmt.eBits + 2).W))
      cExp := Mux(step1.isZeroC, prodExp, cExpRaw)

      // Place both normalized mantissas in the same prodWidth-bit window.
      val cNormWide = Wire(UInt(prodWidth.W))
      cNormWide := Cat(cNorm, 0.U((prodWidth - (fmt.mBits + 1)).W))

      // FAddV11 operand sort: X has the larger exponent.
      val pLarger = prodExp >= cExp
      val expX = Wire(SInt((fmt.eBits + 2).W))
      val expY = Wire(SInt((fmt.eBits + 2).W))
      expX := Mux(pLarger, prodExp, cExp)
      expY := Mux(pLarger, cExp, prodExp)

      val manX = Wire(UInt(prodWidth.W))
      val manY = Wire(UInt(prodWidth.W))
      manX := Mux(pLarger, prodNorm, cNormWide)
      manY := Mux(pLarger, cNormWide, prodNorm)

      val signX = Wire(UInt(1.W))
      val signY = Wire(UInt(1.W))
      signX := Mux(pLarger, step1.resSign, step1.signC)
      signY := Mux(pLarger, step1.signC, step1.resSign)

      val expDiff = Wire(UInt((fmt.eBits + 2).W))
      expDiff := (expX - expY).asUInt
      val subtract = step1.resSign =/= step1.signC
    }
  }

  // Far case: expDiff >= 2, or addition when expDiff <= 1.
  val step2_far = prefix("step2_far") {
    new {
      // FAddV11 far path generalized to the prodWidth-bit internal mantissa.
      val manXAdder = Cat(0.U(1.W), step2.manX, 0.U(3.W))
      val manYPad =
        Cat(step2.manY.pad(prodWidth + 1), 0.U(2.W))

      val manYAfterShift = manYPad >> step2.expDiff
      val manYWidth = manYPad.getWidth
      val shiftExceedsWidth = step2.expDiff >= manYWidth.U
      val maskShift =
        Mux(shiftExceedsWidth, 0.U, manYWidth.U - step2.expDiff)
      val stickyMask = Mux(
        shiftExceedsWidth,
        Fill(manYWidth, 1.U),
        (~0.U(manYWidth.W) >> maskShift)
      )
      val stickyBitOrig = (manYPad & stickyMask).orR
      val manYCat = Cat(manYAfterShift, stickyBitOrig)
      val manYFinal =
        Mux(step2.subtract, ~manYCat, manYCat) + step2.subtract.asUInt
      val adderResult = manXAdder + manYFinal

      // Classify the normalization by the top two bits of adderResult.
      val case1 = adderResult(prodWidth + 3)
      val case2 = adderResult(prodWidth + 3, prodWidth + 2) === 1.U
      val case3 = adderResult(prodWidth + 3, prodWidth + 2) === 0.U
      val leadingShift = Wire(UInt(2.W))
      leadingShift := Mux(case1, 0.U, Mux(case2, 1.U, 2.U))

      val norm = Wire(UInt(pathWidth.W))
      norm := (adderResult << leadingShift)(pathWidth - 1, 0)
      val expNorm = Wire(SInt((fmt.eBits + 2).W))
      expNorm := step2.expX + 1.S -
        leadingShift.pad(fmt.eBits + 2).asSInt
      val resSign = step2.signX
      val sumIsZero = false.B
    }
  }

  // Close case: expDiff <= 1 and subtraction.
  val step2_close = prefix("step2_close") {
    new {
      // FAddV11 close path with the internal prodWidth-bit mantissas.  The
      // two differences are computed in parallel and the non-negative one is
      // kept.
      val expDiffZero = step2.expDiff(0) === 0.U
      val manXSigned = Mux(
        expDiffZero,
        step2.manX,
        step2.manX << 1
      ).pad(prodWidth + 2).asSInt
      val manYSigned = step2.manY.pad(prodWidth + 2).asSInt

      val sumNegative = Wire(Bool())
      val sumAbsolute = Wire(UInt((prodWidth + 1).W))
      val sum1 = manXSigned -& manYSigned
      val sum2 = manYSigned -& manXSigned
      when(sum1 < 0.S) {
        sumAbsolute := sum2.asUInt
        sumNegative := true.B
      }.otherwise {
        sumAbsolute := sum1.asUInt
        sumNegative := false.B
      }

      val sumIsZero = sumAbsolute === 0.U
      val resSign = Mux(
        sumIsZero,
        (step2.subtract && io.roundingMode === RoundingMode.RDN).asUInt,
        step2.signX ^ sumNegative
      )

      // Normalize the exact difference.
      val sumWidth = prodWidth + 1
      val closeLeadingZeros = Wire(UInt(log2Ceil(sumWidth + 1).W))
      closeLeadingZeros := sumWidth.U
      for (i <- 0 until sumWidth) {
        when(sumAbsolute(i) === 1.U) {
          closeLeadingZeros := (sumWidth - 1 - i).U
        }
      }

      val closeShift = Wire(UInt(log2Ceil(pathWidth + 1).W))
      closeShift := closeLeadingZeros
        .pad(log2Ceil(pathWidth + 1)) + 3.U
      val norm = Wire(UInt(pathWidth.W))
      norm := (sumAbsolute.pad(pathWidth) << closeShift)(pathWidth - 1, 0)
      val expNorm = Wire(SInt((fmt.eBits + 2).W))
      expNorm := step2.expY + 1.S -
        closeLeadingZeros.pad(fmt.eBits + 2).asSInt
    }
  }

  // Select far/close result.
  val step3 = prefix("step3") {
    new {
      // Far: expDiff >= 2, or any addition.  Close: expDiff <= 1 subtraction.
      val useFar = step2.expDiff >= 2.U || !step2.subtract

      val resSign = Mux(useFar, step2_far.resSign, step2_close.resSign)
      val resNorm = Wire(UInt(pathWidth.W))
      resNorm := Mux(useFar, step2_far.norm, step2_close.norm)
      val expNorm = Wire(SInt((fmt.eBits + 2).W))
      expNorm := Mux(useFar, step2_far.expNorm, step2_close.expNorm)
      val exactZero = Wire(Bool())
      exactZero := Mux(useFar, false.B, step2_close.sumIsZero)
    }
  }

  // Final normalization rounding and flags.
  val step4 = prefix("step4") {
    new {
      val norm = step3.resNorm
      val expNorm = step3.expNorm

      // Rounding injection constant in the low guard/round/sticky bits, as in
      // FAddV11.
      val injection = Wire(UInt(3.W))
      injection := 0.U
      when(
        io.roundingMode === RoundingMode.RNE ||
          io.roundingMode === RoundingMode.RNA
      ) {
        injection := 4.U
      }.elsewhen(io.roundingMode === RoundingMode.RUP) {
        when(step3.resSign === 0.U) {
          injection := 7.U
        }
      }.elsewhen(io.roundingMode === RoundingMode.RDN) {
        when(step3.resSign === 1.U) {
          injection := 7.U
        }
      }

      // Normal-result candidate: [hidden, mBits mantissa, G, R, S].
      val fracNormal = Wire(UInt(fmt.mBits.W))
      fracNormal := norm(pathWidth - 2, pathWidth - 1 - fmt.mBits)
      val guardNormal = norm(pathWidth - 2 - fmt.mBits)
      val roundNormal = norm(pathWidth - 3 - fmt.mBits)
      val stickyNormal = norm(pathWidth - 4 - fmt.mBits, 0).orR
      val normalCandidate =
        Cat(1.U(1.W), fracNormal, guardNormal, roundNormal, stickyNormal)
      val normalWide = normalCandidate +& injection
      val normalBase = normalWide(fmt.mBits + 2, 3)
      val normalMan = Mux(
        io.roundingMode === RoundingMode.RNE &&
          normalWide(2, 0) === 0.U,
        Cat(normalBase(fmt.mBits - 1, 1), 0.U(1.W)),
        normalBase
      )
      val normalCarry = normalWide(fmt.mBits + 4)

      // Subnormal-result candidate.  Shift the normalized word to the
      // subnormal quantum, then form the same [mantissa, G, R, S] layout;
      // the top bit is zero so a rounding carry becomes the smallest normal.
      val subShiftSigned = Wire(SInt((fmt.eBits + 2).W))
      subShiftSigned := (pathWidth - fmt.mBits).S((fmt.eBits + 2).W) -
        expNorm
      val subShift = subShiftSigned.asUInt
      val subShifted = Wire(UInt(pathWidth.W))
      subShifted := norm >> subShift
      val subMantissa = Wire(UInt(fmt.mBits.W))
      subMantissa := subShifted(fmt.mBits - 1, 0)

      val subGuard = Wire(Bool())
      subGuard := (norm >> (subShift - 1.U))(0)
      val subRound = Wire(Bool())
      subRound := (norm >> (subShift - 2.U))(0)
      val stickyCount = subShift - 2.U
      val stickyExceedsWidth = stickyCount >= pathWidth.U
      val subMaskShift =
        Mux(stickyExceedsWidth, 0.U, pathWidth.U - stickyCount)
      val subStickyMask = Mux(
        stickyExceedsWidth,
        Fill(pathWidth, 1.U),
        (~0.U(pathWidth.W) >> subMaskShift)
      )
      val subSticky = (norm & subStickyMask).orR

      val subCandidate =
        Cat(0.U(1.W), subMantissa, subGuard, subRound, subSticky)
      val subWide = subCandidate +& injection
      val subBase = subWide(fmt.mBits + 2, 3)
      val subMan = Mux(
        io.roundingMode === RoundingMode.RNE &&
          subWide(2, 0) === 0.U,
        Cat(subBase(fmt.mBits - 1, 1), 0.U(1.W)),
        subBase
      )
      val subCarry = subWide(fmt.mBits + 3)

      val maxFiniteExp = Wire(SInt((fmt.eBits + 2).W))
      maxFiniteExp := fmt.expMaxFinite.pad(fmt.eBits + 2).asSInt
      val overflowNormal =
        expNorm > maxFiniteExp ||
          (expNorm === maxFiniteExp && normalCarry)
      val tinyBefore = expNorm < 1.S
      val tinyAfter = Wire(Bool())
      when(expNorm < 0.S) {
        tinyAfter := true.B
      }.elsewhen(expNorm === 0.S) {
        tinyAfter := !normalCarry
      }.otherwise {
        tinyAfter := false.B
      }

      val resExpData = Wire(UInt(fmt.eBits.W))
      val resManData = Wire(UInt(fmt.mBits.W))
      val overflowData = Wire(Bool())
      val inexactData = Wire(Bool())
      val underflowData = Wire(Bool())

      val inexactNormal = guardNormal || roundNormal || stickyNormal
      val inexactSub = subGuard || subRound || subSticky

      when(step3.exactZero) {
        resExpData := 0.U
        resManData := 0.U
        overflowData := false.B
        inexactData := false.B
        underflowData := false.B
      }.elsewhen(expNorm >= 1.S) {
        when(overflowNormal) {
          overflowData := true.B
          inexactData := true.B
          underflowData := false.B
          when(io.roundingMode === RoundingMode.RDN) {
            when(step3.resSign === 0.U) {
              resExpData := fmt.expMaxFinite
              resManData := fmt.manMaxFinite
            }.otherwise {
              resExpData := fmt.expInf
              resManData := fmt.manInf
            }
          }.elsewhen(io.roundingMode === RoundingMode.RUP) {
            when(step3.resSign === 0.U) {
              resExpData := fmt.expInf
              resManData := fmt.manInf
            }.otherwise {
              resExpData := fmt.expMaxFinite
              resManData := fmt.manMaxFinite
            }
          }.elsewhen(io.roundingMode === RoundingMode.RTZ) {
            resExpData := fmt.expMaxFinite
            resManData := fmt.manMaxFinite
          }.otherwise {
            resExpData := fmt.expInf
            resManData := fmt.manInf
          }
        }.otherwise {
          overflowData := false.B
          inexactData := inexactNormal
          underflowData := false.B
          resExpData := (expNorm +
            Mux(normalCarry, 1.S, 0.S)).asUInt
          resManData := normalMan
        }
      }.otherwise {
        overflowData := false.B
        inexactData := inexactSub
        underflowData := Mux(
          io.tininessMode === TininessMode.Before,
          tinyBefore && inexactSub,
          tinyAfter && inexactSub
        )
        resExpData := Mux(subCarry, 1.U, 0.U)
        resManData := subMan
      }
    }
  }

  val step5 = prefix("step5") {
    new {
      // Default every flag to zero; only the branches below raise one.
      io.flags := FloatFlags.zero

      val finalSign = Wire(Bool())
      val finalExp = Wire(UInt(fmt.eBits.W))
      val finalMan = Wire(UInt(fmt.mBits.W))

      val anyNaN = step1.isNaNA || step1.isNaNB || step1.isNaNC
      val anySNaN = step1.isSNaNA || step1.isSNaNB || step1.isSNaNC
      val invalidMul = (step1.isInfA && step1.isZeroB) ||
        (step1.isZeroA && step1.isInfB)
      val prodInf = step1.isInfA || step1.isInfB
      val prodZero = step1.isZeroA || step1.isZeroB

      when(anyNaN) {
        finalSign := false.B
        finalExp := fmt.expQNaN
        finalMan := fmt.manQNaN
        io.flags.invalid := anySNaN || invalidMul
      }.elsewhen(invalidMul) {
        finalSign := false.B
        finalExp := fmt.expQNaN
        finalMan := fmt.manQNaN
        io.flags.invalid := true.B
      }.elsewhen(prodInf) {
        when(step1.isInfC && step1.resSign =/= step1.signC) {
          finalSign := false.B
          finalExp := fmt.expQNaN
          finalMan := fmt.manQNaN
          io.flags.invalid := true.B
        }.otherwise {
          finalSign := step1.resSign
          finalExp := fmt.expInf
          finalMan := fmt.manInf
        }
      }.elsewhen(step1.isInfC) {
        finalSign := step1.signC
        finalExp := fmt.expInf
        finalMan := fmt.manInf
      }.elsewhen(prodZero) {
        when(step1.isZeroC) {
          finalSign := Mux(
            step1.resSign === step1.signC,
            step1.resSign,
            (io.roundingMode === RoundingMode.RDN).asUInt
          )
          finalExp := fmt.expZero
          finalMan := fmt.manZero
        }.otherwise {
          finalSign := step1.signC
          finalExp := step1.expC
          finalMan := step1.manC
        }
      }.otherwise {
        finalSign := step3.resSign
        finalExp := step4.resExpData
        finalMan := step4.resManData
        io.flags.overflow := step4.overflowData
        io.flags.inexact := step4.inexactData
        io.flags.underflow := step4.underflowData
      }

      io.res := fmt.compose(finalSign, finalExp, finalMan)
    }
  }
}
