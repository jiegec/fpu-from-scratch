package hardfloatemit

object HardfloatEmit extends App {
  HardfloatFMULEmit.emit(os.pwd / "generated" / "sv" / "fmul")
  HardfloatFADDEmit.emit(os.pwd / "generated" / "sv" / "fadd")
}
