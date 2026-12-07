package fudianemit

object FudianEmit extends App {
  FudianFMULEmit.emit(os.pwd / "generated" / "sv" / "fmul")
  FudianFADDEmit.emit(os.pwd / "generated" / "sv" / "fadd")
}
