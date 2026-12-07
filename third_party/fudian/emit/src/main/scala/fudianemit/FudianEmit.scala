package fudianemit

object FudianEmit extends App {
  val outRoot = os.pwd / "generated" / "sv"
  FudianFMULEmit.emit(outRoot)
  FudianFADDEmit.emit(outRoot)
}
