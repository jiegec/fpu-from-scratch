package hardfloatemit

object HardfloatEmit extends App {
  val outRoot = os.pwd / "generated" / "sv"
  HardfloatFMULEmit.emit(outRoot)
  HardfloatFADDEmit.emit(outRoot)
}
