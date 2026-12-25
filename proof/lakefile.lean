import Lake
open Lake DSL

package "fpu-proof" where
  moreLeanArgs := #["-DwarningAsError=false"]

-- FloatLib v4.6.0.
require floatlib from git
  "https://github.com/lean-dojo/FloatLib.git" @ "fdbbf09499c5693bbbdb49c3d3e32ec414521a89"

@[default_target]
lean_lib Fpu where
  moreLeanArgs := #["-DwarningAsError=false"]
