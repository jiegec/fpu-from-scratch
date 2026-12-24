import Lake
open Lake DSL

package "fpu-proof" where
  moreLeanArgs := #["-DwarningAsError=false"]

@[default_target]
lean_lib Fpu where
  moreLeanArgs := #["-DwarningAsError=false"]
