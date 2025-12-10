import Lake
open Lake DSL

package IMPTest

require smt from git
  "https://github.com/ufmg-smite/lean-smt" @ "main"

@[default_target]
lean_lib IMP

lean_exe imp_main where
  root := `Main
