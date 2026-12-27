/-
  tools/AllAxioms.lean -- `#print axioms` for every declaration of the package.

  The command below runs `#print axioms` on each name that a module of the package adds to the
  environment, compiler auxiliaries included, and prints one line per name.  `verify.py` writes a copy of
  this file with the package name in place of `PACKAGE` and compares the number of lines
  "does not depend on any axioms" with the number of declarations found by `AxiomScan.lean`.
-/
import Lean
import PACKAGE
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m.getRoot == `PACKAGE then
      for n in data.constNames do
        elabCommand (← `(#print axioms $(mkIdent n):ident))
