import Section4Integration.LinearProductionPrefix032
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd do
  for n in (← getEnv).header.moduleNames do logInfo m!"IMPORTED_MODULE {n}"
