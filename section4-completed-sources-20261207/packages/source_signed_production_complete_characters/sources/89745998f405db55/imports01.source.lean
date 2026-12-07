import SignedProductionBoundary
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames do
    if n.toString.startsWith "Section4Integration." then
      logInfo m!"INTEGRATION_MODULE {n}"
