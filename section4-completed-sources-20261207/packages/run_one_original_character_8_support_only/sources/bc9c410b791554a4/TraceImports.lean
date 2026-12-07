import Section4Integration.Run8Corrections
import Section4Integration.Run8EnvelopeTransfer
import Section4Integration.Run8GateSingleton
import Section4Integration.Run8KernelBinding
import Section4Integration.Run8ParameterBridge
import Section4Integration.Run8Prefactor
import Section4Integration.Run8PrimeSupport
import Section4Integration.Run8RectangleCap
import Section4Integration.Run8SourceSingleton

import Lean
open Lean Elab Command
set_option Elab.async false
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    let f ← findOLean m
    logInfo m!"IMPORT_PART_ROOT {m} {f}"
