import AuditTripleFirstD15Joint435
import Lean.Util.CollectAxioms

/-!
Independent imported-owned supplement.  In particular, do not use the
exported-only view: private and generated declarations are audited too.
The original accepted module and original audit are imported, not rebuilt.
-/
open Lean Elab Command Meta
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for modName in #[`TripleFirstD15Joint435, `AuditTripleFirstD15Joint435] do
    let some idx := env.getModuleIdx? modName
      | throwError "Missing required imported module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    if modName == `TripleFirstD15Joint435 && names.isEmpty then
      throwError "The actual joint module must not be empty"
    let mut privateCount : Nat := 0
    for n in names.qsort Name.lt do
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      match ci with
      | .axiomInfo _ => throwError "New owned axiom is forbidden: {n}"
      | _ => pure ()
      if n.toString.startsWith "_private." then
        privateCount := privateCount + 1
      let deps ← collectAxioms n
      unless deps.all (allowed.contains ·) do
        throwError "Non-whitelisted transitive axiom in {n}: {deps}"
      logInfo m!"IMPORTED_OWNED_DECL {modName} {n} {deps}"
    logInfo m!"IMPORTED_OWNED_SUMMARY {modName} total={names.size} private={privateCount} new_axioms=0 exporting=false"

#check TripleFirstD15Joint435.actual_joint_upper
#check TripleFirstD15Joint435.actual_normalized_triples_upper
