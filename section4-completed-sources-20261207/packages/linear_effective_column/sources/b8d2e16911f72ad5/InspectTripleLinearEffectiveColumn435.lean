import AuditTripleLinearEffectiveColumn435
import Lean.Util.CollectAxioms
open Lean Elab Command Meta
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for modName in #[`TripleLinearEffectiveColumn435, `AuditTripleLinearEffectiveColumn435] do
    let some idx := env.getModuleIdx? modName
      | throwError "Missing required imported module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    if modName == `TripleLinearEffectiveColumn435 && names.isEmpty then
      throwError "Empty main module"
    let mut privateCount : Nat := 0
    for n in names.qsort Name.lt do
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      match ci with
      | .axiomInfo _ => throwError "New owned axiom forbidden: {n}"
      | _ => pure ()
      if n.toString.startsWith "_private." then
        privateCount := privateCount + 1
      let deps ← collectAxioms n
      unless deps.all (allowed.contains ·) do
        throwError "Non-whitelisted transitive axioms {n}: {deps}"
      logInfo m!"IMPORTED_OWNED_DECL {modName} {n} {deps}"
    logInfo m!"IMPORTED_OWNED_SUMMARY {modName} total={names.size} private={privateCount} new_axioms=0 exporting=false"

#check TripleLinearEffectiveColumn435.effective_column_le_primeWeight
#check TripleLinearEffectiveColumn435.source_false_column_le_directed
#check TripleLinearEffectiveColumn435.false_effective_broad_le
#check TripleLinearEffectiveColumn435.source_false_pair_le_directed_sub_longLong
