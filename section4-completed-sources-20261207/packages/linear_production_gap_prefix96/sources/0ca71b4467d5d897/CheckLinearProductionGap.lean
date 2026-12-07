import AuditLinearProductionPrefix096
open Lean Elab Command
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`Section4Integration.LinearProductionStage065, `Section4Integration.LinearProductionStage066, `Section4Integration.LinearProductionStage067, `Section4Integration.LinearProductionStage068, `Section4Integration.LinearProductionStage069, `Section4Integration.LinearProductionStage070, `Section4Integration.LinearProductionStage071, `Section4Integration.LinearProductionStage072, `Section4Integration.LinearProductionStage073, `Section4Integration.LinearProductionStage074, `Section4Integration.LinearProductionStage075, `Section4Integration.LinearProductionStage076, `Section4Integration.LinearProductionStage077, `Section4Integration.LinearProductionStage078, `Section4Integration.LinearProductionStage079, `Section4Integration.LinearProductionStage080, `Section4Integration.LinearProductionStage081, `Section4Integration.LinearProductionStage082, `Section4Integration.LinearProductionStage083, `Section4Integration.LinearProductionStage084, `Section4Integration.LinearProductionStage085, `Section4Integration.LinearProductionStage086, `Section4Integration.LinearProductionStage087, `Section4Integration.LinearProductionStage088, `Section4Integration.LinearProductionStage089, `Section4Integration.LinearProductionStage090, `Section4Integration.LinearProductionStage091, `Section4Integration.LinearProductionStage092, `Section4Integration.LinearProductionStage093, `Section4Integration.LinearProductionStage094, `Section4Integration.LinearProductionStage095, `Section4Integration.LinearProductionStage096, `Section4Integration.LinearProductionPrefix096, `AuditLinearProductionPrefix096]
  let mut owned : Array Name := #[]
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    if names.isEmpty then
      throwError "Unexpected empty owned module {modName}"
    logInfo m!"LINEAR_PRODUCTION_GAP_MODULE_OWNED {modName} {names.size}"
    owned := owned ++ names
  for n in owned.qsort Name.lt do
    logInfo m!"LINEAR_PRODUCTION_GAP_OWNED_ROOT {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let apis := #[`Section4Integration.LinearProductionGap.step_96, `Section4Integration.LinearProductionGap.gap_96]
  for n in apis do
    unless owned.contains n do throwError "Missing required owned API {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do
      throwError "Unapproved transitive API axioms {n}: {deps}"
    logInfo m!"LINEAR_PRODUCTION_GAP_API_AXIOMS {n} {deps}"
  let mut todo := owned
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing transitive constant {n}"
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ => axioms := axioms.insert n
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.all.toArray ++ v.ctors.toArray
    | .ctorInfo v => todo := todo.push v.induct
    | .recInfo v =>
      todo := todo ++ v.all.toArray
      for rule in v.rules do
        todo := todo ++ rule.rhs.getUsedConstants
        todo := todo.push rule.ctor
    | _ => pure ()
  let axs := axioms.toArray.qsort Name.lt
  unless axs.all (allowed.contains ·) do
    throwError "All-owned body traversal found unapproved axioms {axs}"
  for n in owned do
    unless seen.contains n do throwError "Unvisited owned root {n}"
  unless seen.contains `Section4Integration.CheckedGRH.manuscript_grh do
    throwError "Missing actual checked GRH proof"
  if seen.contains `ChenSections.manuscript_grh then
    throwError "Legacy unchecked GRH selected"
  logInfo "LINEAR_PRODUCTION_GAP_CHECKED_GRH_BODY_DEPENDENCY"
  logInfo m!"LINEAR_PRODUCTION_GAP_BODY_GRAPH_CONSTANTS {seen.toArray.size}"
  logInfo m!"LINEAR_PRODUCTION_GAP_BODY_GRAPH_AXIOMS {axs}"
  logInfo m!"LINEAR_PRODUCTION_GAP_OWNED_DECLARATIONS {owned.size}"
  for n in env.header.moduleNames do logInfo m!"IMPORTED_MODULE {n}"
  logInfo "LINEAR_PRODUCTION_GAP_ALL_OWNED_TRANSITIVELY_AUDITED"
