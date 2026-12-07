import AuditLinearProductionPrefix016
open Lean Elab Command
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`Section4Integration.LinearProductionRows005, `Section4Integration.LinearProductionBounds005, `Section4Integration.LinearProductionCheck005False000, `Section4Integration.LinearProductionCheck005True000, `Section4Integration.LinearProductionStep005, `Section4Integration.LinearProductionRows006, `Section4Integration.LinearProductionBounds006, `Section4Integration.LinearProductionCheck006False000, `Section4Integration.LinearProductionCheck006True000, `Section4Integration.LinearProductionStep006, `Section4Integration.LinearProductionRows007, `Section4Integration.LinearProductionBounds007, `Section4Integration.LinearProductionCheck007False000, `Section4Integration.LinearProductionCheck007True000, `Section4Integration.LinearProductionStep007, `Section4Integration.LinearProductionRows008, `Section4Integration.LinearProductionBounds008, `Section4Integration.LinearProductionCheck008False000, `Section4Integration.LinearProductionCheck008True000, `Section4Integration.LinearProductionStep008, `Section4Integration.LinearProductionRows009, `Section4Integration.LinearProductionBounds009, `Section4Integration.LinearProductionCheck009False000, `Section4Integration.LinearProductionCheck009True000, `Section4Integration.LinearProductionStep009, `Section4Integration.LinearProductionRows010, `Section4Integration.LinearProductionBounds010, `Section4Integration.LinearProductionCheck010False000, `Section4Integration.LinearProductionCheck010True000, `Section4Integration.LinearProductionStep010, `Section4Integration.LinearProductionRows011, `Section4Integration.LinearProductionBounds011, `Section4Integration.LinearProductionCheck011False000, `Section4Integration.LinearProductionCheck011True000, `Section4Integration.LinearProductionStep011, `Section4Integration.LinearProductionRows012, `Section4Integration.LinearProductionBounds012, `Section4Integration.LinearProductionCheck012False000, `Section4Integration.LinearProductionCheck012True000, `Section4Integration.LinearProductionStep012, `Section4Integration.LinearProductionRows013, `Section4Integration.LinearProductionBounds013, `Section4Integration.LinearProductionCheck013False000, `Section4Integration.LinearProductionCheck013True000, `Section4Integration.LinearProductionStep013, `Section4Integration.LinearProductionRows014, `Section4Integration.LinearProductionBounds014, `Section4Integration.LinearProductionCheck014False000, `Section4Integration.LinearProductionCheck014True000, `Section4Integration.LinearProductionStep014, `Section4Integration.LinearProductionRows015, `Section4Integration.LinearProductionBounds015, `Section4Integration.LinearProductionCheck015False000, `Section4Integration.LinearProductionCheck015True000, `Section4Integration.LinearProductionStep015, `Section4Integration.LinearProductionRows016, `Section4Integration.LinearProductionBounds016, `Section4Integration.LinearProductionCheck016False000, `Section4Integration.LinearProductionCheck016True000, `Section4Integration.LinearProductionStep016, `Section4Integration.LinearProductionPrefix016, `AuditLinearProductionPrefix016]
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
  let apis := #[`Section4Integration.LinearProductionGap.step_16, `Section4Integration.LinearProductionGap.gap_16]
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
