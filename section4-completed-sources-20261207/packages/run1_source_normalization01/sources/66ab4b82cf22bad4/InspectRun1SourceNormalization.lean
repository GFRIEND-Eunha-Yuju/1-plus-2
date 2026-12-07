import Section4Integration.Run1SourceNormalization
import AuditRun1SourceNormalization
import Lean.Util.CollectAxioms
set_option Elab.async false
open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for modName in auditedRun1SourceNormalizationModules ++ [`AuditRun1SourceNormalization] do
    let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    if names.isEmpty then throwError "Empty module {modName}"
    for n in names.qsort Name.lt do
      let some info := env.find? n | throwError "Missing declaration {n}"
      match info with
      | .axiomInfo _ => throwError "Owned axiom {n}"
      | _ => pure ()
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial owned {n}"
      let deps ← collectAxioms n
      unless deps.all (allowed.contains ·) do throwError "Unapproved axioms {n}: {deps}"
      logInfo m!"STORED_DECL {modName} {n} {deps}"
    logInfo m!"STORED_COUNT {modName} {names.size}"
  let names := env.constants.fold (init := #[]) fun ns n _ =>
    if (env.getModuleIdxFor? n).isNone then ns.push n else ns
  for n in names.qsort Name.lt do
    let some info := env.find? n | throwError "Missing declaration {n}"
    match info with
    | .axiomInfo _ => throwError "Owned inspector axiom {n}"
    | _ => pure ()
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial inspector {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do throwError "Unapproved inspector axioms {n}: {deps}"
    logInfo m!"INSPECTOR_DECL {n} {deps}"
  logInfo m!"INSPECTOR_COUNT {names.size}"

-- Traverse both types and values from every persisted owned declaration.
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let mut todo : Array Name := #[]
  for m in auditedRun1SourceNormalizationModules ++ [`AuditRun1SourceNormalization] do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    todo := env.constants.fold (init := todo) fun acc n _ =>
      if env.getModuleIdxFor? n == some idx then acc.push n else acc
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if !seen.contains n then
      seen := seen.insert n
      let some info := env.find? n | throwError "Missing reachable declaration {n}"
      match info with
      | .axiomInfo _ =>
        unless #[`propext, `Classical.choice, `Quot.sound].contains n do
          throwError "Unapproved body/type axiom {n}"
        axioms := axioms.insert n
      | _ => pure ()
      for used in info.getUsedConstantsAsSet do
        if !seen.contains used then todo := todo.push used
  if seen.contains `ChenSections.manuscript_grh then
    throwError "Legacy unchecked GRH reached"
  logInfo m!"BODY_TYPE_GRAPH_CONSTANTS {seen.size}"
  logInfo m!"BODY_TYPE_GRAPH_AXIOMS {axioms.toArray.qsort Name.lt}"
  logInfo m!"CHECKED_GRH_REACHED {seen.contains `Section4Integration.CheckedGRH.manuscript_grh}"
