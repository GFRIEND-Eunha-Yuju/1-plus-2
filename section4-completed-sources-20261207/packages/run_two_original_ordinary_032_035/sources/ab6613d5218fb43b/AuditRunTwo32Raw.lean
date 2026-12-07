import InspectRunTwo3235Final32Audit
import Lean.Util.CollectAxioms
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
open Lean Elab Command
open Section4 Section4.Strategy ChenSections Section4Integration.OrdinaryProgressions
private theorem expected_cell032 (N : ℕ) (he : Even N) (hc : InCell Section4Integration.RunTwoSourceCell032.cell032 N) :
    (Section4Integration.RunTwoSourceCell032.cell032.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell Section4Integration.RunTwoSourceCell032.cell032) N (paperZ Section4Integration.RunTwoSourceCell032.cell032) (paperY Section4Integration.RunTwoSourceCell032.cell032) /
        normalizingMass (quadraticCell Section4Integration.RunTwoSourceCell032.cell032) N (paperZ Section4Integration.RunTwoSourceCell032.cell032) := by
  exact Section4Integration.RunTwoSourceCell032.cell032_source_ordinary_lower N he hc
def runTwo32ExpectedTypes : List (Name × Name) := [(`Section4Integration.RunTwoSourceCell032.cell032_source_ordinary_lower, ``expected_cell032)]
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless runTwo32ExpectedTypes.length == 1 do throwError "Expected one fixed source contract"
  for (target, expected) in runTwo32ExpectedTypes do
    let some t := env.find? target | throwError "Missing target {target}"
    let some e := env.find? expected | throwError "Missing expected type {expected}"
    match t, e with
    | .thmInfo _, .thmInfo _ => pure ()
    | _, _ => throwError "Contract must compare theorems {target}"
    unless t.type == e.type do throwError "Exact source component type changed {target}"
    logInfo m!"EXACT_TYPE_CONTRACT {target}"
  logInfo m!"NUMERICAL_BUDGET_PREMISES 0"
  let mut roots : Array Name := #[]
  for (modName, expectedCount) in #[(`AuditRunTwo3235Final32, 1), (`InspectRunTwo3235Final32Audit, 1), (`Section4Integration.RunTwoCell32, 4), (`Section4Integration.RunTwoSourceCell032, 16)] do
    let some idx := env.getModuleIdx? modName | throwError "Missing owned module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    unless names.size == expectedCount do
      throwError "Unexpected owned count {modName}: {names.size}; inventory={names}"
    for n in names.qsort Name.lt do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      match ci with
      | .axiomInfo _ => throwError "New owned axiom {n}"
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial owned {n}"
      let deps ← collectAxioms n
      unless deps.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {deps}"
      roots := roots.push n
      logInfo m!"OWNED_DECL {modName} {n} {deps}"
    logInfo m!"OWNED_COUNT {modName} {names.size}"
  let own := env.constants.fold (init := #[]) fun ns n _ =>
    if (env.getModuleIdxFor? n).isNone then ns.push n else ns
  unless own.size == 2 do throwError "Unexpected self count {own.size}"
  for n in own.qsort Name.lt do
    let some ci := env.find? n | throwError "Missing self declaration {n}"
    match ci with
    | .axiomInfo _ => throwError "New self axiom {n}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial self {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do throwError "Unexpected self axioms {n}: {deps}"
    roots := roots.push n
    logInfo m!"SELF_DECL {n} {deps}"
  logInfo m!"SELF_COUNT {own.size}"
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut checkedGrh : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing raw kernel declaration {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial raw dependency {n}"
    if (n.toString.splitOn "CheckedGRH").length > 1 then checkedGrh := checkedGrh.insert n
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throwError "Unexpected raw kernel axiom {n}"
      axioms := axioms.insert n
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
    todo := todo ++ ci.type.getUsedConstants
    if let some value := ci.value? (allowOpaque := true) then
      todo := todo ++ value.getUsedConstants
  if seen.contains `ChenSections.manuscript_grh then throwError "Unchecked legacy GRH reached"
  unless checkedGrh.toArray.size == 1 && checkedGrh.contains `Section4Integration.CheckedGRH.manuscript_grh do
    throwError "Expected exactly the genuine CheckedGRH theorem, found {checkedGrh.toArray}"
  unless axioms.toArray.size == 3 do throwError "Expected exactly three whitelisted axioms"
  logInfo m!"RAW_KERNEL_CLOSURE roots={roots.size} total={seen.toArray.size} axioms={axioms.toArray.qsort Name.lt} checked_grh_count={checkedGrh.toArray.size}"
  logInfo m!"REACHABLE_CHECKED_GRH Section4Integration.CheckedGRH.manuscript_grh"
  logInfo m!"UNSAFE_PARTIAL_REACHABLE 0"
  logInfo m!"ORDINARY_32_ONLY: triples and full Section4 remain unpaid"
  logInfo m!"COMPLETED_CELLS_ADDED 0"
