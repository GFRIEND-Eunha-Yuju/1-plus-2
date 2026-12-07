import InspectRun1CoarseG3Actual24435
import Lean.Util.CollectAxioms
open Lean Elab Command Meta
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut ownedRoots : Array Name := #[]
  for modName in #[`TripleRun1CoarseG3Actual435, `AuditRun1CoarseG3Actual24435, `InspectRun1CoarseG3Actual24435] do
    let some idx := env.getModuleIdx? modName
      | throwError "Missing required module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    ownedRoots := ownedRoots ++ names
    let mut privateCount : Nat := 0
    for n in names.qsort Name.lt do
      let some ci := env.find? n | throwError "Missing declaration {n}"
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
  -- Independently walk actual kernel declaration bodies, not just cached axiom metadata.
  let mut todo := ownedRoots
  let mut seen : NameSet := {}
  let mut rawAxioms : NameSet := {}
  let mut checkedGrh : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n
      | throwError "Missing raw kernel dependency {n}"
    if (n.toString.splitOn "CheckedGRH").length > 1 then
      checkedGrh := checkedGrh.insert n
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do
        throwError "Non-whitelisted raw kernel axiom {n}"
      rawAxioms := rawAxioms.insert n
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
    todo := todo ++ ci.type.getUsedConstants
    if let some value := ci.value? (allowOpaque := true) then
      todo := todo ++ value.getUsedConstants
  logInfo m!"RAW_KERNEL_CLOSURE total={seen.toArray.size} axioms={rawAxioms.toArray.qsort Name.lt} checked_grh_count={checkedGrh.toArray.size}"
  for n in checkedGrh.toArray.qsort Name.lt do
    logInfo m!"REACHABLE_CHECKED_GRH {n} (preserved)"

#check TripleRun1CoarseG3Actual435.actual_column_le
#print axioms TripleRun1CoarseG3Actual435.actual_column_le
#check TripleRun1CoarseG3Actual435.caseCap_exact
#print axioms TripleRun1CoarseG3Actual435.caseCap_exact
#check TripleRun1CoarseG3Actual435.retainedEnvelope_ratio_le
#print axioms TripleRun1CoarseG3Actual435.retainedEnvelope_ratio_le
#check TripleRun1CoarseG3Actual435.groupPrincipal_div_le
#print axioms TripleRun1CoarseG3Actual435.groupPrincipal_div_le
#check TripleRun1CoarseG3Actual435.normalized_group_principal_le_case
#print axioms TripleRun1CoarseG3Actual435.normalized_group_principal_le_case
#check TripleRun1CoarseG3Actual435.normalized_group_principal_le
#print axioms TripleRun1CoarseG3Actual435.normalized_group_principal_le
