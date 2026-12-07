import PrincipalCell2G3ColumnData
import PrincipalCell2G3ColumnBlock0000
import PrincipalCell2G3ColumnBlock0032
import PrincipalCell2G3ColumnBlock0064
import PrincipalCell2G3ColumnBlock0096
import PrincipalCell2G3ColumnBlock0128
import PrincipalCell2G3Column
import PrincipalCell2G3Actual
import PrincipalCell2G2ColumnData
import PrincipalCell2G2ColumnBlock0000
import PrincipalCell2G2ColumnBlock0032
import PrincipalCell2G2ColumnBlock0064
import PrincipalCell2G2ColumnBlock0096
import PrincipalCell2G2ColumnBlock0128
import PrincipalCell2G2Column
import PrincipalCell2G2Actual
import PrincipalCell2Continuation
import Lean.Util.CollectAxioms
open Lean Elab Command Meta
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut ownedRoots : Array Name := #[]
  for modName in #[`PrincipalCell2G3ColumnData, `PrincipalCell2G3ColumnBlock0000, `PrincipalCell2G3ColumnBlock0032, `PrincipalCell2G3ColumnBlock0064, `PrincipalCell2G3ColumnBlock0096, `PrincipalCell2G3ColumnBlock0128, `PrincipalCell2G3Column, `PrincipalCell2G3Actual, `PrincipalCell2G2ColumnData, `PrincipalCell2G2ColumnBlock0000, `PrincipalCell2G2ColumnBlock0032, `PrincipalCell2G2ColumnBlock0064, `PrincipalCell2G2ColumnBlock0096, `PrincipalCell2G2ColumnBlock0128, `PrincipalCell2G2Column, `PrincipalCell2G2Actual, `PrincipalCell2Continuation] do
    let some idx := env.getModuleIdx? modName | throwError "Missing owned module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    let mut privateCount : Nat := 0
    for n in names.qsort Name.lt do
      let some ci := env.find? n | throwError "Missing stored declaration {n}"
      match ci with
      | .axiomInfo _ => throwError "New owned axiom {n}"
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then throwError "Owned unsafe/partial {n}"
      if n.toString.startsWith "_private." then privateCount := privateCount + 1
      let deps ← collectAxioms n
      unless deps.all (allowed.contains ·) do throwError "Unapproved recursive axiom {n}: {deps}"
      logInfo m!"IMPORTED_OWNED_DECL {modName} {n} {deps}"
      ownedRoots := ownedRoots.push n
    logInfo m!"IMPORTED_OWNED_SUMMARY {modName} total={names.size} private={privateCount} new_axioms=0 unsafe_partial=0 exporting=false"
  let own := env.constants.fold (init := #[]) fun ns n _ =>
    if (env.getModuleIdxFor? n).isNone then ns.push n else ns
  for n in own.qsort Name.lt do
    let some ci := env.find? n | throwError "Missing audit self {n}"
    match ci with
    | .axiomInfo _ => throwError "New self axiom {n}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe self {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do throwError "Unapproved self axiom {n}"
    logInfo m!"SELF_OWNED_DECL {n} {deps}"
    ownedRoots := ownedRoots.push n
  logInfo m!"SELF_OWNED_COUNT {own.size}"
  let mut todo := ownedRoots
  let mut seen : NameSet := {}
  let mut rawAxioms : NameSet := {}
  let mut checkedGrh : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing raw kernel dependency {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Raw graph unsafe/partial {n}"
    if n == `ChenSections.manuscript_grh then throwError "Legacy GRH"
    if (n.toString.splitOn "CheckedGRH").length > 1 then checkedGrh := checkedGrh.insert n
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throwError "Unapproved raw axiom {n}"
      rawAxioms := rawAxioms.insert n
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
    todo := todo ++ ci.type.getUsedConstants
    if let some value := ci.value? (allowOpaque := true) then todo := todo ++ value.getUsedConstants
  logInfo m!"RAW_KERNEL_CLOSURE roots={ownedRoots.size} total={seen.toArray.size} axioms={rawAxioms.toArray.qsort Name.lt} checked_grh_count={checkedGrh.toArray.size} unsafe_partial=0"
  for n in checkedGrh.toArray.qsort Name.lt do logInfo m!"REACHABLE_CHECKED_GRH {n}"

#check PrincipalCell2G2Column.boundary_checked
#print axioms PrincipalCell2G2Column.boundary_checked

#check PrincipalCell2G2Column.column_upper
#print axioms PrincipalCell2G2Column.column_upper

#check PrincipalCell2G3Column.boundary_checked
#print axioms PrincipalCell2G3Column.boundary_checked

#check PrincipalCell2G3Column.column_upper
#print axioms PrincipalCell2G3Column.column_upper

#check PrincipalCell2G2Actual.actual_column_le
#print axioms PrincipalCell2G2Actual.actual_column_le

#check PrincipalCell2G2Actual.groupPrincipal_div_le
#print axioms PrincipalCell2G2Actual.groupPrincipal_div_le

#check PrincipalCell2G2Actual.normalized_group_le_case
#print axioms PrincipalCell2G2Actual.normalized_group_le_case

#check PrincipalCell2G2Actual.normalized_group_le
#print axioms PrincipalCell2G2Actual.normalized_group_le

#check PrincipalCell2G2Actual.fullCellCap_exact
#print axioms PrincipalCell2G2Actual.fullCellCap_exact

#check PrincipalCell2G3Actual.actual_column_le
#print axioms PrincipalCell2G3Actual.actual_column_le

#check PrincipalCell2G3Actual.groupPrincipal_div_le
#print axioms PrincipalCell2G3Actual.groupPrincipal_div_le

#check PrincipalCell2G3Actual.normalized_group_le_case
#print axioms PrincipalCell2G3Actual.normalized_group_le_case

#check PrincipalCell2G3Actual.normalized_group_le
#print axioms PrincipalCell2G3Actual.normalized_group_le

#check PrincipalCell2G3Actual.fullCellCap_exact
#print axioms PrincipalCell2G3Actual.fullCellCap_exact

#check PrincipalCell2Continuation.principal_split
#print axioms PrincipalCell2Continuation.principal_split

#check PrincipalCell2Continuation.normalized_principal_le_unpaid_plus_paid
#print axioms PrincipalCell2Continuation.normalized_principal_le_unpaid_plus_paid

#check PrincipalCell2Continuation.paidCap_exact
#print axioms PrincipalCell2Continuation.paidCap_exact

#check PrincipalCell2Continuation.remainingAllowance_exact
#print axioms PrincipalCell2Continuation.remainingAllowance_exact

#check PrincipalCell2Continuation.remainingAllowance_pos
#print axioms PrincipalCell2Continuation.remainingAllowance_pos
