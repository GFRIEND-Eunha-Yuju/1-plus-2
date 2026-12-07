import AuditSignedProductionCharacters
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
  let mut roots : Array Name := #[]
  for modName in #[`SignedProductionCharacters, `AuditSignedProductionCharacters] do
    let some idx := env.getModuleIdx? modName | throwError "Missing owned module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    if names.isEmpty then throwError "Empty owned module {modName}"
    let mut privateCount : Nat := 0
    for n in names.qsort Name.lt do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      match ci with
      | .axiomInfo _ => throwError "New owned axiom {n}"
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then throwError "Owned unsafe/partial {n}"
      if n.toString.startsWith "_private." then privateCount := privateCount + 1
      let deps ← collectAxioms n
      unless deps.all (allowed.contains ·) do throwError "Unapproved recursive axiom {n}: {deps}"
      logInfo m!"IMPORTED_OWNED_DECL {modName} {n} {deps}"
      roots := roots.push n
    logInfo m!"IMPORTED_OWNED_SUMMARY {modName} total={names.size} private={privateCount} new_axioms=0 unsafe_partial=0 exporting=false"
  let self := env.constants.fold (init := #[]) fun ns n _ =>
    if (env.getModuleIdxFor? n).isNone then ns.push n else ns
  for n in self.qsort Name.lt do
    let some ci := env.find? n | throwError "Missing audit declaration {n}"
    match ci with
    | .axiomInfo _ => throwError "New audit axiom {n}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then throwError "Audit unsafe/partial {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do throwError "Unapproved audit axiom {n}: {deps}"
    logInfo m!"SELF_OWNED_DECL {n} {deps}"
    roots := roots.push n
  logInfo m!"SELF_OWNED_COUNT {self.size}"
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut rawAxioms : NameSet := {}
  let mut checkedGrh : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing raw kernel dependency {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Raw unsafe/partial {n}"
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
  logInfo m!"RAW_KERNEL_CLOSURE roots={roots.size} total={seen.toArray.size} axioms={rawAxioms.toArray.qsort Name.lt} checked_grh_count={checkedGrh.toArray.size} unsafe_partial=0"
  for n in checkedGrh.toArray.qsort Name.lt do logInfo m!"REACHABLE_CHECKED_GRH {n}"

#check Section4Integration.SignedProductionCharacters.paper_normalized_le_principal_nonprincipal
#print axioms Section4Integration.SignedProductionCharacters.paper_normalized_le_principal_nonprincipal
