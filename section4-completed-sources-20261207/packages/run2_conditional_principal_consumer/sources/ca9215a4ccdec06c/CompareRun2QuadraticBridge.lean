import Lean
open Lean
-- Diagnostic interface comparison only. No original theorem is introduced or weakened.
def readBridge (root : String) : IO ModuleData := do
  let file : System.FilePath := root ++ "/Section4Integration/OrdinaryQuadraticChecked.olean"
  let (data, _) ← readModuleData file
  -- Both exact bridge files must be legacy single-part modules; refuse rather
  -- than silently omit split-module private declarations.
  if data.isModule then throw (IO.userError "Unexpected split-module bridge")
  unless data.constNames == data.constants.map (·.name) do
    throw (IO.userError "Bridge constNames mismatch")
  return data
def main : IO UInt32 := do
  let old ← readBridge "/data1/home/zhuty/section4_zenodo_24603388_20261204/work/jj-controller-20261204/thirdcell-ordinary-source/attempt01/lib"
  let canon ← readBridge "/data1/home/zhuty/section4_zenodo_24603388_20261204/work/jj-controller-20261204/run1-ordinary-canonical01/formal03/lib"
  let mut selected : Std.HashMap Name ConstantInfo := {}
  for c in canon.constants do selected := selected.insert c.name c
  let mut changed : Array String := #[]
  let mut bad : Array String := #[]
  for c in old.constants do
    match selected[c.name]? with
    | none => bad := bad.push s!"missing:{c.name}"
    | some d =>
      if c != d then
        if c.isTheorem && d.isTheorem && c.type == d.type && c.levelParams == d.levelParams then
          changed := changed.push c.name.toString
        else bad := bad.push s!"incompatible:{c.name}"
  for c in canon.constants do
    if c.isUnsafe || c.isPartial then bad := bad.push s!"unsafe/partial:{c.name}"
    match c with
    | .axiomInfo _ => bad := bad.push s!"axiom:{c.name}"
    | _ => pure ()
  let oldNames := old.constants.map (·.name)
  let added := canon.constants.filter fun c => !oldNames.contains c.name
  let expectedAdded := #[`Zeta23.ThmE.parity.eq_1]
  let exactAdded := added.map (·.name) == expectedAdded && added.all (·.isTheorem)
  let migratedImports := old.imports.map fun i =>
    if i.module == `ChenSections.CheckedUpstream then
      { i with module := `Section4Integration.CheckedGRH }
    else i
  let exactImportMigration := (old.imports.filter (·.module == `ChenSections.CheckedUpstream)).size == 1
  let compatibleImports := exactImportMigration && migratedImports == canon.imports
  let expectedChanged := #[
    "Section4Integration.OrdinaryQuadraticChecked.quadratic_zero_mass_summable_and_le",
    "Section4Integration.OrdinaryQuadraticChecked.weightedPsi_quadratic_principal_le",
    "Section4Integration.OrdinaryQuadraticChecked.weightedPsi_quadratic_nonprincipal_le",
    "Section4Integration.OrdinaryQuadraticChecked.quadraticNumerator_explicit_formula",
    "Section4Integration.OrdinaryQuadraticChecked.quadratic_poisson_hasSum"]
  let sameNames := old.constNames.all canon.constNames.contains && canon.constants.size == old.constants.size + 1
  let exactProofChanges := changed == expectedChanged
  let ok := bad.isEmpty && sameNames && exactAdded && compatibleImports && exactProofChanges
  IO.println (Json.mkObj [("status",toJson (if ok then "PASS_EXACT_OLD_INTERFACE_CANONICAL_MIGRATION" else "FAIL")),("old_count",toJson old.constants.size),("selected_count",toJson canon.constants.size),("same_imports",toJson (old.imports == canon.imports)),("same_names",toJson sameNames),("exact_import_migration",toJson compatibleImports),("exact_added_theorem",toJson exactAdded),("exact_proof_changes",toJson exactProofChanges),("changed_proof_bodies_same_type_and_levels",toJson changed),("bad",toJson bad),("coverage_added",toJson (0 : Nat))]).compress
  return if ok then 0 else 3
