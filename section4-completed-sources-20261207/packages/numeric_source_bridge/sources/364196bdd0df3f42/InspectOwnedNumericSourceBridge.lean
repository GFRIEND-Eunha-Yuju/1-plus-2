import AuditNumericSourceBridge
import Lean.Util.CollectAxioms
open Lean Elab Command Meta
set_option Elab.async false
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for modName in #[`Section4Integration.OrdinarySourceParameters, `Section4Integration.ParametricSourceTriples, `Section4Integration.CubicSourceTriples, `Section4Integration.ClassifiedSourceTriples, `Section4Integration.PaperNormalizedAssembly, `Section4Integration.PaperSignedSmoothing, `Section4Integration.NumericSourceBridge, `AuditNumericSourceBridge] do
    let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    if modName != `AuditNumericSourceBridge && names.isEmpty then throwError "Empty module {modName}"
    for n in names.qsort Name.lt do
      let deps ← collectAxioms n
      unless deps.all (allowed.contains ·) do
        throwError "Unapproved transitive axioms {n}: {deps}"
      match env.find? n with
      | some (.axiomInfo _) => throwError "New axiom declaration {n}"
      | _ => pure ()
      logInfo m!"IMPORTED_OWNED_DECL {modName} {n} {deps}"
    logInfo m!"IMPORTED_OWNED_AUDIT_COUNT {modName} {names.size}"
