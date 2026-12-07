import Section4Integration.RunOneZ68SourceCrossing
import AuditRunOneCutoffWindows
import Lean.Util.CollectAxioms
open Lean Elab Command Meta
set_option Elab.async false
run_cmd do
  let env := (← getEnv).setExporting false
  let modName := `Section4Integration.RunOneZ68SourceCrossing
  let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
  let names := env.constants.fold (init := #[]) fun ns n _ =>
    if env.getModuleIdxFor? n == some idx then ns.push n else ns
  if names.isEmpty then throwError "Empty module {modName}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in names.qsort Name.lt do
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do
      throwError "Unapproved transitive axioms {n}: {deps}"
    match env.find? n with
    | some (.axiomInfo _) => throwError "New axiom declaration {n}"
    | _ => pure ()
    logInfo m!"AUDITED_DECL {n} {deps}"
  logInfo m!"MODULE_AUDIT_COUNT {modName} {names.size}"
