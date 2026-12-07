import Section4Integration.FirstCellOrdinarySource
import Lean.Util.CollectAxioms

open Lean Elab Command Meta
open Section4Integration.FirstCellOrdinarySource

/- Check every declaration owned by this module, including private/generated
helpers, and check all its axiom dependencies transitively. -/
run_cmd do
  let env ← getEnv
  let modName := `Section4Integration.FirstCellOrdinarySource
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

