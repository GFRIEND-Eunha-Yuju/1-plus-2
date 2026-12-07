import Section4Integration.Run1RMomentCertificates
import Section4Integration.Run1RScalarExpressions
import Section4Integration.Run1R0ScalarCertificates
import Section4Integration.Run1R0MomentRational
import AuditRun1R
import Lean.Util.CollectAxioms
set_option Elab.async false
open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for modName in auditedRun1RModules ++ [`AuditRun1R] do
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
