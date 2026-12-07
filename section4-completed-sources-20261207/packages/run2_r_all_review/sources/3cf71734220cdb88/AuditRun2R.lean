import Section4Integration.Run2RMomentCertificates
import Section4Integration.Run2RScalarExpressions
import Section4Integration.Run2R0ScalarCertificates
import Section4Integration.Run2R1ScalarCertificates
import Section4Integration.Run2R2ScalarCertificates
import Section4Integration.Run2R3ScalarCertificates
import Section4Integration.Run2R4ScalarCertificates
import Section4Integration.Run2RMomentRational
import Lean.Util.CollectAxioms
set_option Elab.async false
open Lean Elab Command

def auditedRun2RModules : List Lean.Name := [
    `Section4Integration.Run2RMomentCertificates,
    `Section4Integration.Run2RScalarExpressions,
    `Section4Integration.Run2R0ScalarCertificates,
    `Section4Integration.Run2R1ScalarCertificates,
    `Section4Integration.Run2R2ScalarCertificates,
    `Section4Integration.Run2R3ScalarCertificates,
    `Section4Integration.Run2R4ScalarCertificates,
    `Section4Integration.Run2RMomentRational]
private theorem auditPrivateAnchor : True := True.intro

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for modName in auditedRun2RModules do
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
      logInfo m!"AUDITED_DECL {modName} {n} {deps}"
    logInfo m!"AUDITED_COUNT {modName} {names.size}"
  let names := env.constants.fold (init := #[]) fun ns n _ =>
    if (env.getModuleIdxFor? n).isNone then ns.push n else ns
  for n in names.qsort Name.lt do
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do throwError "Unapproved audit axioms {n}: {deps}"
    logInfo m!"AUDITED_SELF_DECL {n} {deps}"
  logInfo m!"AUDITED_SELF_COUNT {names.size}"
