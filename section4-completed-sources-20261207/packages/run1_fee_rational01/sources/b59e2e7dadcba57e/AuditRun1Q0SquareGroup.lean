import Section4Integration.Run1FeeRational
import Section4Integration.Run1SquareFeeRational
import Section4Integration.Run1Q0ConductorRational
import Section4Integration.Run1Q0SquareRows
import Section4Integration.Run1Q0SquareRows00
import Section4Integration.Run1Q0SquareRows01
import Section4Integration.Run1Q0SquareRows02
import Section4Integration.Run1Q0SquareRows03
import Section4Integration.Run1Q0SquareRows04
import Section4Integration.Run1Q0SquareRows05
import Section4Integration.Run1Q0SquareRows06
import Section4Integration.Run1Q0SquareRows07
import Section4Integration.Run1Q0SquareRows08
import Section4Integration.Run1Q0SquareRows09
import Section4Integration.Run1Q0SquareRows10
import Section4Integration.Run1Q0SquareTotal
import Section4Integration.Run1Q0SquareBudget
import Lean.Util.CollectAxioms
set_option Elab.async false
open Lean Elab Command

def auditedRun1Q0SquareGroupModules : List Lean.Name := [
    `Section4Integration.Run1FeeRational,
    `Section4Integration.Run1SquareFeeRational,
    `Section4Integration.Run1Q0ConductorRational,
    `Section4Integration.Run1Q0SquareRows,
    `Section4Integration.Run1Q0SquareRows00,
    `Section4Integration.Run1Q0SquareRows01,
    `Section4Integration.Run1Q0SquareRows02,
    `Section4Integration.Run1Q0SquareRows03,
    `Section4Integration.Run1Q0SquareRows04,
    `Section4Integration.Run1Q0SquareRows05,
    `Section4Integration.Run1Q0SquareRows06,
    `Section4Integration.Run1Q0SquareRows07,
    `Section4Integration.Run1Q0SquareRows08,
    `Section4Integration.Run1Q0SquareRows09,
    `Section4Integration.Run1Q0SquareRows10,
    `Section4Integration.Run1Q0SquareTotal,
    `Section4Integration.Run1Q0SquareBudget]
private theorem auditPrivateAnchor : True := True.intro

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for modName in auditedRun1Q0SquareGroupModules do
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
