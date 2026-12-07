import Section4Integration.Run1Q1ConductorRational
import Section4Integration.Run1Q2ConductorRational
import Section4Integration.Run1Q3ConductorRational
import Section4Integration.Run1Q4ConductorRational
import Section4Integration.Run1QRestSquareRows
import Section4Integration.Run1RConductorRational
import Section4Integration.Run1PairSquareRows
import Section4Integration.Run1Pair1CandidateParams
import Section4Integration.Run1Pair1Rows00
import Section4Integration.Run1Pair1Rows01
import Section4Integration.Run1Pair1Rows02
import Section4Integration.Run1Pair1Rows03
import Section4Integration.Run1Pair1Rows04
import Section4Integration.Run1Pair1Rows05
import Section4Integration.Run1Pair1Rows06
import Section4Integration.Run1Pair1Rows07
import Section4Integration.Run1Pair1Rows08
import Section4Integration.Run1Pair1Rows09
import Section4Integration.Run1Pair1Rows10
import Section4Integration.Run1Pair1Total
import Section4Integration.Run1Pair2CandidateParams
import Section4Integration.Run1Pair2Rows00
import Section4Integration.Run1Pair2Rows01
import Section4Integration.Run1Pair2Rows02
import Section4Integration.Run1Pair2Rows03
import Section4Integration.Run1Pair2Rows04
import Section4Integration.Run1Pair2Rows05
import Section4Integration.Run1Pair2Rows06
import Section4Integration.Run1Pair2Rows07
import Section4Integration.Run1Pair2Rows08
import Section4Integration.Run1Pair2Total
import Section4Integration.Run1Pair3CandidateParams
import Section4Integration.Run1Pair3Rows00
import Section4Integration.Run1Pair3Rows01
import Section4Integration.Run1Pair3Rows02
import Section4Integration.Run1Pair3Rows03
import Section4Integration.Run1Pair3Rows04
import Section4Integration.Run1Pair3Rows05
import Section4Integration.Run1Pair3Rows06
import Section4Integration.Run1Pair3Rows07
import Section4Integration.Run1Pair3Rows08
import Section4Integration.Run1Pair3Total
import Section4Integration.Run1Pair4CandidateParams
import Section4Integration.Run1Pair4Rows00
import Section4Integration.Run1Pair4Rows01
import Section4Integration.Run1Pair4Rows02
import Section4Integration.Run1Pair4Rows03
import Section4Integration.Run1Pair4Rows04
import Section4Integration.Run1Pair4Rows05
import Section4Integration.Run1Pair4Rows06
import Section4Integration.Run1Pair4Rows07
import Section4Integration.Run1Pair4Rows08
import Section4Integration.Run1Pair4Total
import Section4Integration.Run1PairSquareBudget
import Lean.Util.CollectAxioms
set_option Elab.async false
open Lean Elab Command

def auditedRun1PairSquareGroupModules : List Lean.Name := [
    `Section4Integration.Run1Q1ConductorRational,
    `Section4Integration.Run1Q2ConductorRational,
    `Section4Integration.Run1Q3ConductorRational,
    `Section4Integration.Run1Q4ConductorRational,
    `Section4Integration.Run1QRestSquareRows,
    `Section4Integration.Run1RConductorRational,
    `Section4Integration.Run1PairSquareRows,
    `Section4Integration.Run1Pair1CandidateParams,
    `Section4Integration.Run1Pair1Rows00,
    `Section4Integration.Run1Pair1Rows01,
    `Section4Integration.Run1Pair1Rows02,
    `Section4Integration.Run1Pair1Rows03,
    `Section4Integration.Run1Pair1Rows04,
    `Section4Integration.Run1Pair1Rows05,
    `Section4Integration.Run1Pair1Rows06,
    `Section4Integration.Run1Pair1Rows07,
    `Section4Integration.Run1Pair1Rows08,
    `Section4Integration.Run1Pair1Rows09,
    `Section4Integration.Run1Pair1Rows10,
    `Section4Integration.Run1Pair1Total,
    `Section4Integration.Run1Pair2CandidateParams,
    `Section4Integration.Run1Pair2Rows00,
    `Section4Integration.Run1Pair2Rows01,
    `Section4Integration.Run1Pair2Rows02,
    `Section4Integration.Run1Pair2Rows03,
    `Section4Integration.Run1Pair2Rows04,
    `Section4Integration.Run1Pair2Rows05,
    `Section4Integration.Run1Pair2Rows06,
    `Section4Integration.Run1Pair2Rows07,
    `Section4Integration.Run1Pair2Rows08,
    `Section4Integration.Run1Pair2Total,
    `Section4Integration.Run1Pair3CandidateParams,
    `Section4Integration.Run1Pair3Rows00,
    `Section4Integration.Run1Pair3Rows01,
    `Section4Integration.Run1Pair3Rows02,
    `Section4Integration.Run1Pair3Rows03,
    `Section4Integration.Run1Pair3Rows04,
    `Section4Integration.Run1Pair3Rows05,
    `Section4Integration.Run1Pair3Rows06,
    `Section4Integration.Run1Pair3Rows07,
    `Section4Integration.Run1Pair3Rows08,
    `Section4Integration.Run1Pair3Total,
    `Section4Integration.Run1Pair4CandidateParams,
    `Section4Integration.Run1Pair4Rows00,
    `Section4Integration.Run1Pair4Rows01,
    `Section4Integration.Run1Pair4Rows02,
    `Section4Integration.Run1Pair4Rows03,
    `Section4Integration.Run1Pair4Rows04,
    `Section4Integration.Run1Pair4Rows05,
    `Section4Integration.Run1Pair4Rows06,
    `Section4Integration.Run1Pair4Rows07,
    `Section4Integration.Run1Pair4Rows08,
    `Section4Integration.Run1Pair4Total,
    `Section4Integration.Run1PairSquareBudget]
private theorem auditPrivateAnchor : True := True.intro

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for modName in auditedRun1PairSquareGroupModules do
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
