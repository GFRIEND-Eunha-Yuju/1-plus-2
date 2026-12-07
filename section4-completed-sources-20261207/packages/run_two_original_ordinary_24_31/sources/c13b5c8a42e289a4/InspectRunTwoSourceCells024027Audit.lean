import AuditRunTwoSourceCells024027
import Lean.Util.CollectAxioms
set_option Elab.async false
open Lean Elab Command
private theorem audit_marker : True := True.intro
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for modName in #[`Section4Integration.RunTwoZ72ActualAlgebra, `Section4Integration.RunTwoZ74ActualAlgebra, `Section4Integration.RunTwoZ72Middle, `Section4Integration.RunTwoZ74Middle, `Section4Integration.RunTwoPrime89Scalar49, `Section4Integration.RunTwoPrime97Scalar49, `Section4Integration.RunTwoPrime101Scalar49, `Section4Integration.RunTwoTwentyThreeFiniteCell024Data, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk00, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk01, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk02, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk03, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk04, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk05, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk06, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk07, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk08, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk09, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk10, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk11, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk12, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk13, `Section4Integration.RunTwoTwentyThreeFiniteCell024Chunk14, `Section4Integration.RunTwoTwentyThreeFiniteCell024, `Section4Integration.RunTwoTwentyThreeFiniteCell025Data, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk00, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk01, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk02, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk03, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk04, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk05, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk06, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk07, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk08, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk09, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk10, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk11, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk12, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk13, `Section4Integration.RunTwoTwentyThreeFiniteCell025Chunk14, `Section4Integration.RunTwoTwentyThreeFiniteCell025, `Section4Integration.RunTwoTwentyThreeFiniteCell026Data, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk00, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk01, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk02, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk03, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk04, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk05, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk06, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk07, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk08, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk09, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk10, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk11, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk12, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk13, `Section4Integration.RunTwoTwentyThreeFiniteCell026Chunk14, `Section4Integration.RunTwoTwentyThreeFiniteCell026, `Section4Integration.RunTwoTwentyThreeFiniteCell027Data, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk00, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk01, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk02, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk03, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk04, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk05, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk06, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk07, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk08, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk09, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk10, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk11, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk12, `Section4Integration.RunTwoTwentyThreeFiniteCell027Chunk13, `Section4Integration.RunTwoTwentyThreeFiniteCell027, `Section4.RunTwoLateWord266, `Section4.RunTwoLateWord267, `Section4.RunTwoLateWord268, `Section4.RunTwoLateWord269, `Section4.RunTwoLateWord270, `Section4.RunTwoLateWord271, `Section4.RunTwoLateWord272, `Section4.RunTwoLateWord273, `Section4.RunTwoLateWord274, `Section4.RunTwoLateWord275, `Section4.RunTwoLateWord276, `Section4.RunTwoLateEndpoints266276, `Section4.RunTwoMoments266, `Section4.RunTwoMoments267, `Section4.RunTwoMoments268, `Section4.RunTwoMoments269, `Section4.RunTwoMoments270, `Section4.RunTwoMoments271, `Section4.RunTwoMoments272, `Section4.RunTwoMoments273, `Section4.RunTwoMoments274, `Section4.RunTwoMoments275, `Section4.RunTwoMoments276, `Section4Integration.RunTwoActualEarly24, `Section4.RunTwoLateWindow24, `Section4.RunTwoLateMoment24, `Section4Integration.RunTwoCell24, `Section4Integration.RunTwoSourceCell024, `Section4Integration.RunTwoActualEarly25, `Section4.RunTwoLateWindow25, `Section4.RunTwoLateMoment25, `Section4Integration.RunTwoCell25, `Section4Integration.RunTwoSourceCell025, `Section4Integration.RunTwoActualEarly26, `Section4.RunTwoLateWindow26, `Section4.RunTwoLateMoment26, `Section4Integration.RunTwoCell26, `Section4Integration.RunTwoSourceCell026, `Section4Integration.RunTwoActualEarly27, `Section4.RunTwoLateWindow27, `Section4.RunTwoLateMoment27, `Section4Integration.RunTwoCell27, `Section4Integration.RunTwoSourceCell027, `AuditRunTwoSourceCells024027] do
    let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
    let mut count : Nat := 0
    for (name, info) in env.constants.toList do
      if env.getModuleIdxFor? name == some idx then
        match info with
        | .axiomInfo _ => throwError "Unproved owned axiom {name}"
        | _ => pure ()
        if info.isUnsafe || info.isPartial then
          let .str base "_unsafe_rec" := name | throwError "Non-codegen unsafe declaration {name}"
          let some baseInfo := env.find? base | throwError "Codegen base missing {name}"
          unless (env.getModuleIdxFor? base == some idx) && !baseInfo.isUnsafe && !baseInfo.isPartial do
            throwError "Codegen base not safe and owned {name}"
          unless info.type == baseInfo.type && info.levelParams == baseInfo.levelParams do
            throwError "Codegen type or universes differ from safe base {name}"
          logInfo m!"AUDITED_RUNTIME_CODEGEN {name} SAFE_BASE {base}"
        else
          let valueRefs := match info with
            | .defnInfo v => v.value.getUsedConstants
            | .thmInfo v => v.value.getUsedConstants
            | .opaqueInfo v => v.value.getUsedConstants
            | _ => #[]
          for dep in info.type.getUsedConstants ++ valueRefs do
            if let some depInfo := env.find? dep then
              if depInfo.isUnsafe || depInfo.isPartial then
                throwError "Safe kernel declaration uses unsafe/partial dependency {name}: {dep}"
        let deps ← collectAxioms name
        unless deps.all (allowed.contains ·) do throwError "Forbidden axioms {name}: {deps}"
        logInfo m!"OWNED_DECL {modName} {name} {deps}"
        count := count + 1
    if count == 0 then throwError "Empty ownership set {modName}"
    logInfo m!"OWNED_DONE {modName} {count}"

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if (env.getModuleIdxFor? name).isNone then
      match info with
      | .axiomInfo _ => throwError "Unproved inspector declaration {name}"
      | _ => pure ()
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial inspector {name}"
      let deps ← collectAxioms name
      unless deps.all (allowed.contains ·) do throwError "Forbidden inspector axioms {name}: {deps}"
      logInfo m!"INSPECTOR_OWNED_DECL {name} {deps}"
      count := count + 1
  if count == 0 then throwError "Missing inspector marker"
  logInfo m!"INSPECTOR_CURRENT_OWNED_DONE {count}"
