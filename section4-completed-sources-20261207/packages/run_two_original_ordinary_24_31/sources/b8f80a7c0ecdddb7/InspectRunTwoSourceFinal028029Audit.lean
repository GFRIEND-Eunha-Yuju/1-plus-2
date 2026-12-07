import AuditRunTwoSourceFinal028029
import Lean.Util.CollectAxioms
set_option Elab.async false
open Lean Elab Command
private theorem audit_marker : True := True.intro
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for modName in #[`Section4.RunTwoLateMoment28, `Section4Integration.RunTwoCell28, `Section4Integration.RunTwoSourceCell028, `Section4.RunTwoLateMoment29, `Section4Integration.RunTwoCell29, `Section4Integration.RunTwoSourceCell029, `AuditRunTwoSourceFinal028029] do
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
