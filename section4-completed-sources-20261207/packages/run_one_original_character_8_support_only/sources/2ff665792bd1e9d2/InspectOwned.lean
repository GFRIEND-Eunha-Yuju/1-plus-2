import Section4Integration.Run8Corrections
import Section4Integration.Run8EnvelopeTransfer
import Section4Integration.Run8GateSingleton
import Section4Integration.Run8KernelBinding
import Section4Integration.Run8ParameterBridge
import Section4Integration.Run8Prefactor
import Section4Integration.Run8PrimeSupport
import Section4Integration.Run8RectangleCap
import Section4Integration.Run8SourceSingleton
import Lean.Util.CollectAxioms
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`Section4Integration.Run8Corrections, `Section4Integration.Run8EnvelopeTransfer, `Section4Integration.Run8GateSingleton, `Section4Integration.Run8KernelBinding, `Section4Integration.Run8ParameterBridge, `Section4Integration.Run8Prefactor, `Section4Integration.Run8PrimeSupport, `Section4Integration.Run8RectangleCap, `Section4Integration.Run8SourceSingleton]
  let expectedAux : Array Name := #[]
  let mut logical : Array Name := #[]
  let mut owned : Array Name := #[]
  let mut auxiliary : Array Name := #[]
  let mut grouped : Std.HashMap ModuleIdx (Array Name) := {}
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
    grouped := grouped.insert idx #[]
  grouped := env.constants.fold (init := grouped) fun groups n _ =>
    match env.getModuleIdxFor? n with
    | none => groups
    | some idx => match groups[idx]? with
      | none => groups
      | some ns => groups.insert idx (ns.push n)
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
    let some names := grouped[idx]? | throwError "Missing group {modName}"
    if names.isEmpty then throwError "Empty owned module {modName}"
    for n in names.qsort Name.lt do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      match ci with
      | .axiomInfo _ => throwError "Owned axiom {n}"
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then
        unless expectedAux.contains n do throwError "Unlisted unsafe/partial owned {n}"
        let .str parent "_unsafe_rec" := n | throwError "Not a recursion auxiliary {n}"
        let .defnInfo aux := ci | throwError "Auxiliary is not a definition {n}"
        unless aux.safety == .partial do throwError "Unexpected auxiliary safety {n}"
        let some base := env.find? parent | throwError "Missing safe original {parent}"
        let .defnInfo safe := base | throwError "Original is not a definition {parent}"
        unless safe.safety == .safe do throwError "Original not safe {parent}"
        unless ci.type == base.type && ci.levelParams == base.levelParams do
          throwError "Auxiliary signature mismatch {n}"
        unless env.getModuleIdxFor? parent == some idx do throwError "Original module mismatch {n}"
        auxiliary := auxiliary.push n
        logInfo m!"COMPILER_AUXILIARY {modName} {n} parent={parent} partial=true safeOriginal=true sameSignature=true sameModule=true"
      else
        let deps ← collectAxioms n
        unless deps.all (allowed.contains ·) do throwError "Unapproved axioms {n}: {deps}"
        logical := logical.push n
        logInfo m!"STORED_DECL {modName} {n} {deps}"
    owned := owned ++ names
    logInfo m!"STORED_COUNT {modName} {names.size}"
  unless auxiliary.size == expectedAux.size && expectedAux.all (auxiliary.contains ·) do
    throwError "Incomplete auxiliary inventory {auxiliary}"
  let mut todo := logical
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing transitive constant {n}"
    if ci.isUnsafe || ci.isPartial then
      throwError "Unsafe/partial reachable in logical type or stored body {n}"
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ => axs := axs.insert n
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.all.toArray ++ v.ctors.toArray
    | .ctorInfo v => todo := todo.push v.induct
    | .recInfo v =>
      todo := todo ++ v.all.toArray
      for rule in v.rules do
        todo := todo ++ rule.rhs.getUsedConstants
        todo := todo.push rule.ctor
    | _ => pure ()
  unless auxiliary.all (fun n => !seen.contains n) do throwError "Auxiliary reachable from logic"
  logInfo m!"COMPILER_AUXILIARY_COUNT {auxiliary.size}"
  logInfo m!"LOGICAL_ROOTS {logical.size}"
  logInfo "LOGICAL_BODY_GRAPH_UNSAFE_PARTIAL 0"
  logInfo "COMPILER_AUXILIARIES_UNREACHABLE true"
  let axioms := axs.toArray.qsort Name.lt
  unless axioms.all (allowed.contains ·) do throwError "Unapproved body axioms {axioms}"
  if seen.contains `ChenSections.manuscript_grh then throwError "Legacy unchecked GRH"
  logInfo m!"CHECKED_GRH_BODY_PRESENT {seen.contains `Section4Integration.CheckedGRH.manuscript_grh}"
  logInfo m!"BODY_GRAPH_AXIOMS {axioms}"
  logInfo m!"BODY_GRAPH_CONSTANTS {seen.toArray.size}"
  logInfo m!"OWNED_ROOTS {owned.size}"
  let names := env.constants.fold (init := #[]) fun ns n _ =>
    if (env.getModuleIdxFor? n).isNone then ns.push n else ns
  unless names.isEmpty do throwError "Inspector created unreviewed declarations {names}"
  logInfo m!"INSPECTOR_COUNT {names.size}"
