import Section4.PlainOrdinarySlice222
import Lean.Util.CollectAxioms

/-! Module-owned audit including private/generated declarations. The single
body-graph traversal starts at EVERY owned declaration, not just public APIs.
The separate collectAxioms checks below cross-check the principal interfaces. -/
open Lean Elab Command
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`Section4.PlainNumeric61, `Section4.PlainSifted61, `Section4.PlainMiddleNumeric61, `Section4.PlainMiddleScaled61, `Section4.PlainSquareRows61, `Section4.PlainSquare61, `Section4.PlainCorrections61, `Section4.PlainSifted61Sharp, `Section4.PlainMiddleRows61_01, `Section4.PlainMiddleRows61_02, `Section4.PlainMiddleRows61_03, `Section4.PlainMiddleRows61_04, `Section4.PlainMiddle167Upper61, `Section4.PlainOrdinary167Upper61Bands, `Section4.PlainOrdinarySlice222]
  let mut owned : Array Name := #[]
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    if names.isEmpty then
      throwError "Unexpected empty owned module {modName}"
    logInfo m!"PLAIN_FINITE_MODULE_OWNED {modName} {names.size}"
    owned := owned ++ names
  for n in owned.qsort Name.lt do
    logInfo m!"PLAIN_FINITE_OWNED_ROOT {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let apis := #[`Section4.PlainSifted61Sharp.normalized_sifted_lower_99952, `Section4.PlainCorrections61.all_square_deletion_lt, `Section4.PlainMiddle167Upper61.middle_window_le, `Section4.PlainMiddle167Upper61.source_middle_le, `Section4.PlainMiddle167Upper61.ordinary_lower_of_sqrt, `Section4.PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers, `Section4.PlainOrdinary167Upper61Bands.ordinary_lower_band0, `Section4.PlainOrdinary167Upper61Bands.ordinary_lower_band1, `Section4.PlainOrdinary167Upper61Bands.ordinary_lower_band2, `Section4.PlainOrdinary167Upper61Bands.ordinary_lower_band3, `Section4.PlainOrdinary167Upper61Bands.ordinary_lower_band4, `Section4.PlainOrdinary167Upper61Bands.ordinary_lower_band5, `Section4.PlainOrdinary167Upper61Bands.ordinary_lower_band6, `Section4.PlainOrdinarySlice222.source_ordinary_lower, `Section4.PlainOrdinarySlice222.new_cells_exact, `Section4.PlainOrdinarySlice222.new_cells_in_domain, `Section4.PlainOrdinarySlice222.paper_slice_ordinary_lower]
  for n in apis do
    unless owned.contains n do throwError "Missing required owned API {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do
      throwError "Unapproved transitive API axioms {n}: {deps}"
    logInfo m!"PLAIN_FINITE_API_AXIOMS {n} {deps}"
  let mut todo := owned
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing transitive constant {n}"
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ => axioms := axioms.insert n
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
  let axs := axioms.toArray.qsort Name.lt
  unless axs.all (allowed.contains ·) do
    throwError "All-owned body traversal found unapproved axioms {axs}"
  for n in owned do
    unless seen.contains n do throwError "Unvisited owned root {n}"
  logInfo m!"PLAIN_FINITE_CHECKED_GRH_REACHED {seen.contains `Section4Integration.CheckedGRH.manuscript_grh}"
  let oldReached := seen.contains `ChenSections.manuscript_grh
  if oldReached then
    let some (.thmInfo oldGrh) := env.find? `ChenSections.manuscript_grh
      | throwError "The old GRH name must be a proved theorem, not a free axiom"
    let some (.thmInfo newGrh) := env.find? `Section4Integration.CheckedGRH.manuscript_grh
      | throwError "The small checked GRH bridge must be a proved theorem"
    unless oldGrh.type == newGrh.type && oldGrh.value == newGrh.value &&
        oldGrh.levelParams == newGrh.levelParams do
      throwError "The two GRH theorem payloads differ"
    logInfo m!"PLAIN_FINITE_OLD_GRH_TYPE {oldGrh.type}"
    logInfo m!"PLAIN_FINITE_OLD_GRH_BODY {oldGrh.value}"
    logInfo "PLAIN_FINITE_OLD_GRH_TYPE_BODY_LEVELS_EXACTLY_EQUAL"
  logInfo m!"PLAIN_FINITE_OLD_GRH_REACHED {oldReached}"
  logInfo m!"PLAIN_FINITE_BODY_GRAPH_CONSTANTS {seen.toArray.size}"
  logInfo m!"PLAIN_FINITE_BODY_GRAPH_AXIOMS {axs}"
  logInfo m!"PLAIN_FINITE_OWNED_DECLARATIONS {owned.size}"
  logInfo "PLAIN_FINITE_ALL_OWNED_TRANSITIVELY_AUDITED"
