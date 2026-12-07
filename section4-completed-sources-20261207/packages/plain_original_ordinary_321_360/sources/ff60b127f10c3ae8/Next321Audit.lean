import Section4.Next321Slice
import Lean.Util.CollectAxioms

/-! Module-owned audit including private/generated declarations. The single
body-graph traversal starts at EVERY owned declaration, not just public APIs.
The separate collectAxioms checks below cross-check the principal interfaces. -/
open Lean Elab Command
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`Section4.Next321Numeric, `Section4.Next321SourceWindows, `Section4.Next321SquareRows, `Section4.Next321Tails, `Section4.Next321MiddleNumeric, `Section4.Next321Sifted, `Section4.Next321Square, `Section4.Next321Corrections, `Section4.Next321Scaled, `Section4.Next321Cutoff, `Section4.Next321RowsValues, `Section4.Next321Rows01, `Section4.Next321Rows02, `Section4.Next321Rows03, `Section4.Next321Rows04, `Section4.Next321Middle, `Section4.Next321Ordinary, `Section4.Next321Bands, `Section4.Next321Slice]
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
  let apis := #[`Section4.Next321Numeric.omega_N_le_92, `Section4.Next321Numeric.input_loss_le_2473, `Section4.Next321Numeric.external_deletion_le_1024, `Section4.Next321Numeric.restriction_le, `Section4.Next321MiddleNumeric.amplitude_le, `Section4.Next321Scaled.row_window_bound_coeffs, `Section4.Next321Square.head_sum_le, `Section4.Next321Corrections.all_square_deletion_lt, `Section4.Next321Cutoff.all_square_deletion_lt, `Section4.Next321SourceWindows.source_middle_le_window, `Section4.Next321Tails.inputs_171_172, `Section4.Next321Tails.inputs_172_173, `Section4.Next321Tails.inputs_173_174, `Section4.Next321Tails.inputs_174_175, `Section4.Next321Middle.middle_window_171, `Section4.Next321Middle.middle_window_172, `Section4.Next321Middle.middle_window_173, `Section4.Next321Middle.middle_window_174, `Section4.Next321Middle.middle_window_175, `Section4.Next321Sifted.gap_envelope, `Section4.Next321Sifted.head_envelope, `Section4.Next321Sifted.normalized_sifted_lower, `Section4.Next321Ordinary.ordinary_lower_of_middle, `Section4.Next321Bands.band_321_321, `Section4.Next321Bands.band_322_325, `Section4.Next321Bands.band_326_329, `Section4.Next321Bands.band_330_332, `Section4.Next321Bands.band_333_337, `Section4.Next321Bands.band_338_342, `Section4.Next321Bands.band_343_344, `Section4.Next321Bands.band_345_348, `Section4.Next321Bands.band_349_351, `Section4.Next321Bands.band_352_354, `Section4.Next321Bands.band_355_355, `Section4.Next321Bands.band_356_357, `Section4.Next321Bands.band_358_359, `Section4.Next321Bands.band_360_360, `Section4.Next321Slice.new_cells_exact, `Section4.Next321Slice.new_cells_lower_selectors, `Section4.Next321Slice.new_cells_in_domain, `Section4.Next321Slice.source_ordinary_lower, `Section4.Next321Slice.paper_slice_ordinary_lower]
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
      | throwError "The old GRH name must be a proved theorem, not a unchecked assumption"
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

run_cmd do
  let env := (← getEnv).setExporting false
  let root := `Section4.Next321Slice.paper_slice_ordinary_lower
  let some ci := env.find? root | throwError "Missing final source theorem"
  logInfo m!"NEXT321_EXACT_SOURCE_TYPE {ci.type}"
  let mut todo := #[root]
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

  unless seen.contains `Section4Integration.CheckedGRH.manuscript_grh do
    throwError "Final ordinary theorem does not reach the real checked GRH theorem"
  logInfo m!"NEXT321_FINAL_CHECKED_GRH_REACHED true"
  logInfo m!"NEXT321_FINAL_BODY_CONSTANTS {seen.toArray.size}"
set_option pp.fullNames true in
#check @Section4.Next321Slice.paper_slice_ordinary_lower
