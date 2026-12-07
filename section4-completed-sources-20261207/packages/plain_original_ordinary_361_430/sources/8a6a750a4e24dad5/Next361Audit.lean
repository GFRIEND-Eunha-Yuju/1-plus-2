import Section4.Next361Slice
import Lean.Util.CollectAxioms

/-! Module-owned audit including private/generated declarations. The single
body-graph traversal starts at EVERY owned declaration, not just public APIs.
The separate collectAxioms checks below cross-check the principal interfaces. -/
open Lean Elab Command
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`Section4.Next361PrimeTable47, `Section4.Next361Numeric47, `Section4.Next361Head47Step0, `Section4.Next361Head47Step1, `Section4.Next361Head47Step2, `Section4.Next361Head47Step3, `Section4.Next361Head47Step4, `Section4.Next361Head47Step5, `Section4.Next361Amplitude47, `Section4.Next361Gap47, `Section4.Next361SiftedRange47, `Section4.Next361PrimeTable48, `Section4.Next361SquareRows, `Section4.Next361Square, `Section4.Next361SquareCutoff, `Section4.Next361TailHeight, `Section4.Next361Corrections, `Section4.Next361Euler, `Section4.Next361Cutoff, `Section4.Next361MiddleWindows, `Section4.Next361TableLog47, `Section4.Next361MiddleSource47, `Section4.Next361MiddleNumeric47, `Section4.Next361Scaled47, `Section4.Next361Tails, `Section4.Next361RowsValues47, `Section4.Next361Rows47_01, `Section4.Next361Rows47_02, `Section4.Next361Rows47_03, `Section4.Next361Rows47_04, `Section4.Next361Middle47, `Section4.Next361Ordinary47, `Section4.Next361Bands47, `Section4.Next361Numeric48, `Section4.Next361Head48Step0, `Section4.Next361Head48Step1, `Section4.Next361Head48Step2, `Section4.Next361Head48Step3, `Section4.Next361Head48Step4, `Section4.Next361Head48Step5, `Section4.Next361Head48Step6, `Section4.Next361Head48Step7, `Section4.Next361Amplitude48, `Section4.Next361Gap48, `Section4.Next361Sifted48, `Section4.Next361TableLog48, `Section4.Next361MiddleSource48, `Section4.Next361MiddleNumeric48, `Section4.Next361Scaled48, `Section4.Next361RowsValues48, `Section4.Next361Rows48_01, `Section4.Next361Rows48_02, `Section4.Next361Rows48_03, `Section4.Next361Rows48_04, `Section4.Next361Middle48, `Section4.Next361Ordinary48, `Section4.Next361Bands48, `Section4.Next361Slice]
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
  let apis := #[`Section4.Next361PrimeTable47.complete_table, `Section4.Next361PrimeTable47.filtered_table, `Section4.Next361SiftedRange47.normalized_sifted_lower, `Section4.Next361PrimeTable48.complete_table, `Section4.Next361PrimeTable48.filtered_table, `Section4.Next361Corrections.all_square_deletion_lt, `Section4.Next361MiddleWindows.source_middle_le_window, `Section4.Next361Scaled47.row_window_bound_coeffs, `Section4.Next361Tails.inputs_175_176, `Section4.Next361Tails.inputs_176_177, `Section4.Next361Tails.inputs_177_178, `Section4.Next361Tails.inputs_178_179, `Section4.Next361Tails.inputs_179_180, `Section4.Next361Tails.inputs_180_181, `Section4.Next361Tails.inputs_181_182, `Section4.Next361Middle47.middle_window_175, `Section4.Next361Middle47.middle_window_176, `Section4.Next361Middle47.middle_window_177, `Section4.Next361Middle47.middle_window_178, `Section4.Next361Middle47.middle_window_179, `Section4.Next361Ordinary47.ordinary_lower_of_middle, `Section4.Next361Bands47.band_361_363, `Section4.Next361Bands47.band_364_366, `Section4.Next361Bands47.band_367_368, `Section4.Next361Bands47.band_369_370, `Section4.Next361Bands47.band_371_372, `Section4.Next361Bands47.band_373_375, `Section4.Next361Bands47.band_376_377, `Section4.Next361Bands47.band_378_378, `Section4.Next361Bands47.band_379_380, `Section4.Next361Bands47.band_381_382, `Section4.Next361Bands47.band_383_383, `Section4.Next361Bands47.band_384_384, `Section4.Next361Sifted48.normalized_sifted_lower, `Section4.Next361Scaled48.row_window_bound_coeffs, `Section4.Next361Middle48.middle_window_179, `Section4.Next361Middle48.middle_window_180, `Section4.Next361Middle48.middle_window_181, `Section4.Next361Middle48.middle_window_182, `Section4.Next361Ordinary48.ordinary_lower_of_middle, `Section4.Next361Bands48.band_385_386, `Section4.Next361Bands48.band_387_388, `Section4.Next361Bands48.band_389_389, `Section4.Next361Bands48.band_390_391, `Section4.Next361Bands48.band_392_393, `Section4.Next361Bands48.band_394_395, `Section4.Next361Bands48.band_396_397, `Section4.Next361Bands48.band_398_398, `Section4.Next361Bands48.band_399_414, `Section4.Next361Bands48.band_415_422, `Section4.Next361Bands48.band_423_430, `Section4.Next361Slice.source_ordinary_lower, `Section4.Next361Slice.new_cells_exact, `Section4.Next361Slice.new_cells_lower_selectors, `Section4.Next361Slice.new_cells_in_domain, `Section4.Next361Slice.paper_slice_ordinary_lower]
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
  let root := `Section4.Next361Slice.paper_slice_ordinary_lower
  let some ci := env.find? root | throwError "Missing final source theorem"
  logInfo m!"NEXT361_EXACT_SOURCE_TYPE {ci.type}"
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
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless axioms.toArray.all (allowed.contains ·) do
    throwError "Final ordinary theorem has unapproved assumptions"
  logInfo m!"NEXT361_FINAL_CHECKED_GRH_REACHED true"
  logInfo m!"NEXT361_FINAL_BODY_CONSTANTS {seen.toArray.size}"
set_option pp.fullNames true in
#check @Section4.Next361Slice.paper_slice_ordinary_lower
