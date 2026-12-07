import Section4.Ordinary825Bulk325Contracts
import Lean
import Lean.Util.CollectAxioms

/-! SOURCE ONLY: execute this inspection with lean FILE (no -o, no --run).
Contracts and the seven math modules require their own compile and exact replay.
This run_cmd inspection emits no proof object and cannot be certified by replaying
an empty inspector object. Bind this exact source, exit status, log and input pins.
No equality-of-payload escape for legacy GRH. All raw dependencies come from the
non-exporting checked kernel environment, not the elaborator's reduced view.
Reverse reachability computes an EXACT per-root test, not a union-only test.
The complete reachable graph is built first; every referenced constant must exist.
-/
open Lean Elab Command
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536

run_cmd do
  logInfo "AUDIT825_BULK_MODE DISCOVERY"
  logInfo "AUDIT825_BULK_CONFIG_SHA 50b66c714ed9e19221b32385154e6e64194980ef643a5840238fd5228b784964"
  let env := (← getEnv).setExporting false
  setEnv env
  let raw := env.checked.get
  let canonical := `Section4Integration.CheckedGRH.manuscript_grh
  let legacy := `ChenSections.manuscript_grh
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules : Array Name := #[`Section4.Next825BulkFinite77, `Section4.Next825BulkFinite78, `Section4.Next825BulkInputs61, `Section4.Next825BulkRows61, `Section4.Next825BulkSqrt61, `Section4.Next825BulkMiddle61, `Section4.Next825BulkCorrections61, `Section4.Ordinary825Bulk325Source, `Section4.Ordinary825Bulk325Contracts]
  let analytic : Array Name := #[`Section4.Next825BulkInputs61.inputs_78_91, `Section4.Next825BulkInputs61.inputs_224_225, `Section4.Next825BulkInputs61.inputs_225_226, `Section4.Next825BulkRows61.bound_76_77_248, `Section4.Next825BulkRows61.bound_77_78_247, `Section4.Next825BulkRows61.bound_78_91_239, `Section4.Next825BulkRows61.bound_224_225_98, `Section4.Next825BulkRows61.bound_225_226_96, `Section4.Next825BulkMiddle61.middle_window_224, `Section4.Next825BulkMiddle61.middle_window_225, `Section4.Next825BulkMiddle61.middle_window_226, `Section4.Next825BulkMiddle61.original_cell_middle_825, `Section4.Next825BulkMiddle61.original_cell_middle_826, `Section4.Next825BulkMiddle61.original_cell_middle_827, `Section4.Next825BulkMiddle61.original_cell_middle_828, `Section4.Next825BulkMiddle61.original_cell_middle_829, `Section4.Next825BulkMiddle61.original_cell_middle_830, `Section4.Next825BulkMiddle61.original_cell_middle_831, `Section4.Next825BulkMiddle61.original_cell_middle_832, `Section4.Next825BulkMiddle61.original_cell_middle_833, `Section4.Next825BulkMiddle61.original_cell_middle_834, `Section4.Next825BulkMiddle61.original_cell_middle_835, `Section4.Next825BulkMiddle61.original_cell_middle_836, `Section4.Next825BulkMiddle61.original_cell_middle_837, `Section4.Next825BulkMiddle61.original_cell_middle_838, `Section4.Next825BulkMiddle61.original_cell_middle_839, `Section4.Next825BulkMiddle61.original_cell_middle_840, `Section4.Next825BulkCorrections61.all_square_deletion_lt, `Section4.Ordinary825Bulk325Source.original_hbound_825, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_825, `Section4.Ordinary825Bulk325Source.original_hbound_826, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_826, `Section4.Ordinary825Bulk325Source.original_hbound_827, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_827, `Section4.Ordinary825Bulk325Source.original_hbound_828, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_828, `Section4.Ordinary825Bulk325Source.original_hbound_829, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_829, `Section4.Ordinary825Bulk325Source.original_hbound_830, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_830, `Section4.Ordinary825Bulk325Source.original_hbound_831, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_831, `Section4.Ordinary825Bulk325Source.original_hbound_832, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_832, `Section4.Ordinary825Bulk325Source.original_hbound_833, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_833, `Section4.Ordinary825Bulk325Source.original_hbound_834, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_834, `Section4.Ordinary825Bulk325Source.original_hbound_835, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_835, `Section4.Ordinary825Bulk325Source.original_hbound_836, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_836, `Section4.Ordinary825Bulk325Source.original_hbound_837, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_837, `Section4.Ordinary825Bulk325Source.original_hbound_838, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_838, `Section4.Ordinary825Bulk325Source.original_hbound_839, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_839, `Section4.Ordinary825Bulk325Source.original_hbound_840, `Section4.Ordinary825Bulk325Source.original_ordinary_lower_840, `Section4.Ordinary825Bulk325Source.paper_slice_ordinary_lower]
  let typeContracts : Array (Name × Name) := #[(`Section4.Next825BulkFinite77.floor_77, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite77_floor_77), (`Section4.Next825BulkFinite77.interval_77, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite77_interval_77), (`Section4.Next825BulkFinite77.decreasing_77, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite77_decreasing_77), (`Section4.Next825BulkFinite77.actual_bin_77, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite77_actual_bin_77), (`Section4.Next825BulkFinite77.trace_checked_77, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite77_trace_checked_77), (`Section4.Next825BulkFinite77.endpoints_checked_77, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite77_endpoints_checked_77), (`Section4.Next825BulkFinite77.mass_77, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite77_mass_77), (`Section4.Next825BulkFinite77.count_77, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite77_count_77), (`Section4.Next825BulkFinite78.floor_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite78_floor_78), (`Section4.Next825BulkFinite78.interval_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite78_interval_78), (`Section4.Next825BulkFinite78.decreasing_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite78_decreasing_78), (`Section4.Next825BulkFinite78.actual_bin_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite78_actual_bin_78), (`Section4.Next825BulkFinite78.trace_checked_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite78_trace_checked_78), (`Section4.Next825BulkFinite78.endpoints_checked_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite78_endpoints_checked_78), (`Section4.Next825BulkFinite78.mass_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite78_mass_78), (`Section4.Next825BulkFinite78.count_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkFinite78_count_78), (`Section4.Next825BulkInputs61.floor8_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_floor8_78), (`Section4.Next825BulkInputs61.floor16_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_floor16_78), (`Section4.Next825BulkInputs61.floor8_225, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_floor8_225), (`Section4.Next825BulkInputs61.floor16_225, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_floor16_225), (`Section4.Next825BulkInputs61.floor8_226, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_floor8_226), (`Section4.Next825BulkInputs61.floor16_226, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_floor16_226), (`Section4.Next825BulkInputs61.inputs_76_77, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_inputs_76_77), (`Section4.Next825BulkInputs61.inputs_77_78, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_inputs_77_78), (`Section4.Next825BulkInputs61.inputs_78_91, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_inputs_78_91), (`Section4.Next825BulkInputs61.inputs_224_225, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_inputs_224_225), (`Section4.Next825BulkInputs61.inputs_225_226, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkInputs61_inputs_225_226), (`Section4.Next825BulkRows61.bound_76_77_248, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkRows61_bound_76_77_248), (`Section4.Next825BulkRows61.bound_77_78_247, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkRows61_bound_77_78_247), (`Section4.Next825BulkRows61.bound_78_91_239, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkRows61_bound_78_91_239), (`Section4.Next825BulkRows61.bound_224_225_98, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkRows61_bound_224_225_98), (`Section4.Next825BulkRows61.bound_225_226_96, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkRows61_bound_225_226_96), (`Section4.Next825BulkSqrt61.sqrt_lower_825, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_825), (`Section4.Next825BulkSqrt61.sqrt_lower_826, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_826), (`Section4.Next825BulkSqrt61.sqrt_lower_827, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_827), (`Section4.Next825BulkSqrt61.sqrt_lower_828, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_828), (`Section4.Next825BulkSqrt61.sqrt_lower_829, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_829), (`Section4.Next825BulkSqrt61.sqrt_lower_830, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_830), (`Section4.Next825BulkSqrt61.sqrt_lower_831, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_831), (`Section4.Next825BulkSqrt61.sqrt_lower_832, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_832), (`Section4.Next825BulkSqrt61.sqrt_lower_833, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_833), (`Section4.Next825BulkSqrt61.sqrt_lower_834, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_834), (`Section4.Next825BulkSqrt61.sqrt_lower_835, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_835), (`Section4.Next825BulkSqrt61.sqrt_lower_836, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_836), (`Section4.Next825BulkSqrt61.sqrt_lower_837, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_837), (`Section4.Next825BulkSqrt61.sqrt_lower_838, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_838), (`Section4.Next825BulkSqrt61.sqrt_lower_839, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_839), (`Section4.Next825BulkSqrt61.sqrt_lower_840, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkSqrt61_sqrt_lower_840), (`Section4.Next825BulkMiddle61.middle_window_224, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_middle_window_224), (`Section4.Next825BulkMiddle61.middle_window_225, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_middle_window_225), (`Section4.Next825BulkMiddle61.middle_window_226, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_middle_window_226), (`Section4.Next825BulkMiddle61.original_cell_middle_825, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_825), (`Section4.Next825BulkMiddle61.original_cell_middle_826, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_826), (`Section4.Next825BulkMiddle61.original_cell_middle_827, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_827), (`Section4.Next825BulkMiddle61.original_cell_middle_828, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_828), (`Section4.Next825BulkMiddle61.original_cell_middle_829, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_829), (`Section4.Next825BulkMiddle61.original_cell_middle_830, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_830), (`Section4.Next825BulkMiddle61.original_cell_middle_831, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_831), (`Section4.Next825BulkMiddle61.original_cell_middle_832, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_832), (`Section4.Next825BulkMiddle61.original_cell_middle_833, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_833), (`Section4.Next825BulkMiddle61.original_cell_middle_834, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_834), (`Section4.Next825BulkMiddle61.original_cell_middle_835, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_835), (`Section4.Next825BulkMiddle61.original_cell_middle_836, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_836), (`Section4.Next825BulkMiddle61.original_cell_middle_837, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_837), (`Section4.Next825BulkMiddle61.original_cell_middle_838, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_838), (`Section4.Next825BulkMiddle61.original_cell_middle_839, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_839), (`Section4.Next825BulkMiddle61.original_cell_middle_840, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkMiddle61_original_cell_middle_840), (`Section4.Next825BulkCorrections61.all_square_deletion_lt, `Section4.Ordinary825Bulk325Contracts.expected_Next825BulkCorrections61_all_square_deletion_lt), (`Section4.Ordinary825Bulk325Source.new_cells_exact, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_new_cells_exact), (`Section4.Ordinary825Bulk325Source.original_cell_fields_825, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_825), (`Section4.Ordinary825Bulk325Source.original_hbound_825, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_825), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_825, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_825), (`Section4.Ordinary825Bulk325Source.original_cell_fields_826, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_826), (`Section4.Ordinary825Bulk325Source.original_hbound_826, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_826), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_826, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_826), (`Section4.Ordinary825Bulk325Source.original_cell_fields_827, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_827), (`Section4.Ordinary825Bulk325Source.original_hbound_827, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_827), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_827, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_827), (`Section4.Ordinary825Bulk325Source.original_cell_fields_828, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_828), (`Section4.Ordinary825Bulk325Source.original_hbound_828, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_828), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_828, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_828), (`Section4.Ordinary825Bulk325Source.original_cell_fields_829, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_829), (`Section4.Ordinary825Bulk325Source.original_hbound_829, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_829), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_829, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_829), (`Section4.Ordinary825Bulk325Source.original_cell_fields_830, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_830), (`Section4.Ordinary825Bulk325Source.original_hbound_830, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_830), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_830, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_830), (`Section4.Ordinary825Bulk325Source.original_cell_fields_831, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_831), (`Section4.Ordinary825Bulk325Source.original_hbound_831, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_831), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_831, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_831), (`Section4.Ordinary825Bulk325Source.original_cell_fields_832, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_832), (`Section4.Ordinary825Bulk325Source.original_hbound_832, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_832), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_832, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_832), (`Section4.Ordinary825Bulk325Source.original_cell_fields_833, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_833), (`Section4.Ordinary825Bulk325Source.original_hbound_833, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_833), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_833, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_833), (`Section4.Ordinary825Bulk325Source.original_cell_fields_834, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_834), (`Section4.Ordinary825Bulk325Source.original_hbound_834, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_834), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_834, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_834), (`Section4.Ordinary825Bulk325Source.original_cell_fields_835, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_835), (`Section4.Ordinary825Bulk325Source.original_hbound_835, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_835), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_835, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_835), (`Section4.Ordinary825Bulk325Source.original_cell_fields_836, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_836), (`Section4.Ordinary825Bulk325Source.original_hbound_836, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_836), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_836, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_836), (`Section4.Ordinary825Bulk325Source.original_cell_fields_837, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_837), (`Section4.Ordinary825Bulk325Source.original_hbound_837, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_837), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_837, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_837), (`Section4.Ordinary825Bulk325Source.original_cell_fields_838, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_838), (`Section4.Ordinary825Bulk325Source.original_hbound_838, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_838), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_838, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_838), (`Section4.Ordinary825Bulk325Source.original_cell_fields_839, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_839), (`Section4.Ordinary825Bulk325Source.original_hbound_839, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_839), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_839, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_839), (`Section4.Ordinary825Bulk325Source.original_cell_fields_840, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_cell_fields_840), (`Section4.Ordinary825Bulk325Source.original_hbound_840, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_hbound_840), (`Section4.Ordinary825Bulk325Source.original_ordinary_lower_840, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_original_ordinary_lower_840), (`Section4.Ordinary825Bulk325Source.paper_slice_ordinary_lower, `Section4.Ordinary825Bulk325Contracts.expected_Ordinary825Bulk325Source_paper_slice_ordinary_lower), (`Section4.Ordinary825Bulk325Source.paper_slice_ordinary_lower, `Section4.Ordinary825Bulk325Contracts.expected_literal_825_840_API)]
  let sourceRoot := `Section4.Ordinary825Bulk325Source.paper_slice_ordinary_lower
  let isGrh := fun (n : Name) => (n.toString.toLower.splitOn "grh").length > 1
  let isForbidden := fun (n : Name) => Id.run do
    let text := n.toString.toLower
    return (text.splitOn "sorry").length > 1 ||
      (text.splitOn "native_decide").length > 1 ||
      (text.splitOn "nativedecide").length > 1 ||
      (text.splitOn "ofnativedecide").length > 1
  let some (.thmInfo _) := raw.find? canonical
    | throwError "AUDIT825_BULK canonical GRH is missing or is not a proved theorem"
  -- Fixed expected propositions live in a separate math-only contracts module.
  -- Compare the WHOLE type: instantiating a theorem alone would miss extra premises.
  for (target, expected) in typeContracts do
    let some actual := raw.find? target | throwError "Missing exact-type target {target}"
    let some (.defnInfo spec) := raw.find? expected | throwError "Missing expected type {expected}"
    match actual with
    | .thmInfo _ => pure ()
    | _ => throwError "Exact-type target is not a theorem {target}"
    unless actual.levelParams.isEmpty && spec.levelParams.isEmpty do
      throwError "Unexpected universe parameters {target}"
    if actual.type.hasMVar || spec.value.hasMVar || actual.type.hasFVar || spec.value.hasFVar then
      throwError "Open expression in exact contract {target}"
    liftTermElabM do
      unless (← Meta.isDefEq actual.type spec.value) do
        throwError "WHOLE TYPE MISMATCH {target}\nactual: {actual.type}\nexpected: {spec.value}"
    logInfo m!"AUDIT825_BULK_EXACT_TYPE {target}"
  -- The inspector is deliberately a no-output run_cmd source, never a proof root.
  -- Reject accidental helper declarations introduced in this inspector itself.
  let selfNames := raw.constants.fold (init := (#[] : Array Name)) fun ns n _ =>
    if (env.getModuleIdxFor? n).isNone then ns.push n else ns
  unless selfNames.isEmpty do throwError "Inspector unexpectedly owns declarations {selfNames}"
  logInfo "AUDIT825_BULK_SELF_OWNED 0"
  let mut roots : Array Name := #[]
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "Missing imported module {modName}"
    let names := raw.constants.fold (init := (#[] : Array Name)) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    if names.isEmpty then throwError "Unexpected empty owned module {modName}"
    let names := names.qsort Name.lt
    -- Discovery; the second pass freezes every exact owned name.
    for n in names do
      roots := roots.push n
      logInfo m!"AUDIT825_BULK_OWNED {modName} {n}"
    logInfo m!"AUDIT825_BULK_MODULE_COUNT {modName} {names.size}"
  for n in analytic do
    unless roots.contains n do throwError "Analytic classification is not an owned root {n}"
  for (target, _) in typeContracts do
    unless roots.contains target do throwError "Type contract is not an owned root {target}"
  unless analytic.contains sourceRoot do throwError "Final source is not classified analytic"
  -- Every non-explicit root, including private proof extractions, defaults PURE.
  -- Promotion is never inferred from a prefix, namespace, suffix, or current graph.
  let depsOf := fun (ci : ConstantInfo) => Id.run do
    let mut deps := ci.type.getUsedConstants
    if let some value := ci.value? (allowOpaque := true) then
      deps := deps ++ value.getUsedConstants
    match ci with
    | .inductInfo v => deps := deps ++ v.all.toArray ++ v.ctors.toArray
    | .ctorInfo v => deps := deps.push v.induct
    | .recInfo v =>
      deps := deps ++ v.all.toArray
      for rule in v.rules do
        deps := deps ++ rule.rhs.getUsedConstants
        deps := deps.push rule.ctor
    | _ => pure ()
    return deps
  let mut seen : NameSet := {}
  let mut edges : Std.HashMap Name (Array Name) := {}
  let mut reverse : Std.HashMap Name (List Name) := {}
  let mut todo := roots.push canonical
  let mut grhNames : Array Name := #[]
  let mut edgeCount := 0
  let rootSet := roots.foldl (fun (s : NameSet) n => s.insert n) {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := raw.find? n | throwError "MISSING RAW CONSTANT {n}"
    if n == legacy then throwError "LEGACY GRH FORBIDDEN {n}; no payload equality exception"
    if isForbidden n then throwError "Forbidden sorry/native dependency {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial raw dependency {n}"
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throwError "UNAPPROVED RAW AXIOM {n}"
      if rootSet.contains n then throwError "New owned axiom {n}"
    | _ => pure ()
    if isGrh n then grhNames := grhNames.push n
    let ds := depsOf ci
    edges := edges.insert n ds
    edgeCount := edgeCount + ds.size
    for d in ds do
      reverse := reverse.insert d (n :: reverse.getD d [])
    todo := todo ++ ds
  -- Determine admissible GRH-named helpers FROM the canonical theorem's own
  -- complete raw closure, not an arbitrary text allowlist or equal-payload alias.
  let mut canonicalClosure : NameSet := {}
  let mut canonicalTodo := #[canonical]
  while !canonicalTodo.isEmpty do
    let n := canonicalTodo.back!
    canonicalTodo := canonicalTodo.pop
    if canonicalClosure.contains n then continue
    canonicalClosure := canonicalClosure.insert n
    let some ds := edges[n]? | throwError "Incomplete canonical raw graph {n}"
    canonicalTodo := canonicalTodo ++ ds
  for n in grhNames do
    unless canonicalClosure.contains n do
      throwError "GRH dependency outside canonical theorem's raw closure {n}"
  let ancestorsOf := fun (seed : Name) => Id.run do
    let mut reached : NameSet := {}
    let mut pending := #[seed]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if reached.contains n then continue
      reached := reached.insert n
      pending := pending ++ (reverse.getD n []).toArray
    return reached
  let canonicalAncestors := ancestorsOf canonical
  let sortedGrhNames := grhNames.qsort Name.lt
  let grhAncestors := sortedGrhNames.map fun n => (n, ancestorsOf n)
  let axiomAncestors := allowed.map fun n => (n, ancestorsOf n)
  let mut pureCount : Nat := 0
  let mut analyticCount : Nat := 0
  for root in roots do
    let reachedGrh := (grhAncestors.filter fun p => p.2.contains root).map (·.1)
    let reachedAxioms := (axiomAncestors.filter fun p => p.2.contains root).map (·.1)
    let isAnalytic := analytic.contains root
    if isAnalytic then
      analyticCount := analyticCount + 1
      unless canonicalAncestors.contains root do
        throwError "ANALYTIC ROOT DOES NOT REACH CANONICAL {root}"
    else
      pureCount := pureCount + 1
      unless reachedGrh.isEmpty do
        throwError "PURE ROOT REACHES GRH {root}: {reachedGrh}"
    logInfo ("AUDIT825_BULK_ROOT_JSON " ++ (Json.mkObj [
      ("name", Json.str root.toString),
      ("analytic", Json.bool isAnalytic),
      ("canonical", Json.bool (canonicalAncestors.contains root)),
      ("axioms", toJson (reachedAxioms.map Name.toString)),
      ("grh", toJson (reachedGrh.map Name.toString))]).compress)
  -- Secondary axiom cross-check of the exact original source interface.
  let collected ← collectAxioms sourceRoot
  let rawSourceAxioms := (axiomAncestors.filter fun p => p.2.contains sourceRoot).map (·.1)
  unless collected.all (allowed.contains ·) do throwError "Source collectAxioms mismatch {collected}"
  unless collected.all (rawSourceAxioms.contains ·) && rawSourceAxioms.all (collected.contains ·) do
    throwError "Source raw/collectAxioms disagreement"
  logInfo m!"AUDIT825_BULK_CLASS_COUNTS pure={pureCount} analytic={analyticCount}"
  logInfo m!"AUDIT825_BULK_EXACT_COUNT {typeContracts.size}"
  logInfo m!"AUDIT825_BULK_GRAPH nodes={seen.toArray.size} edges={edgeCount} roots={roots.size}"
  logInfo ("AUDIT825_BULK_CANONICAL_GRH_JSON " ++ (toJson (sortedGrhNames.map Name.toString)).compress)
  logInfo "AUDIT825_BULK_LEGACY_REACHED false"
  logInfo "AUDIT825_BULK_DISCOVERY_PASS"
