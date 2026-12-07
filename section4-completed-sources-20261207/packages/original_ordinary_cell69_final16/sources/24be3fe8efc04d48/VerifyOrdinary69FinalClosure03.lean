import CheckOrdinary69FinalClosure03

/-!
SOURCE_ONLY: final read-only verifier source, NOT executed or accepted.
Imports the compiled checker; never recompiles/replays any parent itself.
Use the pinned Lean executable on this source without output-generation flags.
No persistent theorem/definition and no receipt or object is emitted by design.

The three compiled mathematical bridges and the Check module are ALL owned
inputs, including declarations generated after Check's original run_cmd inventory.
Every unknown/private/generated input declaration defaults to ZERO_GRH.
The twenty analytic roots are exact identities, never namespace permissions.

TRUST BOUNDARY: this verifier's executable meta code, the pinned Lean runtime,
and the external invocation/input-hash checks are trusted audit machinery.
No claim is made to kernel-replay a verifier object: there must be no such object.
Its transient command compiler helpers are not a fifth owned proof module.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
open Lean Elab Command

-- This is the only executable command; all helpers below are local meta values.
-- Do not append declarations or commands after the final completion marker.
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let canonical := `Section4Integration.CheckedGRH.manuscript_grh
  let legacy := `ChenSections.manuscript_grh
  let grhFamily := fun (name : Name) => Id.run do
    let mut n := name
    while n != .anonymous do
      match n with
      | .anonymous => pure ()
      | .str p s =>
        if (s.splitOn "grh").length > 1 || (s.splitOn "GRH").length > 1 || (s.splitOn "Grh").length > 1 || s.toLower == "grh" then
          return true
        n := p
      | .num p _ => n := p
    return false
  let some canonicalModule := env.getModuleIdx? `Section4Integration.CheckedGRH
    | throwError "Missing pinned canonical module"
  let some canonicalInfo := env.checked.get.find? canonical | throwError "Missing canonical"
  unless canonicalInfo.name == canonical && env.getModuleIdxFor? canonical == some canonicalModule do
    throwError "Canonical key/payload/owner mismatch"
  match canonicalInfo with
  | .thmInfo _ => pure ()
  | _ => throwError "Canonical must be a theorem"
  unless canonicalInfo.type == mkConst `ChenSections.GeneralizedRiemannHypothesis &&
      canonicalInfo.levelParams.isEmpty do
    throwError "Canonical raw type/universes differ"
  let some canonicalValue := canonicalInfo.value? (allowOpaque := true)
    | throwError "Missing canonical raw value"
  let legacyInfo := env.checked.get.find? legacy
  -- The canonical theorem itself has the old proof's payload. Only its exact
  -- native name AND pinned owner are exempt. Reject renamed same-type proofs
  -- and equal raw payloads, even when no legacy Name occurs among dependencies.
  let forbiddenAlias := fun (n : Name) (ci : ConstantInfo) =>
    n != canonical && (ci.name == legacy || ci.type == canonicalInfo.type ||
      ci.value? (allowOpaque := true) == some canonicalValue ||
      match legacyInfo with
      | none => false
      | some old => ci.type == old.type ||
          (old.value? (allowOpaque := true)).any (fun v => ci.value? (allowOpaque := true) == some v))
  unless !(grhFamily `Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl) &&
      grhFamily `New.grh && grhFamily `Foo.CheckedGRH &&
      grhFamily `Foo.Grh.alias && grhFamily `Foo.grh_alias do
    throwError "GRH_NAME_CLASSIFIER_REGRESSION"
  let canonicalNames : Array Name := #[
    `New.grh,
    `New.grh._proof_1_1, `New.grh._proof_1_2, `New.grh._proof_1_3,
    `New.grh._proof_1_4, `New.grh._proof_1_5, `New.grh._proof_1_6,
    `Section4Integration.CheckedGRH.manuscript_grh]
  let modules : Array Name := #[`Ordinary69.Prefix64ActualWindow, `Ordinary69.Prefix64MiddleClosure02, `Ordinary69.Cell69SourceClosure02, `CheckOrdinary69FinalClosure03]
  let some checkIdx := env.getModuleIdx? `CheckOrdinary69FinalClosure03 |
    throwError "MISSING_COMPILED_CHECKER_MODULE"
  let mut ownerIndices := #[]
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "MISSING_OWNED_MODULE {modName}"
    if ownerIndices.contains idx then throwError "DISTINCT_MODULE_OWNERS_REQUIRED"
    ownerIndices := ownerIndices.push idx
  let selfAtEntry := env.constants.fold (init := #[]) fun out n _ =>
    if (env.getModuleIdxFor? n).isNone then out.push n else out
  unless selfAtEntry.isEmpty do
    throwError "VERIFIER_MUST_NOT_DECLARE_LOGICAL_OBJECTS {selfAtEntry}"

  let mut owned : NameSet := {}
  for modName in modules do
    let some idx := env.getModuleIdx? modName | throwError "MISSING_OWNED_MODULE {modName}"
    let names := env.constants.fold (init := #[]) fun out n _ =>
      if env.getModuleIdxFor? n == some idx then out.push n else out
    unless !names.isEmpty do throwError "EMPTY_OWNED_MODULE {modName}"
    for n in names.qsort Name.lt do
      if owned.contains n then throwError "DUPLICATE_MODULE_OWNERSHIP {n}"
      owned := owned.insert n
      logInfo m!"FINAL_OWNED_DECL {modName} {n}"
    logInfo m!"FINAL_OWNED_COUNT {modName} {names.size}"
  let checkOwned := env.constants.fold (init := #[]) fun out n _ =>
    if env.getModuleIdxFor? n == some checkIdx then out.push n else out

  -- Structural Name matching, not string prefix/suffix matching. Only the one
  -- numeric private scope component is discovered from the actual Check owner.
  -- No extra ancestor, appended _proof/helper component, or alternate module is
  -- allowed to match. Ambiguous scope ids fail; the full raw name is logged.
  let privateSpecLabel? (n : Name) : Option Name :=
    match n with
    | .str (.str (.str (.num namespacePrefix _) "Ordinary69") "FinalClosure03ContractCheck") leaf =>
      if namespacePrefix == `_private.CheckOrdinary69FinalClosure03 then
        some (.str `Ordinary69.FinalClosure03ContractCheck leaf)
      else none
    | _ => none
  let resolveSpec (label : Name) : CommandElabM Name := do
    let candidates := checkOwned.filter fun n => privateSpecLabel? n == some label
    unless candidates.size == 1 do
      throwError "PRIVATE_SPEC_MISSING_OR_AMBIGUOUS {label}: {candidates}"
    let n := candidates[0]!
    unless env.getModuleIdxFor? n == some checkIdx && owned.contains n do
      throwError "PRIVATE_SPEC_OWNER_MISMATCH {label}: {n}"
    unless privateSpecLabel? n == some label do
      throwError "PRIVATE_SPEC_STRUCTURAL_NAME_MISMATCH {label}: {n}"
    let some _ := env.checked.get.find? n | throwError "PRIVATE_SPEC_RAW_MISSING {n}"
    logInfo m!"FINAL_EXACT_PRIVATE_NAME user={label} raw={n} owner=CheckOrdinary69FinalClosure03"
    return n

  -- These literal pairs are the frozen Check contract, not a table obtained by
  -- evaluating an imported registry. Compare compiled raw types/bodies directly.
  let contractLabels : Array (Name × Name × Bool) := #[
    (`Ordinary69.Cell69SourceClosure02.cell69, `Ordinary69.FinalClosure03ContractCheck.expected_original69, true),
    (`Section4.endpointScale, `Ordinary69.FinalClosure03ContractCheck.expected_endpointScale, true),
    (`Section4.valueScale, `Ordinary69.FinalClosure03ContractCheck.expected_valueScale, true),
    (`Section4.Cell.Contains, `Ordinary69.FinalClosure03ContractCheck.expected_contains, true),
    (`Section4.InCell, `Ordinary69.FinalClosure03ContractCheck.expected_inCell, true),
    (`Section4.quadraticCell, `Ordinary69.FinalClosure03ContractCheck.expected_quadraticCell, true),
    (`Section4.Strategy.SourceStrategy.step, `Ordinary69.FinalClosure03ContractCheck.expected_strategy_step, true),
    (`Section4.Strategy.SourceStrategy.z, `Ordinary69.FinalClosure03ContractCheck.expected_strategy_z, true),
    (`Section4.Strategy.SourceStrategy.y, `Ordinary69.FinalClosure03ContractCheck.expected_strategy_y, true),
    (`Section4.Strategy.paperStrategy, `Ordinary69.FinalClosure03ContractCheck.expected_paperStrategy, true),
    (`Section4.Strategy.paperZ, `Ordinary69.FinalClosure03ContractCheck.expected_paperZ, true),
    (`Section4.Strategy.paperY, `Ordinary69.FinalClosure03ContractCheck.expected_paperY, true),
    (`Section4.normalizingMass, `Ordinary69.FinalClosure03ContractCheck.expected_normalizingMass, true),
    (`Section4.ordinaryPrimeSum, `Ordinary69.FinalClosure03ContractCheck.expected_ordinaryPrimeSum, true),
    (`Section4.primeCandidates, `Ordinary69.FinalClosure03ContractCheck.expected_primeCandidates, true),
    (`Section4.primeWeight, `Ordinary69.FinalClosure03ContractCheck.expected_primeWeight, true),
    (`Section4.arithSieveCoefficient, `Ordinary69.FinalClosure03ContractCheck.expected_arithSieveCoefficient, true),
    (`Section4.rawArithSieveCoefficient, `Ordinary69.FinalClosure03ContractCheck.expected_rawArithSieveCoefficient, true),
    (`Section4Integration.OrdinaryCorrections.rawComplements, `Ordinary69.FinalClosure03ContractCheck.expected_rawComplements, true),
    (`Section4Integration.OrdinaryCorrections.rawScore, `Ordinary69.FinalClosure03ContractCheck.expected_rawScore, true),
    (`Section4Integration.OrdinaryCorrections.shape, `Ordinary69.FinalClosure03ContractCheck.expected_shape, true),
    (`Section4Integration.OrdinaryCorrections.shapeCap, `Ordinary69.FinalClosure03ContractCheck.expected_shapeCap, true),
    (`Section4Integration.OrdinaryCorrections.deletionLoss, `Ordinary69.FinalClosure03ContractCheck.expected_deletionLoss, true),
    (`Section4Integration.OrdinaryProgressions.sourceWeight, `Ordinary69.FinalClosure03ContractCheck.expected_sourceWeight, true),
    (`Section4Integration.OrdinaryProgressions.siftedA, `Ordinary69.FinalClosure03ContractCheck.expected_siftedA, true),
    (`Section4.OrdinaryLowerParametric.middleDebit, `Ordinary69.FinalClosure03ContractCheck.expected_middleDebit, true),
    (`Section4.OrdinaryLowerParametric.squareDebit, `Ordinary69.FinalClosure03ContractCheck.expected_squareDebit, true),
    (`Ordinary69.SquareAssembly.headWeight, `Ordinary69.FinalClosure03ContractCheck.expected_headWeight, true),
    (`Ordinary69.SquareAssembly.squareDeletionBound, `Ordinary69.FinalClosure03ContractCheck.expected_squareDeletionBound, true),
    (`Section4Integration.OrdinaryProgressions.rawScore_eq_siftedA, `Ordinary69.FinalClosure03ContractCheck.expected_raw_source_identity, false),
    (`Section4Integration.OrdinaryCorrections.ordinaryPrimeSum_ge_raw_sub_deletion, `Ordinary69.FinalClosure03ContractCheck.expected_raw_source_lower, false),
    (`Section4.normalizingMass_pos, `Ordinary69.FinalClosure03ContractCheck.expected_mass_pos, false),
    (`Section4.nat_pos_of_log_ge_43, `Ordinary69.FinalClosure03ContractCheck.expected_positive_N, false),
    (`Ordinary69.PrimePsi.primeWindow, `Ordinary69.FinalClosure03ContractCheck.expected_primeWindow, true),
    (`Ordinary69.PrimePsi.sourceWindow, `Ordinary69.FinalClosure03ContractCheck.expected_sourceWindow, true),
    (`Ordinary69.HybridSource.summand, `Ordinary69.FinalClosure03ContractCheck.expected_summand, true),
    (`Ordinary69.Prefix64MiddleClosure02.middleBound, `Ordinary69.FinalClosure03ContractCheck.expected_middleBound, true),
    (`Ordinary69.PrimePsi.source_window_split, `Ordinary69.FinalClosure03ContractCheck.expected_split, false),
    (`Ordinary69.Prefix64Window.window_integer_range, `Ordinary69.FinalClosure03ContractCheck.expected_window_range, false),
    (`Ordinary69.Prefix64Window.window_source_subset, `Ordinary69.FinalClosure03ContractCheck.expected_window_subset, false),
    (`Ordinary69.HybridSource.actual_middle_le_window, `Ordinary69.FinalClosure03ContractCheck.expected_middle_source, false),
    (`Ordinary69.Prefix64Level3_000.finite_source_sum, `Ordinary69.FinalClosure03ContractCheck.expected_level3, false),
    (`Ordinary69.Tail65.actual_half_normalized_tail_le, `Ordinary69.FinalClosure03ContractCheck.expected_tail, false),
    (`Ordinary69.RescaledSifted.normalized_sifted_lower_999462, `Ordinary69.FinalClosure03ContractCheck.expected_sifted, false),
    (`Ordinary69.SquareAssembly.normalized_square_add_deletion_lt, `Ordinary69.FinalClosure03ContractCheck.expected_square, false),
    (`Ordinary69.Prefix64ActualWindow.actual_prefix_upper, `Ordinary69.FinalClosure03ContractCheck.expected_prefix, false),
    (`Ordinary69.Prefix64MiddleClosure02.actual_full_window_upper, `Ordinary69.FinalClosure03ContractCheck.expected_full_window, false),
    (`Ordinary69.Prefix64MiddleClosure02.actual_middle_upper, `Ordinary69.FinalClosure03ContractCheck.expected_actual_middle, false),
    (`Ordinary69.Cell69SourceClosure02.fixed_budget_margin, `Ordinary69.FinalClosure03ContractCheck.expected_fixed_budget_margin, false),
    (`Ordinary69.Cell69SourceClosure02.actual_ordinary_lower, `Ordinary69.FinalClosure03ContractCheck.expected_actual_ordinary, false),
    (`Ordinary69.Cell69SourceClosure02.cell69_strategy, `Ordinary69.FinalClosure03ContractCheck.expected_cell_strategy, false),
    (`Ordinary69.Cell69SourceClosure02.cell69_cutoffs, `Ordinary69.FinalClosure03ContractCheck.expected_cell_cutoffs, false),
    (`Ordinary69.Cell69SourceClosure02.cell69_at_original_index, `Ordinary69.FinalClosure03ContractCheck.expected_cell_index, false),
    (`Ordinary69.Cell69SourceClosure02.cell69_mem_paperCells, `Ordinary69.FinalClosure03ContractCheck.expected_cell_mem, false),
    (`Ordinary69.Cell69SourceClosure02.cell69_source_ordinary_lower, `Ordinary69.FinalClosure03ContractCheck.expected_cell_source, false),
    (`Ordinary69.Cell69SourceClosure02.original_index_source_ordinary_lower, `Ordinary69.FinalClosure03ContractCheck.expected_index_source, false)]
  unless contractLabels.size == 56 &&
      (contractLabels.filter (fun (_, _, isDefinition) => isDefinition)).size == 33 do
    throwError "FROZEN_LITERAL_CONTRACT_COUNT_DRIFT"
  let mut targets : NameSet := {}
  let mut specNames : NameSet := {}
  let mut resolved : NameMap Name := {}
  for (target, label, isDefinition) in contractLabels do
    if targets.contains target || (resolved.find? label).isSome then
      throwError "DUPLICATE_LITERAL_TARGET_OR_SPEC {target} {label}"
    let spec ← resolveSpec label
    if specNames.contains spec then throwError "PRIVATE_SPEC_IDENTITY_REUSED {spec}"
    targets := targets.insert target
    specNames := specNames.insert spec
    resolved := resolved.insert label spec
    let some t := env.checked.get.find? target | throwError "MISSING_RAW_TARGET {target}"
    let some e := env.checked.get.find? spec | throwError "MISSING_RAW_SPEC {spec}"
    let some tv := env.find? target | throwError "MISSING_VISIBLE_TARGET {target}"
    let some ev := env.find? spec | throwError "MISSING_VISIBLE_SPEC {spec}"
    unless t.type == e.type && t.levelParams == e.levelParams do
      throwError "LITERAL_RAW_TYPE_OR_LEVELS_MISMATCH {target} {spec}"
    unless t.type == tv.type && t.levelParams == tv.levelParams &&
        e.type == ev.type && e.levelParams == ev.levelParams &&
        t.value? (allowOpaque := true) == tv.value? (allowOpaque := true) &&
        e.value? (allowOpaque := true) == ev.value? (allowOpaque := true) do
      throwError "VISIBLE_RAW_CONTRACT_IDENTITY_MISMATCH {target} {spec}"
    if isDefinition then
      match t, e, tv, ev with
      | .defnInfo _, .defnInfo _, .defnInfo _, .defnInfo _ => pure ()
      | _, _, _, _ => throwError "LITERAL_DEFINITION_KIND_MISMATCH {target}"
      let some v := t.value? (allowOpaque := true) | throwError "MISSING_DEFINITION_BODY {target}"
      let some w := e.value? (allowOpaque := true) | throwError "MISSING_SPEC_BODY {spec}"
      unless v == w do throwError "LITERAL_RAW_DEFINITION_BODY_MISMATCH {target} {spec}"
    else
      match t, e, tv, ev with
      | .thmInfo _, .thmInfo _, .thmInfo _, .thmInfo _ => pure ()
      | _, _, _, _ => throwError "LITERAL_THEOREM_KIND_MISMATCH {target}"
      unless (t.value? (allowOpaque := true)).isSome &&
          (e.value? (allowOpaque := true)).isSome do
        throwError "MISSING_LITERAL_THEOREM_PROOF {target} {spec}"
    logInfo m!"FINAL_EXACT_RAW_CONTRACT {target} specification={spec} definition={isDefinition}"

  let requiredPublic : Array (Name × Name) := #[
    (`Ordinary69.Prefix64ActualWindow, `Ordinary69.Prefix64ActualWindow.actual_prefix_upper),
    (`Ordinary69.Prefix64MiddleClosure02, `Ordinary69.Prefix64MiddleClosure02.middleBound),
    (`Ordinary69.Prefix64MiddleClosure02, `Ordinary69.Prefix64MiddleClosure02.actual_full_window_upper),
    (`Ordinary69.Prefix64MiddleClosure02, `Ordinary69.Prefix64MiddleClosure02.actual_middle_upper),
    (`Ordinary69.Cell69SourceClosure02, `Ordinary69.Cell69SourceClosure02.cell69),
    (`Ordinary69.Cell69SourceClosure02, `Ordinary69.Cell69SourceClosure02.fixed_budget_margin),
    (`Ordinary69.Cell69SourceClosure02, `Ordinary69.Cell69SourceClosure02.actual_ordinary_lower),
    (`Ordinary69.Cell69SourceClosure02, `Ordinary69.Cell69SourceClosure02.cell69_strategy),
    (`Ordinary69.Cell69SourceClosure02, `Ordinary69.Cell69SourceClosure02.cell69_cutoffs),
    (`Ordinary69.Cell69SourceClosure02, `Ordinary69.Cell69SourceClosure02.cell69_at_original_index),
    (`Ordinary69.Cell69SourceClosure02, `Ordinary69.Cell69SourceClosure02.cell69_mem_paperCells),
    (`Ordinary69.Cell69SourceClosure02, `Ordinary69.Cell69SourceClosure02.cell69_source_ordinary_lower),
    (`Ordinary69.Cell69SourceClosure02, `Ordinary69.Cell69SourceClosure02.original_index_source_ordinary_lower)]
  for (modName, n) in requiredPublic do
    let some idx := env.getModuleIdx? modName | throwError "MISSING_REQUIRED_OWNER {modName}"
    unless env.getModuleIdxFor? n == some idx && owned.contains n && targets.contains n do
      throwError "REQUIRED_PUBLIC_OWNER_OR_CONTRACT_MISMATCH {modName} {n}"
  let fields ← resolveSpec `Ordinary69.FinalClosure03ContractCheck.literal_six_fields
  let some fieldsInfo := env.checked.get.find? fields | throwError "MISSING_FIELD_PROOF {fields}"
  match fieldsInfo with
  | .thmInfo _ => pure ()
  | _ => throwError "FIELD_PROJECTION_CHECK_MUST_BE_THEOREM {fields}"
  let registryNames := checkOwned.filter fun n =>
    match n with
    | .str (.num namespacePrefix _) "ordinary69FinalClosure03ExactContracts" =>
      namespacePrefix == `_private.CheckOrdinary69FinalClosure03
    | _ => false
  unless registryNames.size == 1 do
    throwError "FROZEN_CHECK_REGISTRY_MISSING_OR_AMBIGUOUS {registryNames}"
  let some registryInfo := env.checked.get.find? registryNames[0]! |
    throwError "MISSING_RAW_CHECK_REGISTRY"
  match registryInfo with
  | .defnInfo _ => pure ()
  | _ => throwError "CHECK_REGISTRY_MUST_BE_DEFINITION"
  -- There are 59 explicit Check declarations, but compiled helpers may add more.
  -- Never use this minimum as a substitute for auditing every actual declaration.
  unless checkOwned.size >= 59 do throwError "COMPILED_CHECK_INVENTORY_TOO_SMALL"

  for n in owned.toArray.qsort Name.lt do
    let some ci := env.checked.get.find? n | throwError "MISSING_RAW_OWNED {n}"
    let some visible := env.find? n | throwError "MISSING_VISIBLE_OWNED {n}"
    unless ci.type == visible.type && ci.levelParams == visible.levelParams &&
        ci.value? (allowOpaque := true) == visible.value? (allowOpaque := true) do
      throwError "OWNED_VISIBLE_RAW_IDENTITY_MISMATCH {n}"
    match ci with
    | .axiomInfo _ => throwError "NEW_OWNED_AXIOM {n}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_OR_PARTIAL_OWNED {n}"
    let ax ← collectAxioms n
    unless ax.all (allowed.contains ·) do throwError "NONSTANDARD_OWNED_AXIOMS {n}: {ax}"
    logInfo m!"FINAL_OWNED_AXIOMS {n} {ax}"

  -- A local raw-reader; missing bodies cannot silently truncate the graph.
  let rawDependencies (n : Name) : CommandElabM (Array Name) := do
    let some ci := env.checked.get.find? n | throwError "MISSING_RAW_DEPENDENCY {n}"
    unless ci.name == n do throwError "RAW_KEY_PAYLOAD_ALIAS {n}"
    if forbiddenAlias n ci then throwError "LEGACY_OR_EQUAL_PAYLOAD_GRH_ALIAS {n}"
    let some visible := env.find? n | throwError "MISSING_VISIBLE_DEPENDENCY {n}"
    unless ci.type == visible.type && ci.levelParams == visible.levelParams &&
        ci.value? (allowOpaque := true) == visible.value? (allowOpaque := true) do
      throwError "RAW_DEPENDENCY_IDENTITY_MISMATCH {n}"
    if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_OR_PARTIAL_RAW_DEPENDENCY {n}"
    if n == `ChenSections.manuscript_grh then throwError "LEGACY_GRH_DEPENDENCY {n}"
    if grhFamily n then
      unless canonicalNames.contains n do throwError "NONCANONICAL_GRH_DEPENDENCY {n}"
    match ci with
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (ci.value? (allowOpaque := true)).isSome do
        throwError "MISSING_RAW_VALUE_OR_PROOF {n}"
    | .axiomInfo _ =>
      unless allowed.contains n do throwError "NONSTANDARD_RAW_AXIOM {n}"
    | _ => pure ()
    let mut deps := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then deps := deps ++ v.getUsedConstants
    match ci with
    | .inductInfo v => deps := deps ++ v.ctors.toArray
    | _ => pure ()
    return deps

  -- Independent baseline, never inserted just to manufacture a valid union.
  let mut canonicalTodo : Array Name := #[`Section4Integration.CheckedGRH.manuscript_grh]
  let mut canonicalSeen : NameSet := {}
  let mut canonicalGrh : NameSet := {}
  while !canonicalTodo.isEmpty do
    let n := canonicalTodo.back!
    canonicalTodo := canonicalTodo.pop
    if canonicalSeen.contains n then continue
    canonicalSeen := canonicalSeen.insert n
    let deps ← rawDependencies n
    if canonicalNames.contains n then canonicalGrh := canonicalGrh.insert n
    canonicalTodo := canonicalTodo ++ deps
  unless canonicalGrh.toArray.qsort Name.lt == canonicalNames.qsort Name.lt do
    throwError "CANONICAL_BASELINE_NOT_EXACT_EIGHT"
  logInfo m!"FINAL_CANONICAL_BASELINE nodes={canonicalSeen.toArray.size} names={canonicalGrh.toArray.qsort Name.lt}"

  let mut roots : NameSet := owned
  for n in targets.toArray do roots := roots.insert n
  let mut todo := roots.toArray
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut grh : NameSet := {}
  let mut reverse : NameMap (List Name) := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let deps ← rawDependencies n
    let some ci := env.checked.get.find? n | throwError "RAW_NODE_DISAPPEARED {n}"
    match ci with
    | .axiomInfo _ => axioms := axioms.insert n
    | _ => pure ()
    if canonicalNames.contains n then grh := grh.insert n
    for dep in deps do reverse := reverse.insert dep (n :: (reverse.find? dep).getD [])
    todo := todo ++ deps
  unless grh.toArray.qsort Name.lt == canonicalGrh.toArray.qsort Name.lt do
    throwError "MAIN_RAW_GRH_DIFFERS_FROM_INDEPENDENT_CANONICAL_BASELINE"
  unless axioms.toArray.qsort Name.lt == allowed.qsort Name.lt do
    throwError "RAW_AXIOMS_NOT_EXACT_STANDARD_THREE"

  let analyticPublic : Array Name := #[
    `Ordinary69.Prefix64Level3_000.finite_source_sum,
    `Ordinary69.Tail65.actual_half_normalized_tail_le,
    `Ordinary69.RescaledSifted.normalized_sifted_lower_999462,
    `Ordinary69.SquareAssembly.normalized_square_add_deletion_lt,
    `Ordinary69.Prefix64ActualWindow.actual_prefix_upper,
    `Ordinary69.Prefix64MiddleClosure02.actual_full_window_upper,
    `Ordinary69.Prefix64MiddleClosure02.actual_middle_upper,
    `Ordinary69.Cell69SourceClosure02.actual_ordinary_lower,
    `Ordinary69.Cell69SourceClosure02.cell69_source_ordinary_lower,
    `Ordinary69.Cell69SourceClosure02.original_index_source_ordinary_lower]
  let analyticLabels : Array Name := #[
    `Ordinary69.FinalClosure03ContractCheck.expected_level3,
    `Ordinary69.FinalClosure03ContractCheck.expected_tail,
    `Ordinary69.FinalClosure03ContractCheck.expected_sifted,
    `Ordinary69.FinalClosure03ContractCheck.expected_square,
    `Ordinary69.FinalClosure03ContractCheck.expected_prefix,
    `Ordinary69.FinalClosure03ContractCheck.expected_full_window,
    `Ordinary69.FinalClosure03ContractCheck.expected_actual_middle,
    `Ordinary69.FinalClosure03ContractCheck.expected_actual_ordinary,
    `Ordinary69.FinalClosure03ContractCheck.expected_cell_source,
    `Ordinary69.FinalClosure03ContractCheck.expected_index_source]
  let mut analytic : NameSet := {}
  for n in analyticPublic do
    unless targets.contains n do throwError "ANALYTIC_PUBLIC_LACKS_LITERAL_CONTRACT {n}"
    analytic := analytic.insert n
  for label in analyticLabels do
    let some n := resolved.find? label | throwError "ANALYTIC_SPEC_NOT_RESOLVED {label}"
    unless env.getModuleIdxFor? n == some checkIdx && specNames.contains n &&
        privateSpecLabel? n == some label do
      throwError "ANALYTIC_SPEC_NOT_EXACT_COMPILED_OWNER_AND_NAME {label} {n}"
    analytic := analytic.insert n
  unless analyticPublic.size == 10 && analyticLabels.size == 10 && analytic.toArray.size == 20 do
    throwError "EXACT_TWENTY_ANALYTIC_IDENTITIES_REQUIRED"
  for n in analytic.toArray do
    unless roots.contains n do throwError "ANALYTIC_ROOT_MISSING_FROM_ACTUAL_GRAPH {n}"

  let mut reaches : Array NameSet := #[]
  for g in canonicalNames do
    let mut pending := #[g]
    let mut reached : NameSet := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if reached.contains n then continue
      reached := reached.insert n
      for parent in (reverse.find? n).getD [] do pending := pending.push parent
    reaches := reaches.push reached
  let mut pureCount : Nat := 0
  let mut analyticCount : Nat := 0
  for n in roots.toArray.qsort Name.lt do
    let count := (reaches.filter (fun reached => reached.contains n)).size
    if analytic.contains n then
      unless count == canonicalNames.size do throwError "ANALYTIC_ROOT_NOT_EXACT_CANONICAL8 {n}: {count}"
      analyticCount := analyticCount + 1
      logInfo m!"FINAL_ROOT_POLICY {n} CANONICAL8"
    else
      unless count == 0 do throwError "PURE_OR_UNCLASSIFIED_ROOT_REACHES_GRH {n}: {count}"
      pureCount := pureCount + 1
      logInfo m!"FINAL_ROOT_POLICY {n} ZERO_GRH"
  unless analyticCount == 20 do throwError "ANALYTIC_RESULT_COUNT_DRIFT"

  -- This catches logical declarations visible during execution, not transient
  -- compiler internals after it. That is an explicit meta trust boundary, not a
  -- claim of recursively verifying this verifier with another output object.
  let finalEnv ← getEnv
  let selfAtExit := finalEnv.constants.fold (init := #[]) fun out n _ =>
    if (finalEnv.getModuleIdxFor? n).isNone then out.push n else out
  unless selfAtExit.isEmpty do throwError "VERIFIER_ADDED_LOGICAL_DECLARATIONS {selfAtExit}"
  for modName in modules do
    let some idx := finalEnv.getModuleIdx? modName | throwError "IMPORTED_OWNER_DISAPPEARED {modName}"
    let before := env.constants.fold (init := #[]) fun out n _ =>
      if env.getModuleIdxFor? n == some idx then out.push n else out
    let after := finalEnv.constants.fold (init := #[]) fun out n _ =>
      if finalEnv.getModuleIdxFor? n == some idx then out.push n else out
    unless before.qsort Name.lt == after.qsort Name.lt do
      throwError "IMPORTED_MODULE_INVENTORY_CHANGED {modName}"
  logInfo m!"FINAL_RAW_CLOSURE roots={roots.toArray.size} nodes={seen.toArray.size} axioms={axioms.toArray.qsort Name.lt}"
  logInfo m!"FINAL_PER_ROOT_POLICY zero={pureCount} canonical8={analyticCount}"
  logInfo "FINAL_META_TRUST_BOUNDARY verifier_source_runtime_and_external_input_identity"
  logInfo "COMPLETED_CELLS_ADDED 0"
  logInfo "FINAL_VERIFIER_CHECKS_COMPLETED_NOT_ACCEPTANCE"
