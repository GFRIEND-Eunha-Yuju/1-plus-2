import Section4Integration.Run2PrincipalConclusion
import Lean.Util.CollectAxioms
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open Lean Elab Command
open Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1MeanEulerNormalization
open scoped BigOperators
open Section4Integration.ThirdCellOrdinarySource

/- Expected types are independent copied contracts, not inferred from the target.
Raw type equality below rejects a target that discards the explicit hp binder. -/
private theorem expected_cell_two_eq_thirdCell : cell (2 : Fin 16) = thirdCell := by
  exact Section4Integration.Run2PrincipalConclusion.cell_two_eq_thirdCell

private theorem expected_original_interval (N : ℕ) :
    InCell (cell 2) N ↔ 173 / 4 ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ 347 / 8 := by
  exact Section4Integration.Run2PrincipalConclusion.original_interval N

private theorem expected_actual_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell (cell 2) N) :
    ((cell 2).ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell (cell 2)) N (paperZ (cell 2)) (paperY (cell 2)) /
        normalizingMass (quadraticCell (cell 2)) N (paperZ (cell 2)) := by
  exact Section4Integration.Run2PrincipalConclusion.actual_ordinary_lower N he hc

private theorem expected_printed_gap :
    ((cell 2).ordinary : ℝ) / valueScale -
      (((cell 2).principal : ℝ) / valueScale +
       ((cell 2).character : ℝ) / valueScale +
       ((cell 2).endpoint : ℝ) / valueScale) = (8843916 / 1000000000 : ℝ) := by
  exact Section4Integration.Run2PrincipalConclusion.printed_gap

private theorem expected_desired_normalized_lower_of_principal {N : ℕ}
    (he : Even N) (hc : InCell (cell 2) N)
    (hp : PrincipalCell2Contract.normalizedPrincipal N ≤ (PrincipalCell2Contract.originalBudget : ℝ)) :
    (8843916 / 1000000000 : ℝ) ≤
      desiredWeight (quadraticCell (cell 2)) N /
        normalizingMass (quadraticCell (cell 2)) N (paperZ (cell 2)) := by
  exact Section4Integration.Run2PrincipalConclusion.desired_normalized_lower_of_principal he hc hp

private theorem expected_has_representation_of_principal {N : ℕ}
    (he : Even N) (hc : InCell (cell 2) N)
    (hp : PrincipalCell2Contract.normalizedPrincipal N ≤ (PrincipalCell2Contract.originalBudget : ℝ)) : HasRepresentation N := by
  exact Section4Integration.Run2PrincipalConclusion.has_representation_of_principal he hc hp

private theorem expected_additive_of_principal {N : ℕ} (he : Even N)
    (hlo : 173 / 4 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 347 / 8)
    (hp : PrincipalCell2Contract.normalizedPrincipal N ≤ (PrincipalCell2Contract.originalBudget : ℝ)) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ N = p + q * r := by
  exact Section4Integration.Run2PrincipalConclusion.additive_of_principal he hlo hhi hp

private theorem expected_principal_budget_exact :
    ((cell 2).principal : ℝ) / valueScale =
      (PrincipalCell2Contract.originalBudget : ℝ) := by
  exact Section4Integration.Run2PrincipalConclusion.principal_budget_exact

private theorem expected_actual_normalized_triples_upper_of_principal {N : ℕ}
    (hc : InCell (cell 2) N)
    (hp : PrincipalCell2Contract.normalizedPrincipal N ≤
      (PrincipalCell2Contract.originalBudget : ℝ)) :
    positiveTripleSum (quadraticCell (cell 2)) N (paperZ (cell 2)) (paperY (cell 2)) /
        normalizingMass (quadraticCell (cell 2)) N (paperZ (cell 2)) ≤
      ((cell 2).principal : ℝ) / valueScale +
      ((cell 2).character : ℝ) / valueScale +
      ((cell 2).endpoint : ℝ) / valueScale := by
  exact Section4Integration.Run2PrincipalConclusion.actual_normalized_triples_upper_of_principal hc hp

private theorem auditPrivateAnchor : True := True.intro

def principalExpectedTypes : List (Lean.Name × Lean.Name) := [
  (`Section4Integration.Run2PrincipalConclusion.principal_budget_exact, ``expected_principal_budget_exact),
  (`Section4Integration.Run2PrincipalConclusion.actual_normalized_triples_upper_of_principal, ``expected_actual_normalized_triples_upper_of_principal),
  (`Section4Integration.Run2PrincipalConclusion.cell_two_eq_thirdCell, ``expected_cell_two_eq_thirdCell),
  (`Section4Integration.Run2PrincipalConclusion.original_interval, ``expected_original_interval),
  (`Section4Integration.Run2PrincipalConclusion.actual_ordinary_lower, ``expected_actual_ordinary_lower),
  (`Section4Integration.Run2PrincipalConclusion.printed_gap, ``expected_printed_gap),
  (`Section4Integration.Run2PrincipalConclusion.desired_normalized_lower_of_principal, ``expected_desired_normalized_lower_of_principal),
  (`Section4Integration.Run2PrincipalConclusion.has_representation_of_principal, ``expected_has_representation_of_principal),
  (`Section4Integration.Run2PrincipalConclusion.additive_of_principal, ``expected_additive_of_principal)]

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless principalExpectedTypes.length == 9 do throwError "Expected nine fixed type contracts"
  for (target, expected) in principalExpectedTypes do
    let some t := env.find? target | throwError "Missing target {target}"
    let some e := env.find? expected | throwError "Missing expected type {expected}"
    match t, e with
    | .thmInfo _, .thmInfo _ => pure ()
    | _, _ => throwError "Contract must compare theorems {target}"
    unless t.type == e.type do throwError "Exact type changed (including hp) {target}"
    logInfo m!"EXACT_TYPE_CONTRACT {target}"
  logInfo m!"EXPLICIT_PRINCIPAL_PREMISES 4"
  let mut roots : Array Name := #[]
  for modName in #[`Section4Integration.Run2PrincipalConclusion] do
    let some idx := env.getModuleIdx? modName | throwError "Missing owned module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    unless names.size == 11 do
      throwError "Unexpected owned count {modName}: {names.size}; inventory={names}"
    for n in names.qsort Name.lt do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      match ci with
      | .axiomInfo _ => throwError "New owned axiom {n}"
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial owned {n}"
      let deps ← collectAxioms n
      unless deps.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {deps}"
      roots := roots.push n
      logInfo m!"OWNED_DECL {modName} {n} {deps}"
    logInfo m!"OWNED_COUNT {modName} {names.size}"
  let own := env.constants.fold (init := #[]) fun ns n _ =>
    if (env.getModuleIdxFor? n).isNone then ns.push n else ns
  unless own.size == 11 do throwError "Unexpected self count {own.size}"
  for n in own.qsort Name.lt do
    let some ci := env.find? n | throwError "Missing self declaration {n}"
    match ci with
    | .axiomInfo _ => throwError "New self axiom {n}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial self {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do throwError "Unexpected self axioms {n}: {deps}"
    roots := roots.push n
    logInfo m!"SELF_DECL {n} {deps}"
  logInfo m!"SELF_COUNT {own.size}"
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut checkedGrh : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing raw kernel declaration {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial raw dependency {n}"
    if (n.toString.splitOn "CheckedGRH").length > 1 then checkedGrh := checkedGrh.insert n
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throwError "Unexpected raw kernel axiom {n}"
      axioms := axioms.insert n
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
    todo := todo ++ ci.type.getUsedConstants
    if let some value := ci.value? (allowOpaque := true) then
      todo := todo ++ value.getUsedConstants
  if seen.contains `ChenSections.manuscript_grh then throwError "Unchecked legacy GRH reached"
  unless checkedGrh.toArray.size == 1 && checkedGrh.contains `Section4Integration.CheckedGRH.manuscript_grh do
    throwError "Expected exactly the genuine CheckedGRH theorem, found {checkedGrh.toArray}"
  unless axioms.toArray.size == 3 do throwError "Expected exactly three whitelisted axioms"
  logInfo m!"RAW_KERNEL_CLOSURE roots={roots.size} total={seen.toArray.size} axioms={axioms.toArray.qsort Name.lt} checked_grh_count={checkedGrh.toArray.size}"
  logInfo m!"REACHABLE_CHECKED_GRH Section4Integration.CheckedGRH.manuscript_grh"
  logInfo m!"UNSAFE_PARTIAL_REACHABLE 0"
  logInfo m!"COMPLETED_CELLS_ADDED 0"
