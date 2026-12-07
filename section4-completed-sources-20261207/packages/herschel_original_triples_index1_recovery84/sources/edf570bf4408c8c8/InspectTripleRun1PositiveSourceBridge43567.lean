import AuditTripleRun1PositiveSourceBridge43567
import Lean.Util.CollectAxioms
/-!
SOURCE_ONLY recovery67: not compiled, replayed or accepted.
The unchanged main64 source is pinned by reports/SOURCE-ONLY67.json.
Identities forbid the exact canonical GRH; four bound APIs require it per root.
All other owned declarations still receive independent raw safety checks.
Imported canonical identity and repaired G0 lineage need external frozen pins.
-/
open Lean Elab Command Meta
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let canonicalGrh : Name := `Section4Integration.CheckedGRH.manuscript_grh
  let identityRoots : Array Name := #[
    `Section4Integration.Run1PrincipalSource64.sourceMass_eq,
    `Section4Integration.Run1PrincipalSource64.principalAllowance_eq,
    `Section4Integration.Run1PrincipalSource64.normalizedPrincipal_eq]
  let boundRoots : Array Name := #[
    `Section4Integration.Run1PrincipalSource64.normalizedPrincipal_le,
    `Section4Integration.Run1PrincipalSource64.actual_principal_characters_le_joint,
    `Section4Integration.Run1PrincipalSource64.triples_upper,
    `Section4Integration.Run1PrincipalSource64.positiveTripleSum_le]
  let apiRoots := identityRoots ++ boundRoots
  let some mainIdx := env.getModuleIdx? `TripleRun1PositiveSourceBridge43564
    | throwError "Missing unchanged main64 module"
  for root in apiRoots do
    unless env.getModuleIdxFor? root == some mainIdx do
      throwError "API root is not owned by unchanged main64: {root}"
    let some ci := env.checked.get.find? root
      | throwError "Missing raw API root {root}"
    match ci with
    | .thmInfo _ => pure ()
    | _ => throwError "API root is not a kernel theorem: {root}"
  let mut ownedRoots : Array Name := #[]
  for modName in #[`TripleRun1PositiveSourceBridge43564, `AuditTripleRun1PositiveSourceBridge43567] do
    let some idx := env.getModuleIdx? modName
      | throwError "Missing required module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    ownedRoots := ownedRoots ++ names
    let mut privateCount : Nat := 0
    for n in names.qsort Name.lt do
      let some ci := env.checked.get.find? n
        | throwError "Missing raw owned declaration {n}"
      match ci with
      | .axiomInfo _ => throwError "New owned axiom forbidden: {n}"
      | _ => pure ()
      if n.toString.startsWith "_private." then
        privateCount := privateCount + 1
      let deps ← collectAxioms n
      unless deps.all (allowed.contains ·) do
        throwError "Non-whitelisted transitive axioms {n}: {deps}"
      logInfo m!"IMPORTED_OWNED_DECL {modName} {n} {deps}"
    logInfo m!"IMPORTED_OWNED_SUMMARY {modName} total={names.size} private={privateCount} new_axioms=0 exporting=false"
  -- The worklist, visited set and GRH flag are NEW for every owned root.
  -- No union closure, imported module membership or name substring pays an API policy.
  let mut checkedApi : Nat := 0
  for root in ownedRoots.qsort Name.lt do
    let forbidGrh := identityRoots.contains root
    let requireGrh := boundRoots.contains root
    let policy := if forbidGrh then "FORBID_CANONICAL_GRH"
      else if requireGrh then "REQUIRE_CANONICAL_GRH" else "RAW_SAFETY_ONLY"
    logInfo m!"RAW_ROOT_BEGIN {root} policy={policy}"
    let mut todo : Array Name := #[root]
    let mut seen : NameSet := {}
    let mut rawAxioms : NameSet := {}
    let mut reachedCanonical := false
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.checked.get.find? n
        | throwError "Missing raw kernel dependency root={root} dependency={n}"
      if n == `ChenSections.manuscript_grh then
        throwError "Legacy GRH dependency forbidden root={root} dependency={n}"
      if n == canonicalGrh then
        reachedCanonical := true
      match ci with
      | .axiomInfo _ =>
        unless allowed.contains n do
          throwError "Non-whitelisted raw kernel axiom root={root} axiom={n}"
        rawAxioms := rawAxioms.insert n
      | .inductInfo v => todo := todo ++ v.ctors.toArray
      | _ => pure ()
      todo := todo ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        todo := todo ++ value.getUsedConstants
      else
        match ci with
        | .thmInfo _ => throwError "Missing raw theorem body root={root} dependency={n}"
        | .defnInfo _ => throwError "Missing raw definition body root={root} dependency={n}"
        | .opaqueInfo _ => throwError "Missing raw opaque body root={root} dependency={n}"
        | _ => pure ()
    if forbidGrh && reachedCanonical then
      throwError "Identity unexpectedly depends on canonical CheckedGRH: {root}"
    if requireGrh && !reachedCanonical then
      throwError "Required canonical CheckedGRH absent from this root: {root}"
    logInfo m!"RAW_ROOT_PASS {root} policy={policy} total={seen.toArray.size} axioms={rawAxioms.toArray.qsort Name.lt} canonical={canonicalGrh} reached={reachedCanonical}"
    if apiRoots.contains root then
      checkedApi := checkedApi + 1
      logInfo m!"API_ROOT_PASS {root} policy={policy}"
  unless checkedApi == 7 do
    throwError "API policy coverage mismatch: expected 7, got {checkedApi}"
  logInfo m!"RAW_POLICY_AUDIT_COMPLETE required_api=7 checked_api={checkedApi} owned={ownedRoots.size} exporting=false"

#check Section4Integration.Run1PrincipalSource64.sourceMass_eq
#print axioms Section4Integration.Run1PrincipalSource64.sourceMass_eq
#check Section4Integration.Run1PrincipalSource64.principalAllowance_eq
#print axioms Section4Integration.Run1PrincipalSource64.principalAllowance_eq
#check Section4Integration.Run1PrincipalSource64.normalizedPrincipal_eq
#print axioms Section4Integration.Run1PrincipalSource64.normalizedPrincipal_eq
#check Section4Integration.Run1PrincipalSource64.normalizedPrincipal_le
#print axioms Section4Integration.Run1PrincipalSource64.normalizedPrincipal_le
#check Section4Integration.Run1PrincipalSource64.actual_principal_characters_le_joint
#print axioms Section4Integration.Run1PrincipalSource64.actual_principal_characters_le_joint
#check Section4Integration.Run1PrincipalSource64.triples_upper
#print axioms Section4Integration.Run1PrincipalSource64.triples_upper
#check Section4Integration.Run1PrincipalSource64.positiveTripleSum_le
#print axioms Section4Integration.Run1PrincipalSource64.positiveTripleSum_le

-- SOURCE_ONLY exact-type checks; these add no numerical hypothesis.
open Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1GroupedCharacters
open scoped BigOperators Classical
noncomputable section
example (N : ℕ) :
    TripleRun1FiveGroupPrincipal435.sourceMass N =
      Section4Integration.Run1MeanEulerNormalization.sourceMass N 1 :=
  Section4Integration.Run1PrincipalSource64.sourceMass_eq N
example : TripleRun1CompletePrincipal435.principalAllowance =
    Section4Integration.Run1ActualJointReduction.principalAllowance :=
  Section4Integration.Run1PrincipalSource64.principalAllowance_eq
example (N : ℕ) :
    Section4Integration.Run1ActualJointReduction.normalizedPrincipal N =
      (Real.log (N : ℝ) / TripleRun1FiveGroupPrincipal435.sourceMass N) *
        (∑ j : Fin 5, groupPrincipal N 1 j) :=
  Section4Integration.Run1PrincipalSource64.normalizedPrincipal_eq N
example {N : ℕ} (hc : InCell (cell 1) N) :
    Section4Integration.Run1ActualJointReduction.normalizedPrincipal N ≤
      (Section4Integration.Run1ActualJointReduction.principalAllowance : ℝ) :=
  Section4Integration.Run1PrincipalSource64.normalizedPrincipal_le hc
example {N : ℕ} (hc : InCell (cell 1) N) :
    Section4Integration.Run1ActualJointReduction.normalizedPrincipal N ≤
      (222259034526633 : ℝ) / 1250000000000000 := by
  convert Section4Integration.Run1PrincipalSource64.normalizedPrincipal_le hc using 1 <;>
    norm_num [Section4Integration.Run1ActualJointReduction.principalAllowance]
example {N : ℕ} (hc : InCell (cell 1) N) :
    (Real.log (N : ℝ) / Section4Integration.Run1MeanEulerNormalization.sourceMass N 1) *
      (∑ j : Fin 5, groupPrincipal N 1 j) +
    (Real.log (N : ℝ) / Section4Integration.Run1MeanEulerNormalization.sourceMass N 1) *
      (∑ j : Fin 5, ‖groupNonprincipal N 1 j‖) ≤ (jointAllowance 1 : ℝ) :=
  Section4Integration.Run1PrincipalSource64.actual_principal_characters_le_joint hc
example {N : ℕ} (hc : InCell (cell 1) N) :
    positiveTripleSum (quadraticCell (cell 1)) N (paperZ (cell 1)) (paperY (cell 1)) /
      normalizingMass (quadraticCell (cell 1)) N (paperZ (cell 1)) ≤
        ((cell 1).principal : ℝ) / valueScale + ((cell 1).character : ℝ) / valueScale +
          ((cell 1).endpoint : ℝ) / valueScale :=
  Section4Integration.Run1PrincipalSource64.triples_upper hc
example {N : ℕ} (hc : InCell (cell 1) N) :
    positiveTripleSum (quadraticCell (cell 1)) N (paperZ (cell 1)) (paperY (cell 1)) ≤
      (((cell 1).principal : ℝ) / valueScale + ((cell 1).character : ℝ) / valueScale +
        ((cell 1).endpoint : ℝ) / valueScale) *
      normalizingMass (quadraticCell (cell 1)) N (paperZ (cell 1)) :=
  Section4Integration.Run1PrincipalSource64.positiveTripleSum_le hc
end
