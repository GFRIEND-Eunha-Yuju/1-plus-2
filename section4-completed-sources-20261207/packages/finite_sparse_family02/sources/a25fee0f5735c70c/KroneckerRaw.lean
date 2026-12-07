import CompressionFamily02.Kronecker
import Lean
import Lean.Util.CollectAxioms

open Lean Elab Command Meta
set_option maxHeartbeats 0
set_option maxRecDepth 32768

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let kernel := env.checked.get
  let some owner := env.getModuleIdx? `CompressionFamily02.Kronecker
    | throwError "Missing family module"
  let some arithmetic := env.getModuleIdx? `CompressionFamily02.Affine
    | throwError "Missing arithmetic module"
  let owned : Array Name := kernel.constants.fold (init := #[]) fun acc name _ =>
    if env.getModuleIdxFor? name == some owner || env.getModuleIdxFor? name == some arithmetic then acc.push name else acc
  unless !owned.isEmpty do throwError "Empty candidate ownership"
  let targets : Array Name := #[
    ``CompressionFamily02.represented,
    ``CompressionFamily02.in_original_gap,
    ``CompressionFamily02.target_injective,
    ``CompressionFamily02.selected_sound,
    ``CompressionFamily02.selected_complete,
    ``CompressionFamily02.not_full_gap,
    ``CompressionFamily02.original_tile_scale]
  let expectedTypes ← liftTermElabM do
    let e0 ← Term.elabType (← `(∀ s : CompressionFamily02.Seed × CompressionFamily02.Seed,
      Section4.HasRepresentation (CompressionFamily02.target s)))
    let e1 ← Term.elabType (← `(∀ s : CompressionFamily02.Seed × CompressionFamily02.Seed,
      Even (CompressionFamily02.target s) ∧ 564386325504 < CompressionFamily02.target s ∧
      CompressionFamily02.target s ≤ 3988711817860855822))
    let e2 ← Term.elabType (← `(Function.Injective CompressionFamily02.target))
    let e3 ← Term.elabType (← `(∀ {N : Nat}, CompressionFamily02.selected N = true →
      Section4.HasRepresentation N))
    let e4 ← Term.elabType (← `(∀ s : CompressionFamily02.Seed × CompressionFamily02.Seed,
      CompressionFamily02.selected (CompressionFamily02.target s) = true))
    let e5 ← Term.elabType (← `(CompressionFamily02.selected 3988711817860855822 = false))
    let e6 ← Term.elabType (← `((1994355626737265159 : Nat) = 475491434749 * 4194304 + 3795463 ∧
      0 < (3795463 : Nat) ∧ 3795463 < 4194304))
    Term.synthesizeSyntheticMVarsNoPostponing
    #[e0, e1, e2, e3, e4, e5, e6].mapM instantiateMVars
  for (name, expected) in targets.zip expectedTypes do
    unless owned.contains name do throwError "Target not owned by candidate: {name}"
    let some root := kernel.find? name | throwError "Missing raw theorem {name}"
    match root with
    | .thmInfo _ => pure ()
    | _ => throwError "Target is not a theorem {name}"
    unless root.levelParams.isEmpty && root.type == expected do
      throwError "Literal raw theorem type mismatch {name}: {root.type}"
    logInfo m!"EXACT_COMPRESSION_TYPE {name}"
  let definitions : Array Name := #[``Section4.HasRepresentation, ``Section4.GoodComplement,
    ``CompressionFamily02.Seed, ``CompressionFamily02.target,
    ``CompressionFamily02.axis, ``CompressionFamily02.selected]
  let expectedValues ← liftTermElabM do
    let e0 ← Term.elabTerm
      (← `(fun (N : Nat) =>
        ∃ p : Nat, p.Prime ∧ p < N ∧ Section4.GoodComplement (N - p))) none
    let e1 ← Term.elabTerm
      (← `(fun (m : Nat) =>
        m.Prime ∨ ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r)) none
    let e2 ← Term.elabTerm (← `({i : Nat // i < 4197491 ∧
      SmallGoldbach.WideSource22.bits.testBit i = true})) none
    let e3 ← Term.elabTerm (← `(fun (s : CompressionFamily02.Seed × CompressionFamily02.Seed) =>
      (3 + 2 * s.1.val) + 418737644993 * (3 + 2 * s.2.val))) none
    let e4 ← Term.elabTerm (← `(fun (p : Nat) =>
      decide (3 ≤ p ∧ p ≤ 8394983 ∧ p % 2 = 1) &&
        SmallGoldbach.WideSource22.bits.testBit ((p - 3) / 2))) none
    let e5 ← Term.elabTerm (← `(fun (N : Nat) =>
      CompressionFamily02.axis (N % 418737644993) &&
      CompressionFamily02.axis (N / 418737644993))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    #[e0, e1, e2, e3, e4, e5].mapM instantiateMVars
  for (name, expected) in definitions.zip expectedValues do
    let some info := kernel.find? name | throwError "Missing raw definition {name}"
    unless info.value? (allowOpaque := true) == some expected do
      throwError "Literal raw definition mismatch {name}"
    logInfo m!"EXACT_COMPRESSION_DEFINITION {name}"
  for name in owned do
    let some raw := kernel.find? name | throwError "Missing owned raw constant {name}"
    let some visible := env.find? name | throwError "Missing owned visible constant {name}"
    unless raw.type == visible.type && raw.levelParams == visible.levelParams &&
        raw.value? (allowOpaque := true) == visible.value? (allowOpaque := true) do
      throwError "Owned visible/raw mismatch {name}"
    if raw.isUnsafe || raw.isPartial then
      throwError "Unsafe or partial candidate declaration {name}"
    match raw with
    | .axiomInfo _ => throwError "New candidate axiom {name}"
    | _ => pure ()
    logInfo m!"OWNED_RAW {name}"
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut pending := owned
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut typeCount : Nat := 0
  let mut valueCount : Nat := 0
  let mut ctorCount : Nat := 0
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    -- Match GRH name components; ordinary congrHom names are unrelated.
    if (name.toString.toLower.splitOn ".").any (fun part =>
        part == "grh" || part.startsWith "grh_" || part.endsWith "grh" ||
        part.startsWith "checkedgrh") then
      throwError "GRH reached in raw closure: {name}"
    let some info := kernel.find? name | throwError "Missing raw closure constant {name}"
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial raw closure constant {name}"
    pending := pending ++ info.type.getUsedConstants
    typeCount := typeCount + 1
    if let some value := info.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
      valueCount := valueCount + 1
    match info with
    | .axiomInfo _ =>
        unless allowed.contains name do throwError "Forbidden raw axiom {name}"
        axioms := axioms.insert name
    | .inductInfo val =>
        pending := pending ++ val.all.toArray ++ val.ctors.toArray
    | .ctorInfo val =>
        pending := pending.push val.induct
        ctorCount := ctorCount + 1
    | .recInfo val =>
        pending := pending ++ val.all.toArray
        for rule in val.rules do
          pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"RAW_AXIOMS {axioms.toArray.qsort Name.lt}"
  logInfo m!"PURE_FAMILY02_RAW_PASS roots=7 definitions=6 GRH=0 owned={owned.size} types={typeCount} values={valueCount} constructors={ctorCount}"


#print axioms CompressionFamily02.represented
#print axioms CompressionFamily02.in_original_gap
#print axioms CompressionFamily02.target_injective
#print axioms CompressionFamily02.selected_sound
#print axioms CompressionFamily02.selected_complete
#print axioms CompressionFamily02.not_full_gap
#print axioms CompressionFamily02.original_tile_scale
