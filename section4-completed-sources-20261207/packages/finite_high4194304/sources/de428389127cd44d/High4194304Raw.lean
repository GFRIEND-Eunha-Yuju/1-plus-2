import Compression01.High4194304
import Lean
import Lean.Util.CollectAxioms

open Lean Elab Command Meta

set_option maxHeartbeats 0
set_option maxRecDepth 32768

-- This command inspects the actual kernel declarations without adding theorems.
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let kernel := env.checked.get
  let some helperIdx := env.getModuleIdx? `Compression01.ProductTile
    | throwError "Missing product-tile module"
  let some leafIdx := env.getModuleIdx? `Compression01.High4194304
    | throwError "Missing numerical leaf module"
  let helperOwned : Array Name := kernel.constants.fold (init := #[]) fun acc name _ =>
    if env.getModuleIdxFor? name == some helperIdx then acc.push name else acc
  let leafOwned : Array Name := kernel.constants.fold (init := #[]) fun acc name _ =>
    if env.getModuleIdxFor? name == some leafIdx then acc.push name else acc
  unless !helperOwned.isEmpty && !leafOwned.isEmpty do
    throwError "Empty candidate ownership"
  let owned := helperOwned ++ leafOwned
  let targets : Array Name := #[
    ``Compression01.High4194304.covered,
    ``Compression01.High4194304.pool_primes,
    ``Compression01.High4194304.anchors_checked,
    ``Compression01.High4194304.fullmask]
  let expectedTypes ← liftTermElabM do
    let e0 ← Term.elabType
      (← `(∀ j : Nat, j < 4194304 →
        Section4.HasRepresentation (3988711817852459024 + 2 * j)))
    let e1 ← Term.elabType (← `(∀ p : Nat,
      Compression01.High4194304.pool.contains p = true → p.Prime))
    let e2 ← Term.elabType (← `(
      Compression01.High4194304.rows.all
        (Compression01.anchorOK Compression01.High4194304.pool 3988711817852196877) = true))
    let e3 ← Term.elabType (← `(
      ((SmallGoldbach.translates SmallGoldbach.WideSource22.bits
          (Compression01.High4194304.rows.map Compression01.ProductAnchor.offset) >>> 131072) &&&
          (2 ^ 4194304 - 1)) = 2 ^ 4194304 - 1))
    Term.synthesizeSyntheticMVarsNoPostponing
    #[e0, e1, e2, e3].mapM instantiateMVars
  for (name, expected) in targets.zip expectedTypes do
    unless owned.contains name do throwError "Target not owned by candidate: {name}"
    let some root := kernel.find? name | throwError "Missing raw theorem {name}"
    match root with
    | .thmInfo _ => pure ()
    | _ => throwError "Target is not a theorem {name}"
    unless root.levelParams.isEmpty && root.type == expected do
      throwError "Literal raw theorem type mismatch {name}: {root.type}"
    logInfo m!"EXACT_COMPRESSION_TYPE {name}"
  let definitions : Array Name := #[``Section4.HasRepresentation, ``Section4.GoodComplement]
  let expectedValues ← liftTermElabM do
    let e0 ← Term.elabTerm
      (← `(fun (N : Nat) =>
        ∃ p : Nat, p.Prime ∧ p < N ∧ Section4.GoodComplement (N - p))) none
    let e1 ← Term.elabTerm
      (← `(fun (m : Nat) =>
        m.Prime ∨ ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    #[e0, e1].mapM instantiateMVars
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
  logInfo m!"PURE_COMPRESSION_RAW_PASS roots=4 definitions=2 GRH=0 owned={owned.size} types={typeCount} values={valueCount} constructors={ctorCount}"

#print axioms Compression01.High4194304.covered
#print axioms Compression01.High4194304.pool_primes
#print axioms Compression01.High4194304.anchors_checked
#print axioms Compression01.High4194304.fullmask
