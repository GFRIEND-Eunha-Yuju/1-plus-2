import FinitePrefix435.ProductPrefix564394714112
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
  let some idx := env.getModuleIdx? `FinitePrefix435.ProductPrefix564394714112
    | throwError "Missing prefix splice module"
  let owned : Array Name := kernel.constants.fold (init := #[]) fun acc name _ =>
    if env.getModuleIdxFor? name == some idx then acc.push name else acc
  let targets : Array Name := #[
    ``SmallGoldbach.ProductPrefix564394714112.binaryGoldbachUpTo,
    ``Section4.FiniteImport.binaryGoldbachThrough_564394714112,
    ``Section4.FiniteImport.finiteChenThrough_564394714112]
  let expectedTypes ← liftTermElabM do
    let e0 ← Term.elabType
      (← `(∀ n : Nat, Even n → 4 ≤ n → n ≤ 564394714112 →
        ∃ p q : Nat, p.Prime ∧ q.Prime ∧ p + q = n))
    let e1 ← Term.elabType (← `(Section4.BinaryGoldbachThrough 564394714112))
    let e2 ← Term.elabType (← `(Section4.FiniteChenThrough 564394714112))
    Term.synthesizeSyntheticMVarsNoPostponing
    #[e0, e1, e2].mapM instantiateMVars
  for (name, expected) in targets.zip expectedTypes do
    unless owned.contains name do throwError "Target not owned by splice: {name}"
    let some root := kernel.find? name | throwError "Missing raw theorem {name}"
    match root with
    | .thmInfo _ => pure ()
    | _ => throwError "Target is not a theorem {name}"
    unless root.levelParams.isEmpty && root.type == expected do
      throwError "Literal raw theorem type mismatch {name}: {root.type}"
    logInfo m!"EXACT_SPLICE_TYPE {name}"
  let definitions : Array Name := #[
    ``Section4.BinaryGoldbachThrough, ``Section4.FiniteChenThrough,
    ``Section4.HasRepresentation, ``Section4.GoodComplement]
  let expectedValues ← liftTermElabM do
    let e0 ← Term.elabTerm
      (← `(fun (B : Nat) => ∀ N : Nat, Even N → 4 ≤ N → N ≤ B →
        ∃ p q : Nat, p.Prime ∧ q.Prime ∧ N = p + q)) none
    let e1 ← Term.elabTerm
      (← `(fun (B : Nat) => ∀ N : Nat, Even N → 4 ≤ N → N ≤ B →
        Section4.HasRepresentation N)) none
    let e2 ← Term.elabTerm
      (← `(fun (N : Nat) =>
        ∃ p : Nat, p.Prime ∧ p < N ∧ Section4.GoodComplement (N - p))) none
    let e3 ← Term.elabTerm
      (← `(fun (m : Nat) =>
        m.Prime ∨ ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    #[e0, e1, e2, e3].mapM instantiateMVars
  for (name, expected) in definitions.zip expectedValues do
    let some info := kernel.find? name | throwError "Missing raw definition {name}"
    unless info.value? (allowOpaque := true) == some expected do
      throwError "Literal raw definition mismatch {name}"
    logInfo m!"EXACT_SPLICE_DEFINITION {name}"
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
  logInfo m!"PURE_SPLICE_RAW_PASS bound=564394714112 roots=3 owned={owned.size} types={typeCount} values={valueCount} constructors={ctorCount} GRH=0"

#print axioms SmallGoldbach.ProductPrefix564394714112.binaryGoldbachUpTo
#print axioms Section4.FiniteImport.binaryGoldbachThrough_564394714112
#print axioms Section4.FiniteImport.finiteChenThrough_564394714112
