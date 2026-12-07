import HighWindow01.Top4096
import Lean
import Lean.Util.CollectAxioms

open Lean Elab Command Meta
open Section4 HighWindow01

set_option maxHeartbeats 0
set_option maxRecDepth 32768

-- This command checks only the one new module and its raw dependency closure.
-- It adds no mathematical declarations and does not update finite coverage.
run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let kernel := env.checked.get
  let target := ``HighWindow01.covered
  let some idx := env.getModuleIdx? `HighWindow01.Top4096
    | throwError "Missing candidate module"
  let owned : Array Name := kernel.constants.fold (init := #[]) fun acc name _ =>
    if env.getModuleIdxFor? name == some idx then acc.push name else acc
  unless owned.contains target do
    throwError "Candidate theorem not owned by the candidate module"
  let some root := kernel.find? target | throwError "Missing raw theorem"
  match root with
  | .thmInfo _ => pure ()
  | _ => throwError "Candidate is not a theorem"
  let expected ← liftTermElabM do
    let e ← Term.elabType
      (← `(∀ j : Nat, j < 4096 →
        Section4.HasRepresentation (3988711817860847632 + 2 * j)))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  unless root.levelParams.isEmpty && root.type == expected do
    throwError "Literal raw theorem type mismatch: {root.type}"
  let intervalTarget := ``HighWindow01.interval
  unless owned.contains intervalTarget do
    throwError "Interval theorem not owned by the candidate module"
  let some rawInterval := kernel.find? intervalTarget | throwError "Missing raw interval"
  match rawInterval with
  | .thmInfo _ => pure ()
  | _ => throwError "Interval candidate is not a theorem"
  let expectedInterval ← liftTermElabM do
    let e ← Term.elabType
      (← `(∀ (N : Nat) (he : Even N)
        (hlo : 3988711817860847632 ≤ N) (hhi : N < 3988711817860855824),
        Section4.HasRepresentation N))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  unless rawInterval.levelParams.isEmpty && rawInterval.type == expectedInterval do
    throwError "Literal raw half-open interval mismatch: {rawInterval.type}"
  let expectedRepresentation ← liftTermElabM do
    let e ← Term.elabTerm
      (← `(fun (N : Nat) =>
        ∃ p : Nat, p.Prime ∧ p < N ∧ Section4.GoodComplement (N - p))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let some representation := kernel.find? ``Section4.HasRepresentation
    | throwError "Missing raw HasRepresentation definition"
  unless representation.value? (allowOpaque := true) == some expectedRepresentation do
    throwError "Literal raw HasRepresentation definition mismatch"
  let expectedComplement ← liftTermElabM do
    let e ← Term.elabTerm
      (← `(fun (m : Nat) =>
        m.Prime ∨ ∃ q r : Nat, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let some complement := kernel.find? ``Section4.GoodComplement
    | throwError "Missing raw GoodComplement definition"
  unless complement.value? (allowOpaque := true) == some expectedComplement do
    throwError "Literal raw GoodComplement definition mismatch"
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
    if (name.toString.toLower.splitOn "grh").length > 1 then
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
  logInfo m!"PURE_RAW_PASS interval=[3988711817860847632,3988711817860855824) even_slots=4096 owned={owned.size} types={typeCount} values={valueCount} constructors={ctorCount} GRH=0"

#print axioms HighWindow01.covered
#print axioms HighWindow01.interval
