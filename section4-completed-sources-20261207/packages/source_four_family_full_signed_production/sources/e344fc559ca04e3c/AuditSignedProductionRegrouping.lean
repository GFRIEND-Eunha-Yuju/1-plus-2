import SignedProductionRegrouping
import Lean.Util.CollectAxioms
open Lean Elab Command Meta
open Section4 Section4.Strategy Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration Section4Integration.ParametricDoubleRamp
open Section4Integration.SignedProductionRegrouping
open Section4Integration.PrimeWindowPlateau Section4Integration.PrimeWindowRampContract
open Section4Integration.RosserProductionUpperSmoothing
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem expected_coefficients (w : Window) (K : ℕ → ℕ → ℕ → ℝ)
    (Q V : Finset ℕ) :
    literalPair false w K Q V = mass K Q V w.short w.short / 6 +
      mass K Q V w.short (literalLong w) / 2 := rfl

private theorem expected_extra_remainder (w : Window) (K : ℕ → ℕ → ℕ → ℝ)
    (Q V : Finset ℕ) :
    largeCorrection false w K Q V = mass K Q V w.short w.short / 12 := rfl

private theorem expected_literal_boundary (w : Window) (p : ℕ) :
    boundary w p =
      asymmetricG w.transition w.rightWidth w.middle w.upper (Real.log (p:ℝ)) -
      asymmetricG w.transition w.rightWidth (w.middle+w.transition) w.upper
        (Real.log (p:ℝ)) := rfl

private theorem expected_signed_kernel (d : SieveData) (quadratic : Bool)
    (N q r s : ℕ) (b δ : ℝ) :
    d.kernel quadratic N b δ q r s =
      PaperSignedSmoothing.productWeight quadratic d.degree N b δ d.linearScale (q,r,s) *
      integerUpper d.cost d.cap d.primes ((N:ℤ)-(q*r*s:ℕ)) := rfl

private theorem expected_source_geometry (a : PairWidths) (medium : Bool) (b δ z y : ℝ) :
    (a.sourceWindow medium b δ z y).lower = Real.log y ∧
    (a.sourceWindow medium b δ z y).middle = Real.log (familyShortCap medium b δ z y) ∧
    (a.sourceWindow medium b δ z y).upper = Real.log (familyLongCap medium b δ z y) :=
  ⟨rfl,rfl,rfl⟩

private theorem expected_source_remainder (quadratic medium : Bool) (d : SieveData)
    (a : PairWidths) (N : ℕ) (b δ z y : ℝ)
    (hw : (a.sourceWindow medium b δ z y).Valid) :
    sourcePair quadratic medium d a N b δ z y =
      sourceProduction quadratic medium d a N b δ z y -
      sourceRemainder quadratic medium d a N b δ z y :=
  sourcePair_eq_production_sub quadratic medium d a N b δ z y hw

private theorem expected_original_normalized (c : Cell) (hc : c ∈ paperCells)
    (d : Bool → SieveData) (a : Bool → PairWidths) (N T : ℕ) (hcell : InCell c N)
    {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ m, ((a m).sourceWindow m (cellUpper c) δ (paperZ c) (paperY c)).Valid)
    (hr : ∀ m l, ((d m).recipe (a m) l).Valid (quadraticCell c) T (cellUpper c)) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      (Real.log (N:ℝ)*(T:ℝ) + Real.log (N:ℝ) *
        fourFamilyProduction (quadraticCell c) d a N (cellUpper c) δ (paperZ c) (paperY c)) /
        normalizingMass (quadraticCell c) N (paperZ c) :=
  paper_normalized_le_production c hc d a N T hcell hδ hw hr

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for modName in #[`SignedProductionRegrouping] do
    let some idx := env.getModuleIdx? modName | throwError "Missing owned module {modName}"
    let names := env.constants.fold (init := #[]) fun ns n _ =>
      if env.getModuleIdxFor? n == some idx then ns.push n else ns
    if names.isEmpty then throwError "Empty owned module {modName}"
    let mut privateCount : Nat := 0
    for n in names.qsort Name.lt do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      match ci with
      | .axiomInfo _ => throwError "New owned axiom {n}"
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then throwError "Owned unsafe/partial {n}"
      if n.toString.startsWith "_private." then privateCount := privateCount + 1
      let deps ← collectAxioms n
      unless deps.all (allowed.contains ·) do throwError "Unapproved recursive axiom {n}: {deps}"
      logInfo m!"IMPORTED_OWNED_DECL {modName} {n} {deps}"
      roots := roots.push n
    logInfo m!"IMPORTED_OWNED_SUMMARY {modName} total={names.size} private={privateCount} new_axioms=0 unsafe_partial=0 exporting=false"
  let self := env.constants.fold (init := #[]) fun ns n _ =>
    if (env.getModuleIdxFor? n).isNone then ns.push n else ns
  for n in self.qsort Name.lt do
    let some ci := env.find? n | throwError "Missing audit declaration {n}"
    match ci with
    | .axiomInfo _ => throwError "New audit axiom {n}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then throwError "Audit unsafe/partial {n}"
    let deps ← collectAxioms n
    unless deps.all (allowed.contains ·) do throwError "Unapproved audit axiom {n}: {deps}"
    logInfo m!"SELF_OWNED_DECL {n} {deps}"
    roots := roots.push n
  logInfo m!"SELF_OWNED_COUNT {self.size}"
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut rawAxioms : NameSet := {}
  let mut checkedGrh : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing raw kernel dependency {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Raw unsafe/partial {n}"
    if n == `ChenSections.manuscript_grh then throwError "Legacy GRH"
    if (n.toString.splitOn "CheckedGRH").length > 1 then checkedGrh := checkedGrh.insert n
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throwError "Unapproved raw axiom {n}"
      rawAxioms := rawAxioms.insert n
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
    todo := todo ++ ci.type.getUsedConstants
    if let some value := ci.value? (allowOpaque := true) then todo := todo ++ value.getUsedConstants
  logInfo m!"RAW_KERNEL_CLOSURE roots={roots.size} total={seen.toArray.size} axioms={rawAxioms.toArray.qsort Name.lt} checked_grh_count={checkedGrh.toArray.size} unsafe_partial=0"
  for n in checkedGrh.toArray.qsort Name.lt do logInfo m!"REACHABLE_CHECKED_GRH {n}"
