import SignedProductionCharacters
import Lean.Util.CollectAxioms
open Lean Elab Command Meta
open scoped BigOperators Classical
open Section4 Section4.Strategy Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration Section4Integration.ParametricDoubleRamp
open Section4Integration.PrimeWindowPlateau
open Section4Integration.SignedProductionRegrouping
open Section4Integration.SignedProductionBoundary
open Section4Integration.SignedProductionCharacters
open Section4Integration.RetainedFiniteFamilies
open Section4Integration.RosserProductionUpperSmoothing
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem expected_source_weight (d : SieveData) (w : Window)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (q r s : ℕ) :
    weight d w quadratic N b δ (q,r,s) =
      PaperSignedSmoothing.productWeight quadratic d.degree N b δ d.linearScale (q,r,s) *
        (w.whole r*w.whole s/4 + w.short r*tent w s/2) := rfl

private theorem expected_integer_complement (d : SieveData) (w : Window) (hw : w.Valid)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ) :
    signedProduction d w quadratic N b δ Q V =
      ∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
        weight d w quadratic N b δ (q,r,s) *
          integerUpper d.cost d.cap d.primes ((N:ℤ)-(q*r*s:ℕ)) := by
  simpa only [weightedUpper, carrier, product, Finset.sum_product] using
    signedProduction_eq_weightedUpper d w hw quadratic N b δ Q V

private theorem expected_complete_characters (d : SieveData) (w : Window) (hw : w.Valid)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ)
    (hp : PrimeTable d.primes) (hNP : N.Coprime d.primes.prod) :
    (signedProduction d w quadratic N b δ Q V : ℂ) =
      ∑ α : DirichletCharacter ℂ 1, ∑ χ : DirichletCharacter ℂ d.primes.prod,
        retained (carrier Q V) product (weight d w quadratic N b δ)
          d.cost d.cap d.primes N α χ :=
  signedProduction_eq_retained d w hw quadratic N b δ Q V hp hNP

private theorem expected_entire_product_gate (d : SieveData) (w : Window)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ) :
    principalProduction d w quadratic N b δ Q V =
      ∑ k ∈ divisorSet d.primes,
        (lambda d.cost true d.cap d.primes k : ℝ)/(k.totient : ℝ) *
          (∑ t ∈ carrier Q V, if (t.1*t.2.1*t.2.2).Coprime k then
            weight d w quadratic N b δ t else 0) :=
  principalProduction_eq_gated_divisor_sum d w quadratic N b δ Q V

private theorem expected_source_principal (quadratic medium : Bool) (d : SieveData)
    (a : PairWidths) (N : ℕ) (b δ z y : ℝ) :
    sourcePrincipal quadratic medium d a N b δ z y =
      principalProduction d (a.sourceWindow medium b δ z y) quadratic N b δ
        (SourcePrimeTriples.firstPrimes medium N b δ z y)
        (symmetricPrimes (a.sourceWindow medium b δ z y) N) := rfl

private theorem expected_original_normalized (c : Cell) (hc : c ∈ paperCells)
    (d : Bool → SieveData) (a : Bool → PairWidths) (N T : ℕ) (hcell : InCell c N)
    {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ m, ((a m).sourceWindow m (cellUpper c) δ (paperZ c) (paperY c)).Valid)
    (hr : ∀ m l, ((d m).recipe (a m) l).Valid (quadraticCell c) T (cellUpper c))
    (hNP : ∀ m, N.Coprime (d m).primes.prod) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      (Real.log (N:ℝ)*(T:ℝ) + Real.log (N:ℝ) *
        ((sourcePrincipal (quadraticCell c) true (d true) (a true) N
            (cellUpper c) δ (paperZ c) (paperY c) +
          ‖sourceNonprincipal (quadraticCell c) true (d true) (a true) N
            (cellUpper c) δ (paperZ c) (paperY c)‖) +
         (sourcePrincipal (quadraticCell c) false (d false) (a false) N
            (cellUpper c) δ (paperZ c) (paperY c) +
          ‖sourceNonprincipal (quadraticCell c) false (d false) (a false) N
            (cellUpper c) δ (paperZ c) (paperY c)‖))) /
        normalizingMass (quadraticCell c) N (paperZ c) :=
  paper_normalized_le_principal_nonprincipal c hc d a N T hcell hδ hw hr hNP

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for modName in #[`SignedProductionCharacters] do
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

