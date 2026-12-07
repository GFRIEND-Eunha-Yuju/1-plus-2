import SignedProductionPrimeGate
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

open Section4Integration.SignedProductionPrimeGate

private theorem expected_table_support (w : Window) (N T : ℕ) (ps : List ℕ)
    (hp : PrimeTable ps) (hb : ∀ p ∈ ps, p ≤ T)
    (hshort : (T : ℝ) < Real.exp (w.lower-w.leftWidth))
    (hlong : (T : ℝ) < Real.exp (w.middle-w.transition)) :
    ∀ r ∈ symmetricPrimes w N, r.Coprime ps.prod :=
  symmetricPrimes_coprime_table w N T ps hp hb hshort hlong

private theorem expected_same_signed_divisor (d : SieveData) (q : ℕ) :
    qCoefficient d q = ∑ k ∈ divisorSet d.primes,
      if q.Coprime k then (lambda d.cost true d.cap d.primes k : ℝ)/(k.totient : ℝ)
      else 0 := rfl

private theorem expected_nested_full_weight (d : SieveData) (w : Window)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ) :
    qPrincipalProduction d w quadratic N b δ Q V =
      ∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
        (PaperSignedSmoothing.productWeight quadratic d.degree N b δ d.linearScale (q,r,s) *
          (w.whole r*w.whole s/4 + w.short r*tent w s/2)) *
        (∑ k ∈ divisorSet d.primes,
          if q.Coprime k then (lambda d.cost true d.cap d.primes k : ℝ)/(k.totient : ℝ)
          else 0) := by
  simpa only [SignedProductionCharacters.weight, qCoefficient] using
    qPrincipalProduction_eq_nested d w quadratic N b δ Q V

private theorem expected_conditional_principal (d : SieveData) (w : Window)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ)
    (hn : d.primes.Nodup) (hp : PrimeTable d.primes)
    (hV : ∀ r ∈ V, r.Coprime d.primes.prod) :
    principalProduction d w quadratic N b δ Q V =
      ∑ t ∈ carrier Q V, weight d w quadratic N b δ t * qCoefficient d t.1 :=
  principalProduction_eq_qOnly d w quadratic N b δ Q V hn hp hV

private theorem expected_source_recipe (quadratic medium : Bool)
    (d : SieveData) (a : PairWidths) (N T : ℕ) (b δ z y : ℝ)
    (hr : (d.recipe a false).Valid quadratic T b)
    (hshort : (T : ℝ) < Real.exp (Real.log y-a.left))
    (hlong : (T : ℝ) < Real.exp (Real.log (familyShortCap medium b δ z y)-a.transition)) :
    sourcePrincipal quadratic medium d a N b δ z y =
      qSourcePrincipal quadratic medium d a N b δ z y :=
  sourcePrincipal_eq_qOnly_of_recipe quadratic medium d a N T b δ z y hr hshort hlong

private theorem expected_original_normalized (c : Cell) (hc : c ∈ paperCells)
    (d : Bool → SieveData) (a : Bool → PairWidths) (N T : ℕ) (hcell : InCell c N)
    {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ m, ((a m).sourceWindow m (cellUpper c) δ (paperZ c) (paperY c)).Valid)
    (hr : ∀ m l, ((d m).recipe (a m) l).Valid (quadraticCell c) T (cellUpper c))
    (hNP : ∀ m, N.Coprime (d m).primes.prod)
    (hshort : ∀ m, (T : ℝ) < Real.exp (Real.log (paperY c)-(a m).left))
    (hlong : ∀ m, (T : ℝ) < Real.exp
      (Real.log (familyShortCap m (cellUpper c) δ (paperZ c) (paperY c))-(a m).transition)) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      (Real.log (N:ℝ)*(T:ℝ) + Real.log (N:ℝ) *
        ((qSourcePrincipal (quadraticCell c) true (d true) (a true) N
            (cellUpper c) δ (paperZ c) (paperY c) +
          ‖sourceNonprincipal (quadraticCell c) true (d true) (a true) N
            (cellUpper c) δ (paperZ c) (paperY c)‖) +
         (qSourcePrincipal (quadraticCell c) false (d false) (a false) N
            (cellUpper c) δ (paperZ c) (paperY c) +
          ‖sourceNonprincipal (quadraticCell c) false (d false) (a false) N
            (cellUpper c) δ (paperZ c) (paperY c)‖))) /
        normalizingMass (quadraticCell c) N (paperZ c) :=
  paper_normalized_le_qPrincipal_nonprincipal c hc d a N T hcell hδ hw hr hNP hshort hlong

run_cmd do
  let env := (← getEnv).setExporting false
  setEnv env
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for modName in #[`SignedProductionPrimeGate] do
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

