import Section4Integration.SourceWeightDoubleRamp

/-!
Regroup the actual complete signed Rosser kernel, not a q-only coefficient.
Literal source long plateaux differ from the complementary long ramp. Their
boundary correction is retained explicitly, as are the long-long remainder
and the all-large 1/6-versus-1/4 correction. No numerical budget is assumed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Section4Integration.SignedProductionRegrouping
open scoped BigOperators Classical
open Section4 Section4.Strategy Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.PrimeWindowPlateau Section4Integration.PrimeWindowRampContract
open Section4Integration.RosserProductionUpperSmoothing
open Section4Integration.ParametricDoubleRamp
noncomputable section

/-- Finite bilinear mass; later instantiated with the actual signed sieve sum. -/
def mass (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V, K q r s * f r * g s

theorem mass_add_left (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) (f g h : ℕ → ℝ) :
    mass K Q V (fun p => f p + g p) h = mass K Q V f h + mass K Q V g h := by
  simp only [mass, mul_add, add_mul, Finset.sum_add_distrib]

theorem mass_add_right (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) (f g h : ℕ → ℝ) :
    mass K Q V f (fun p => g p + h p) = mass K Q V f g + mass K Q V f h := by
  simp only [mass, mul_add, Finset.sum_add_distrib]

theorem mass_swap (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ)
    (hK : ∀ q r s, K q r s = K q s r) (f g : ℕ → ℝ) :
    mass K Q V f g = mass K Q V g f := by
  unfold mass
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [hK q s r]
  ring

theorem mass_nonneg (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) (f g : ℕ → ℝ)
    (hK : ∀ q r s, 0 ≤ K q r s) (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    0 ≤ mass K Q V f g := by
  apply Finset.sum_nonneg; intro q _
  apply Finset.sum_nonneg; intro r _
  apply Finset.sum_nonneg; intro s _
  exact mul_nonneg (mul_nonneg (hK q r s) (hf r)) (hg s)

/-- The source long family begins at middle, not middle+transition. -/
def literalLong (w : Window) (p : ℕ) : ℝ :=
  asymmetricG w.transition w.rightWidth w.middle w.upper (Real.log (p:ℝ))

/-- This signed correction is explicit; no zero or sign assertion is hidden. -/
def boundary (w : Window) (p : ℕ) : ℝ := literalLong w p - w.long p

theorem literalLong_eq (w : Window) : literalLong w = fun p => w.long p + boundary w p := by
  funext p; unfold boundary; ring

def literalPair (medium : Bool) (w : Window) (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) : ℝ :=
  mass K Q V w.short w.short / familyDenominator medium false +
  mass K Q V w.short (literalLong w) / 2

def broad (w : Window) (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) : ℝ :=
  mass K Q V w.whole w.whole / 4

def longLong (w : Window) (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) : ℝ :=
  mass K Q V w.long w.long / 4

def largeCorrection (medium : Bool) (w : Window) (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) : ℝ :=
  if medium then 0 else mass K Q V w.short w.short / 12

def boundaryMass (w : Window) (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) : ℝ :=
  mass K Q V w.short (boundary w) / 2

def productionUpper (w : Window) (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) : ℝ :=
  broad w K Q V + boundaryMass w K Q V

theorem literalPair_eq (medium : Bool) (w : Window) (hw : w.Valid)
    (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ) (hK : ∀ q r s, K q r s = K q s r) :
    literalPair medium w K Q V = productionUpper w K Q V -
      longLong w K Q V - largeCorrection medium w K Q V := by
  have hwhole : w.whole = fun p => w.short p + w.long p :=
    funext (fun p => (short_add_long w hw p).symm)
  have hb : mass K Q V w.whole w.whole =
      mass K Q V w.short w.short + 2 * mass K Q V w.short w.long +
        mass K Q V w.long w.long := by
    rw [hwhole, mass_add_left, mass_add_right, mass_add_right,
      mass_swap K Q V hK w.long w.short]
    ring
  have hl : mass K Q V w.short (literalLong w) =
      mass K Q V w.short w.long + mass K Q V w.short (boundary w) := by
    rw [literalLong_eq, mass_add_right]
  unfold literalPair productionUpper broad boundaryMass longLong largeCorrection
  rw [hl, hb]
  cases medium <;> simp only [familyDenominator, Bool.false_eq_true,
    ↓reduceIte] <;> ring

theorem literalPair_le (medium : Bool) (w : Window) (hw : w.Valid)
    (K : ℕ → ℕ → ℕ → ℝ) (Q V : Finset ℕ)
    (hK : ∀ q r s, K q r s = K q s r) (hpos : ∀ q r s, 0 ≤ K q r s) :
    literalPair medium w K Q V ≤ productionUpper w K Q V := by
  have hs (p : ℕ) : 0 ≤ w.short p := by
    exact asymmetricG_nonneg _ _ _ _ _
  have hl (p : ℕ) : 0 ≤ w.long p := by
    exact asymmetricG_nonneg _ _ _ _ _
  have hll : 0 ≤ longLong w K Q V :=
    div_nonneg (mass_nonneg K Q V w.long w.long hpos hl hl) (by norm_num)
  have hss : 0 ≤ largeCorrection medium w K Q V := by
    cases medium
    · exact div_nonneg (mass_nonneg K Q V w.short w.short hpos hs hs) (by norm_num)
    · exact le_rfl
  rw [literalPair_eq medium w hw K Q V hK]
  linarith

/-- Sieve/table data only, without an analytic or scalar-budget field. -/
structure SieveData where
  cost : ℕ → ℕ
  cap : ℕ
  primes : List ℕ
  degree : ℕ
  linearScale : ℝ

def SieveData.kernel (d : SieveData) (quadratic : Bool) (N : ℕ) (b δ : ℝ)
    (q r s : ℕ) : ℝ :=
  PaperSignedSmoothing.productWeight quadratic d.degree N b δ d.linearScale (q,r,s) *
    integerUpper d.cost d.cap d.primes ((N:ℤ)-(q*r*s:ℕ))

theorem kernel_swap (d : SieveData) (quadratic : Bool) (N : ℕ) (b δ : ℝ) (q r s : ℕ) :
    d.kernel quadratic N b δ q r s = d.kernel quadratic N b δ q s r := by
  have he : q*r*s = q*s*r := by ring
  simp only [SieveData.kernel, PaperSignedSmoothing.productWeight, he]

theorem kernel_nonneg (d : SieveData) (quadratic : Bool) (N : ℕ) {b δ : ℝ}
    (hnd : d.primes.Nodup) (hp : PrimeTable d.primes) (ho : CostOrdered d.cost d.primes)
    (hδ : 0 < δ) (hv : PaperSignedSmoothing.KernelValid quadratic d.degree b d.linearScale)
    (q r s : ℕ) : 0 ≤ d.kernel quadratic N b δ q r s :=
  mul_nonneg (PaperSignedSmoothing.productWeight_nonneg quadratic d.degree N hδ hv _)
    (integerUpper_nonneg hnd hp d.cost ho d.cap _)

/-- No absolute values are taken on the signed divisor coefficients. Extending
both carriers is exact because the original ramps vanish outside their wings. -/
theorem rectangle_eq_mass (K : ℕ → ℕ → ℕ → ℝ) (Q R S V : Finset ℕ) (f g : ℕ → ℝ)
    (hR : R ⊆ V) (hS : S ⊆ V)
    (hf : ∀ p ∈ V, p ∉ R → f p = 0) (hg : ∀ p ∈ V, p ∉ S → g p = 0) :
    (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, K q r s * f r * g s) = mass K Q V f g := by
  unfold mass
  apply Finset.sum_congr rfl
  intro q _
  calc
    _ = ∑ r ∈ R, ∑ s ∈ V, K q r s * f r * g s := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_subset hS
      intro s hs hso
      rw [hg s hs hso, mul_zero]
    _ = _ := by
      apply Finset.sum_subset hR
      intro r hr hro
      apply Finset.sum_eq_zero
      intro s _
      rw [hf r hr hro, mul_zero, zero_mul]

theorem ramp_zero_outside {N p : ℕ} {a b A U : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hc : p.Coprime N)
    (hout : p ∉ PaperSignedSmoothing.rampPrimes N a b A U) :
    asymmetricG a b A U (Real.log (p:ℝ)) = 0 := by
  by_cases hl : A-a ≤ Real.log (p:ℝ)
  · have hu : U+b < Real.log (p:ℝ) := by
      by_contra h
      exact hout (PaperSignedSmoothing.mem_rampPrimes.mpr ⟨hp,hc,hl,le_of_not_gt h⟩)
    exact asymmetricG_zero_right hb hu.le
  · exact asymmetricG_zero_left ha (le_of_not_ge hl)

/-- Exact conversion of the literal source sum to one symmetric prime carrier.
The carrier retains primality and Coprime N; both boundary wings are included. -/
theorem smoothFamily_eq_mass (quadratic medium long : Bool) (d : SieveData)
    (w : PaperSignedSmoothing.Widths) (hw : w.Valid) (N : ℕ) (b δ z y : ℝ)
    (V : Finset ℕ)
    (hR : PaperSignedSmoothing.rampPrimes N w.rLeft w.rRight (Real.log y)
      (Real.log (familyShortCap medium b δ z y)) ⊆ V)
    (hS : PaperSignedSmoothing.rampPrimes N w.sLeft w.sRight
      (windowLower medium long b δ z y) (windowUpper medium long b δ z y) ⊆ V)
    (hV : ∀ p ∈ V, p.Prime ∧ p.Coprime N) :
    PaperSignedSmoothing.smoothFamily quadratic medium long w d.cost d.cap d.primes
      d.degree N b δ d.linearScale z y =
    mass (d.kernel quadratic N b δ) (SourcePrimeTriples.firstPrimes medium N b δ z y) V
      (fun p => asymmetricG w.rLeft w.rRight (Real.log y)
        (Real.log (familyShortCap medium b δ z y)) (Real.log (p:ℝ)))
      (fun p => asymmetricG w.sLeft w.sRight (windowLower medium long b δ z y)
        (windowUpper medium long b δ z y) (Real.log (p:ℝ))) /
      familyDenominator medium long := by
  unfold PaperSignedSmoothing.smoothFamily PaperSignedSmoothing.smoothCarrier
  rw [Finset.sum_product]
  simp only [Finset.sum_product]
  congr 1
  calc
    _ = ∑ q ∈ SourcePrimeTriples.firstPrimes medium N b δ z y,
          ∑ r ∈ PaperSignedSmoothing.rampPrimes N w.rLeft w.rRight (Real.log y)
            (Real.log (familyShortCap medium b δ z y)),
          ∑ s ∈ PaperSignedSmoothing.rampPrimes N w.sLeft w.sRight
            (windowLower medium long b δ z y) (windowUpper medium long b δ z y),
        d.kernel quadratic N b δ q r s *
          asymmetricG w.rLeft w.rRight (Real.log y)
            (Real.log (familyShortCap medium b δ z y)) (Real.log (r:ℝ)) *
          asymmetricG w.sLeft w.sRight (windowLower medium long b δ z y)
            (windowUpper medium long b δ z y) (Real.log (s:ℝ)) := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      simp only [PaperSignedSmoothing.smoothSummand, PaperSignedSmoothing.rampWeight,
        SieveData.kernel]
      ring
    _ = _ := rectangle_eq_mass _ _ _ _ _ _ _ hR hS
      (fun p hp hout => ramp_zero_outside hw.1 hw.2.1 (hV p hp).1 (hV p hp).2 hout)
      (fun p hp hout => ramp_zero_outside hw.2.2.1 hw.2.2.2 (hV p hp).1 (hV p hp).2 hout)

/-- Only smoothing widths; all three source breakpoints are derived below. -/
structure PairWidths where
  left : ℝ
  transition : ℝ
  right : ℝ

def PairWidths.sourceWindow (a : PairWidths) (medium : Bool) (b δ z y : ℝ) : Window where
  leftWidth := a.left
  transition := a.transition
  rightWidth := a.right
  lower := Real.log y
  middle := Real.log (familyShortCap medium b δ z y)
  upper := Real.log (familyLongCap medium b δ z y)

def SieveData.recipe (d : SieveData) (a : PairWidths) (long : Bool) : PaperSignedSmoothing.FamilyRecipe where
  widths := ⟨a.left, a.transition, if long then a.transition else a.left,
    if long then a.right else a.transition⟩
  cost := d.cost
  cap := d.cap
  primes := d.primes
  degree := d.degree
  linearScale := d.linearScale

def symmetricPrimes (w : Window) (N : ℕ) : Finset ℕ :=
  PaperSignedSmoothing.rampPrimes N w.leftWidth w.transition w.lower w.middle ∪
  PaperSignedSmoothing.rampPrimes N w.transition w.rightWidth w.middle w.upper

theorem symmetricPrimes_prime_coprime (w : Window) (N p : ℕ) (hp : p ∈ symmetricPrimes w N) :
    p.Prime ∧ p.Coprime N := by
  rcases Finset.mem_union.mp hp with h | h
  · exact ⟨(PaperSignedSmoothing.mem_rampPrimes.mp h).1,
      (PaperSignedSmoothing.mem_rampPrimes.mp h).2.1⟩
  · exact ⟨(PaperSignedSmoothing.mem_rampPrimes.mp h).1,
      (PaperSignedSmoothing.mem_rampPrimes.mp h).2.1⟩

theorem recipe_smooth_eq_mass (quadratic medium long : Bool) (d : SieveData)
    (a : PairWidths) (N : ℕ) (b δ z y : ℝ)
    (hw : (a.sourceWindow medium b δ z y).Valid) :
    (d.recipe a long).smooth quadratic medium long N b δ z y =
      mass (d.kernel quadratic N b δ) (SourcePrimeTriples.firstPrimes medium N b δ z y)
        (symmetricPrimes (a.sourceWindow medium b δ z y) N)
        (a.sourceWindow medium b δ z y).short
        (if long then literalLong (a.sourceWindow medium b δ z y)
         else (a.sourceWindow medium b δ z y).short) / familyDenominator medium long := by
  have hwidths : (d.recipe a long).widths.Valid := by
    cases long
    · exact ⟨hw.1, hw.2.2.1, hw.1, hw.2.2.1⟩
    · exact ⟨hw.1, hw.2.2.1, hw.2.2.1, hw.2.1⟩
  have hR : PaperSignedSmoothing.rampPrimes N (d.recipe a long).widths.rLeft
      (d.recipe a long).widths.rRight (Real.log y)
      (Real.log (familyShortCap medium b δ z y)) ⊆
      symmetricPrimes (a.sourceWindow medium b δ z y) N := Finset.subset_union_left
  have hS : PaperSignedSmoothing.rampPrimes N (d.recipe a long).widths.sLeft
      (d.recipe a long).widths.sRight (windowLower medium long b δ z y)
      (windowUpper medium long b δ z y) ⊆ symmetricPrimes (a.sourceWindow medium b δ z y) N := by
    cases long
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have h := smoothFamily_eq_mass quadratic medium long d (d.recipe a long).widths
    hwidths N b δ z y (symmetricPrimes (a.sourceWindow medium b δ z y) N) hR hS
    (fun p hp => symmetricPrimes_prime_coprime _ N p hp)
  cases long <;> dsimp [PaperSignedSmoothing.FamilyRecipe.smooth, SieveData.recipe,
    PairWidths.sourceWindow, Window.short, RosserProductionWeights.shortRamp,
    literalLong, windowLower, windowUpper] at h ⊢ <;> exact h

/-- The two original source families with unchanged 1/4 or 1/6 and 1/2 factors. -/
def sourcePair (quadratic medium : Bool) (d : SieveData) (a : PairWidths)
    (N : ℕ) (b δ z y : ℝ) : ℝ :=
  (d.recipe a false).smooth quadratic medium false N b δ z y +
  (d.recipe a true).smooth quadratic medium true N b δ z y

/-- The full signed-kernel production group plus the literal-plateau boundary
correction. This is not merely a principal term or a supplied numerical cap. -/
def sourceProduction (quadratic medium : Bool) (d : SieveData) (a : PairWidths)
    (N : ℕ) (b δ z y : ℝ) : ℝ :=
  productionUpper (a.sourceWindow medium b δ z y) (d.kernel quadratic N b δ)
    (SourcePrimeTriples.firstPrimes medium N b δ z y)
    (symmetricPrimes (a.sourceWindow medium b δ z y) N)

def sourceRemainder (quadratic medium : Bool) (d : SieveData) (a : PairWidths)
    (N : ℕ) (b δ z y : ℝ) : ℝ :=
  longLong (a.sourceWindow medium b δ z y) (d.kernel quadratic N b δ)
    (SourcePrimeTriples.firstPrimes medium N b δ z y)
    (symmetricPrimes (a.sourceWindow medium b δ z y) N) +
  largeCorrection medium (a.sourceWindow medium b δ z y) (d.kernel quadratic N b δ)
    (SourcePrimeTriples.firstPrimes medium N b δ z y)
    (symmetricPrimes (a.sourceWindow medium b δ z y) N)

theorem sourcePair_eq_literalPair (quadratic medium : Bool) (d : SieveData) (a : PairWidths)
    (N : ℕ) (b δ z y : ℝ) (hw : (a.sourceWindow medium b δ z y).Valid) :
    sourcePair quadratic medium d a N b δ z y =
      literalPair medium (a.sourceWindow medium b δ z y) (d.kernel quadratic N b δ)
        (SourcePrimeTriples.firstPrimes medium N b δ z y)
        (symmetricPrimes (a.sourceWindow medium b δ z y) N) := by
  unfold sourcePair
  rw [recipe_smooth_eq_mass quadratic medium false d a N b δ z y hw,
    recipe_smooth_eq_mass quadratic medium true d a N b δ z y hw]
  rfl

/-- Exact source identity. Neither signed sieve factors nor boundary terms
are replaced by absolute values or silently discarded. -/
theorem sourcePair_eq_production_sub (quadratic medium : Bool) (d : SieveData) (a : PairWidths)
    (N : ℕ) (b δ z y : ℝ) (hw : (a.sourceWindow medium b δ z y).Valid) :
    sourcePair quadratic medium d a N b δ z y =
      sourceProduction quadratic medium d a N b δ z y -
      sourceRemainder quadratic medium d a N b δ z y := by
  rw [sourcePair_eq_literalPair quadratic medium d a N b δ z y hw,
    literalPair_eq medium _ hw _ _ _ (kernel_swap d quadratic N b δ)]
  unfold sourceProduction sourceRemainder
  ring

theorem sourcePair_le_production (quadratic medium : Bool) (d : SieveData) (a : PairWidths)
    (N T : ℕ) (b δ z y : ℝ) (hw : (a.sourceWindow medium b δ z y).Valid)
    (hδ : 0 < δ) (hr : (d.recipe a false).Valid quadratic T b) :
    sourcePair quadratic medium d a N b δ z y ≤
      sourceProduction quadratic medium d a N b δ z y := by
  rw [sourcePair_eq_literalPair quadratic medium d a N b δ z y hw]
  exact literalPair_le medium _ hw _ _ _ (kernel_swap d quadratic N b δ)
    (kernel_nonneg d quadratic N hr.nodup hr.primes hr.ordered hδ hr.kernel)

def fourFamilyProduction (quadratic : Bool) (d : Bool → SieveData) (a : Bool → PairWidths)
    (N : ℕ) (b δ z y : ℝ) : ℝ :=
  sourceProduction quadratic true (d true) (a true) N b δ z y +
  sourceProduction quadratic false (d false) (a false) N b δ z y

/-- All four source families are retained, including the extra all-large
short-short remainder caused by the original denominator 6. -/
theorem fourFamilySmooth_eq_production_sub (quadratic : Bool)
    (d : Bool → SieveData) (a : Bool → PairWidths) (N : ℕ) (b δ z y : ℝ)
    (hw : ∀ m, ((a m).sourceWindow m b δ z y).Valid) :
    PaperSignedSmoothing.fourFamilySmooth quadratic (fun m l => (d m).recipe (a m) l)
      N b δ z y = fourFamilyProduction quadratic d a N b δ z y -
      (sourceRemainder quadratic true (d true) (a true) N b δ z y +
       sourceRemainder quadratic false (d false) (a false) N b δ z y) := by
  change sourcePair quadratic true (d true) (a true) N b δ z y +
    sourcePair quadratic false (d false) (a false) N b δ z y = _
  rw [sourcePair_eq_production_sub quadratic true (d true) (a true) N b δ z y (hw true),
    sourcePair_eq_production_sub quadratic false (d false) (a false) N b δ z y (hw false)]
  unfold fourFamilyProduction
  ring

theorem fourFamilySmooth_le_production (quadratic : Bool)
    (d : Bool → SieveData) (a : Bool → PairWidths) (N T : ℕ) (b δ z y : ℝ)
    (hw : ∀ m, ((a m).sourceWindow m b δ z y).Valid) (hδ : 0 < δ)
    (hr : ∀ m l, ((d m).recipe (a m) l).Valid quadratic T b) :
    PaperSignedSmoothing.fourFamilySmooth quadratic (fun m l => (d m).recipe (a m) l)
      N b δ z y ≤ fourFamilyProduction quadratic d a N b δ z y :=
  add_le_add (sourcePair_le_production quadratic true (d true) (a true) N T b δ z y
    (hw true) hδ (hr true false))
    (sourcePair_le_production quadratic false (d false) (a false) N T b δ z y
    (hw false) hδ (hr false false))

/-- Original paper cell, original weight selector, original cutoffs and
normalization. The RHS still requires genuine principal/character/boundary
estimates; this theorem does not claim any cell budget has been discharged. -/
theorem paper_normalized_le_production (c : Cell) (hc : c ∈ paperCells)
    (d : Bool → SieveData) (a : Bool → PairWidths) (N T : ℕ) (hcell : InCell c N)
    {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ m, ((a m).sourceWindow m (cellUpper c) δ (paperZ c) (paperY c)).Valid)
    (hr : ∀ m l, ((d m).recipe (a m) l).Valid (quadraticCell c) T (cellUpper c)) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      (Real.log (N:ℝ)*(T:ℝ) + Real.log (N:ℝ) *
        fourFamilyProduction (quadraticCell c) d a N (cellUpper c) δ (paperZ c) (paperY c)) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  have hN := nat_pos_of_log_ge_43
    (OrdinarySourceParameters.paper_parameter_domain c hc N hcell).2.2.1
  refine (PaperSignedSmoothing.paper_normalized_le_smooth c hc
    (fun m l => (d m).recipe (a m) l) N T hcell hδ hr).trans ?_
  apply div_le_div_of_nonneg_right _ (normalizingMass_pos (quadraticCell c) hN (paperZ c)).le
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (fourFamilySmooth_le_production (quadraticCell c) d a N T (cellUpper c) δ
      (paperZ c) (paperY c) hw hδ hr) (Real.log_natCast_nonneg N))

end
end Section4Integration.SignedProductionRegrouping
