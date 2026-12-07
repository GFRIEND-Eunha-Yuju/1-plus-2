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
  cases medium <;> simp only [familyDenominator, Bool.false_eq_true, Bool.true_eq,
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

end
end Section4Integration.SignedProductionRegrouping
