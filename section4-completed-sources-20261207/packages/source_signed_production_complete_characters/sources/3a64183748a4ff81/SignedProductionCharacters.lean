import SignedProductionBoundary
import Section4Integration.RetainedFiniteFamilies

/-!Bind the actual broad-plus-tent source production to the complete signed
character family. Every divisor retains the unit gate for the entire q*r*s.
The tent is part of the SAME character weight, not an unpaid error term.
These are exact finite identities and a source upper bound, not numeric budgets.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
namespace Section4Integration.SignedProductionCharacters
open scoped BigOperators Classical
open Section4 Section4.Strategy Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.PrimeWindowPlateau Section4Integration.ParametricDoubleRamp
open Section4Integration.SignedProductionRegrouping
open Section4Integration.SignedProductionBoundary
open Section4Integration.RetainedFiniteFamilies
noncomputable section

abbrev Triple := ℕ × (ℕ × ℕ)

def carrier (Q V : Finset ℕ) : Finset Triple := Q ×ˢ (V ×ˢ V)

def product (t : Triple) : ℕ := t.1*t.2.1*t.2.2

/-- Full source-selected polynomial and both actual ramp contributions. -/
def weight (d : SieveData) (w : Window) (quadratic : Bool) (N : ℕ)
    (b δ : ℝ) (t : Triple) : ℝ :=
  PaperSignedSmoothing.productWeight quadratic d.degree N b δ d.linearScale t *
    (w.whole t.2.1*w.whole t.2.2/4 + w.short t.2.1*tent w t.2.2/2)

def retainedProduction (d : SieveData) (w : Window) (quadratic : Bool)
    (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ)
    (α : DirichletCharacter ℂ 1) (χ : DirichletCharacter ℂ d.primes.prod) : ℂ :=
  retained (carrier Q V) product (weight d w quadratic N b δ)
    d.cost d.cap d.primes N α χ

def principalProduction (d : SieveData) (w : Window) (quadratic : Bool)
    (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ) : ℝ :=
  principal (carrier Q V) product (weight d w quadratic N b δ) d.cost d.cap d.primes

def nonprincipalProduction (d : SieveData) (w : Window) (quadratic : Bool)
    (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ) : ℂ :=
  nonprincipal (carrier Q V) product (weight d w quadratic N b δ)
    d.cost d.cap d.primes N

/-- The two ramp terms enter a single complete signed integer-complement sieve. -/
theorem signedProduction_eq_weightedUpper (d : SieveData) (w : Window) (hw : w.Valid)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ) :
    signedProduction d w quadratic N b δ Q V =
      weightedUpper (carrier Q V) product (weight d w quadratic N b δ)
        d.cost d.cap d.primes N := by
  rw [← productionUpper_eq_signed d w hw quadratic N b δ Q V]
  unfold productionUpper broad
  rw [boundaryMass_eq_tent w hw]
  simp only [mass, weightedUpper, carrier, Finset.sum_product,
    weight, product, SieveData.kernel, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  ring

/-- Full character expansion; no absolute values on sieve coefficients. -/
theorem signedProduction_eq_retained (d : SieveData) (w : Window) (hw : w.Valid)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ)
    (hp : PrimeTable d.primes) (hNP : N.Coprime d.primes.prod) :
    (signedProduction d w quadratic N b δ Q V : ℂ) =
      ∑ α : DirichletCharacter ℂ 1, ∑ χ : DirichletCharacter ℂ d.primes.prod,
        retainedProduction d w quadratic N b δ Q V α χ := by
  rw [signedProduction_eq_weightedUpper d w hw quadratic N b δ Q V]
  exact weightedUpper_eq_retained _ _ _ _ _ _ hp N hNP

/-- Exact separation of the principal pair from every other character pair. -/
theorem signedProduction_eq_principal_add_nonprincipal
    (d : SieveData) (w : Window) (hw : w.Valid)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ)
    (hp : PrimeTable d.primes) (hNP : N.Coprime d.primes.prod) :
    (signedProduction d w quadratic N b δ Q V : ℂ) =
      (principalProduction d w quadratic N b δ Q V : ℂ) +
      nonprincipalProduction d w quadratic N b δ Q V := by
  rw [signedProduction_eq_weightedUpper d w hw quadratic N b δ Q V]
  exact weightedUpper_eq_principal_add_nonprincipal _ _ _ _ _ _ hp N hNP

theorem signedProduction_le_principal_add_norm
    (d : SieveData) (w : Window) (hw : w.Valid)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ)
    (hp : PrimeTable d.primes) (hNP : N.Coprime d.primes.prod) :
    signedProduction d w quadratic N b δ Q V ≤
      principalProduction d w quadratic N b δ Q V +
      ‖nonprincipalProduction d w quadratic N b δ Q V‖ := by
  rw [signedProduction_eq_weightedUpper d w hw quadratic N b δ Q V]
  exact weightedUpper_le _ _ _ _ _ _ hp N hNP

/-- Every principal divisor keeps its own unit gate for q*r*s, not just q. -/
theorem principalProduction_eq_gated_divisor_sum (d : SieveData) (w : Window)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ) :
    principalProduction d w quadratic N b δ Q V =
      ∑ k ∈ divisorSet d.primes,
        (lambda d.cost true d.cap d.primes k : ℝ)/(k.totient : ℝ) *
          (∑ t ∈ carrier Q V, if (product t).Coprime k then
            weight d w quadratic N b δ t else 0) :=
  principal_eq_divisor_sum _ _ _ _ _ _

def sourcePrincipal (quadratic medium : Bool) (d : SieveData) (a : PairWidths)
    (N : ℕ) (b δ z y : ℝ) : ℝ :=
  principalProduction d (a.sourceWindow medium b δ z y) quadratic N b δ
    (SourcePrimeTriples.firstPrimes medium N b δ z y)
    (symmetricPrimes (a.sourceWindow medium b δ z y) N)

def sourceNonprincipal (quadratic medium : Bool) (d : SieveData) (a : PairWidths)
    (N : ℕ) (b δ z y : ℝ) : ℂ :=
  nonprincipalProduction d (a.sourceWindow medium b δ z y) quadratic N b δ
    (SourcePrimeTriples.firstPrimes medium N b δ z y)
    (symmetricPrimes (a.sourceWindow medium b δ z y) N)

theorem sourceSignedProduction_le (quadratic medium : Bool) (d : SieveData)
    (a : PairWidths) (N : ℕ) (b δ z y : ℝ)
    (hw : (a.sourceWindow medium b δ z y).Valid)
    (hp : PrimeTable d.primes) (hNP : N.Coprime d.primes.prod) :
    sourceSignedProduction quadratic medium d a N b δ z y ≤
      sourcePrincipal quadratic medium d a N b δ z y +
      ‖sourceNonprincipal quadratic medium d a N b δ z y‖ :=
  signedProduction_le_principal_add_norm d _ hw quadratic N b δ _ _ hp hNP

/-- Actual original source bound with the complete principal/nonprincipal
objects exposed. No budget hypothesis, unproved estimate, or boundary omission. -/
theorem paper_normalized_le_principal_nonprincipal (c : Cell) (hc : c ∈ paperCells)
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
        normalizingMass (quadraticCell c) N (paperZ c) := by
  have hN := nat_pos_of_log_ge_43
    (OrdinarySourceParameters.paper_parameter_domain c hc N hcell).2.2.1
  refine (paper_normalized_le_signed_production c hc d a N T hcell hδ hw hr).trans ?_
  apply div_le_div_of_nonneg_right _ (normalizingMass_pos (quadraticCell c) hN (paperZ c)).le
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg N)
  exact add_le_add
    (sourceSignedProduction_le _ true (d true) (a true) N _ δ _ _ (hw true)
      (hr true false).primes (hNP true))
    (sourceSignedProduction_le _ false (d false) (a false) N _ δ _ _ (hw false)
      (hr false false).primes (hNP false))

end
end Section4Integration.SignedProductionCharacters
