import SignedProductionCharacters

/-! Exact removal of the r,s unit gates from the actual signed source principal
term, only when the entire prime-table support lies below BOTH ramp carriers.
This keeps every signed sieve coefficient and the complete broad-plus-tent
weight. It proves no numerical budget and makes no unchecked support claim. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
namespace Section4Integration.SignedProductionPrimeGate
open scoped BigOperators Classical
open Section4 Section4.Strategy Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.PrimeWindowPlateau Section4Integration.PrimeWindowRampContract
open Section4Integration.RosserProductionUpperSmoothing
open Section4Integration.ParametricDoubleRamp
open Section4Integration.SignedProductionRegrouping
open Section4Integration.SignedProductionCharacters
noncomputable section

theorem coprime_prod_of_mem (r : ℕ) (ps : List ℕ) :
    (∀ p ∈ ps, r.Coprime p) → r.Coprime ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro h
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp only [List.mem_cons]; exact Or.inr hq))
    simpa only [List.prod_cons] using hp.mul_right ht

/-- Prime-table separation is derived from its actual numerical cutoff. -/
theorem prime_coprime_table {r T : ℕ} {ps : List ℕ}
    (hr : r.Prime) (hp : PrimeTable ps) (hb : ∀ p ∈ ps, p ≤ T) (hT : T < r) :
    r.Coprime ps.prod := by
  apply coprime_prod_of_mem
  intro p hmem
  rw [hr.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (hp p hmem).pos ((hb p hmem).trans_lt hT)

/-- Both source ramp carriers include their wings, not just the inner plateau. -/
theorem symmetricPrimes_above (w : Window) (N T p : ℕ)
    (hshort : (T : ℝ) < Real.exp (w.lower-w.leftWidth))
    (hlong : (T : ℝ) < Real.exp (w.middle-w.transition))
    (hp : p ∈ symmetricPrimes w N) : T < p := by
  have hprime := (symmetricPrimes_prime_coprime w N p hp).1
  have hpos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have heq := Real.exp_log hpos
  have hreal : (T : ℝ) < p := by
    rcases Finset.mem_union.mp hp with hs | hl
    · have hs' := (PaperSignedSmoothing.mem_rampPrimes.mp hs).2.2.1
      exact hshort.trans_le (by simpa only [heq] using Real.exp_le_exp.mpr hs')
    · have hl' := (PaperSignedSmoothing.mem_rampPrimes.mp hl).2.2.1
      exact hlong.trans_le (by simpa only [heq] using Real.exp_le_exp.mpr hl')
  exact_mod_cast hreal

theorem symmetricPrimes_coprime_table (w : Window) (N T : ℕ) (ps : List ℕ)
    (hp : PrimeTable ps) (hb : ∀ p ∈ ps, p ≤ T)
    (hshort : (T : ℝ) < Real.exp (w.lower-w.leftWidth))
    (hlong : (T : ℝ) < Real.exp (w.middle-w.transition)) :
    ∀ p ∈ symmetricPrimes w N, p.Coprime ps.prod := by
  intro p hmem
  exact prime_coprime_table (symmetricPrimes_prime_coprime w N p hmem).1 hp hb
    (symmetricPrimes_above w N T p hshort hlong hmem)

/-- This iff is justified for each actual divisor; no sign estimate is used. -/
theorem product_coprime_iff_first (ps : List ℕ) (hn : ps.Nodup)
    (hp : PrimeTable ps) (Q V : Finset ℕ) (t : Triple) (k : ℕ)
    (hV : ∀ r ∈ V, r.Coprime ps.prod) (ht : t ∈ carrier Q V)
    (hk : k ∈ divisorSet ps) : (product t).Coprime k ↔ t.1.Coprime k := by
  have hdiv : k ∣ ps.prod := (divisorSet_spec hn hp hk).2.2.1
  have hrs := (Finset.mem_product.mp ht).2
  have hr := Nat.Coprime.of_dvd_right hdiv (hV t.2.1 (Finset.mem_product.mp hrs).1)
  have hs := Nat.Coprime.of_dvd_right hdiv (hV t.2.2 (Finset.mem_product.mp hrs).2)
  simp only [product, Nat.coprime_mul_iff_left]
  exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hr⟩, hs⟩⟩

/-- The original signed divisor coefficient, gated by q alone after proof. -/
def qCoefficient (d : SieveData) (q : ℕ) : ℝ :=
  ∑ k ∈ divisorSet d.primes,
    if q.Coprime k then (lambda d.cost true d.cap d.primes k : ℝ)/(k.totient : ℝ) else 0

def qPrincipalProduction (d : SieveData) (w : Window) (quadratic : Bool)
    (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ) : ℝ :=
  ∑ t ∈ carrier Q V, weight d w quadratic N b δ t * qCoefficient d t.1

theorem principalProduction_eq_qOnly (d : SieveData) (w : Window)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ)
    (hn : d.primes.Nodup) (hp : PrimeTable d.primes)
    (hV : ∀ r ∈ V, r.Coprime d.primes.prod) :
    principalProduction d w quadratic N b δ Q V =
      qPrincipalProduction d w quadratic N b δ Q V := by
  rw [principalProduction_eq_gated_divisor_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold qPrincipalProduction
  apply Finset.sum_congr rfl
  intro t ht
  rw [qCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hgate := product_coprime_iff_first d.primes hn hp Q V t k hV ht hk
  simp only [hgate]
  by_cases hq : t.1.Coprime k
  · rw [ite_eq_left hq, ite_eq_left hq]
    ring
  · rw [ite_eq_right hq, ite_eq_right hq]
    simp only [mul_zero]

/-- Nested form is directly comparable with existing q-coefficient pipelines. -/
theorem qPrincipalProduction_eq_nested (d : SieveData) (w : Window)
    (quadratic : Bool) (N : ℕ) (b δ : ℝ) (Q V : Finset ℕ) :
    qPrincipalProduction d w quadratic N b δ Q V =
      ∑ q ∈ Q, ∑ r ∈ V, ∑ s ∈ V,
        weight d w quadratic N b δ (q,r,s) * qCoefficient d q := by
  simp only [qPrincipalProduction, carrier, Finset.sum_product]

def qSourcePrincipal (quadratic medium : Bool) (d : SieveData) (a : PairWidths)
    (N : ℕ) (b δ z y : ℝ) : ℝ :=
  qPrincipalProduction d (a.sourceWindow medium b δ z y) quadratic N b δ
    (SourcePrimeTriples.firstPrimes medium N b δ z y)
    (symmetricPrimes (a.sourceWindow medium b δ z y) N)

theorem sourcePrincipal_eq_qOnly_of_recipe (quadratic medium : Bool)
    (d : SieveData) (a : PairWidths) (N T : ℕ) (b δ z y : ℝ)
    (hr : (d.recipe a false).Valid quadratic T b)
    (hshort : (T : ℝ) < Real.exp (Real.log y-a.left))
    (hlong : (T : ℝ) < Real.exp (Real.log (familyShortCap medium b δ z y)-a.transition)) :
    sourcePrincipal quadratic medium d a N b δ z y =
      qSourcePrincipal quadratic medium d a N b δ z y := by
  apply principalProduction_eq_qOnly d _ quadratic N b δ _ _ hr.nodup hr.primes
  exact symmetricPrimes_coprime_table _ N T d.primes hr.primes hr.bound hshort hlong

/-- Original normalized source with a proved q-only principal coefficient.
All geometry, coprimality and recipe validity remain explicit obligations. -/
theorem paper_normalized_le_qPrincipal_nonprincipal (c : Cell) (hc : c ∈ paperCells)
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
        normalizingMass (quadraticCell c) N (paperZ c) := by
  have h := paper_normalized_le_principal_nonprincipal c hc d a N T hcell hδ hw hr hNP
  rw [sourcePrincipal_eq_qOnly_of_recipe _ true (d true) (a true) N T _ δ _ _
      (hr true false) (hshort true) (hlong true),
    sourcePrincipal_eq_qOnly_of_recipe _ false (d false) (a false) N T _ δ _ _
      (hr false false) (hshort false) (hlong false)] at h
  exact h

end
end Section4Integration.SignedProductionPrimeGate
