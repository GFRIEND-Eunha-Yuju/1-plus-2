import Section4Integration.SourcePrimeTriples
import Section4Integration.OrdinarySourceParameters

/-!
Exact actual-source four-family decomposition for BOTH original polynomial
weights. This extends the already checked quadratic decomposition to the
linear branch without changing cutoffs, prime sets, or multiplicities.
The final theorem binds all original paper cells to these genuine finite
families. It does not certify a sieve estimate or a printed numerical budget.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Section4Integration.ParametricSourceTriples
open scoped BigOperators Classical
open Section4 Section4.Strategy Section4.ConvertedMajorant
open Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration Section4Integration.TriangularTriple
open Section4Integration.PrimeWindowPlateau
open Section4Integration.SourcePrimeRosser
noncomputable section

/-- Exact prime weight on one genuine ordered source family. -/
def familyCharge (quadratic medium long : Bool) (N T : ℕ) (b δ z y : ℝ) : ℝ :=
  (∑ t ∈ sharpFamily medium long N z y T (familyShortCap medium b δ z y),
    Section4.primeWeight quadratic N (N-t.1*t.2.1*t.2.2)) /
      familyDenominator medium long

theorem familyCharge_eq_indexed (quadratic medium long : Bool)
    (N T : ℕ) (b δ z y : ℝ) :
    familyCharge quadratic medium long N T b δ z y =
      ∑ p ∈ largeOriginalPrimes N T,
        ∑ _t ∈ orderedFamily medium long N p z y (familyShortCap medium b δ z y),
          Section4.primeWeight quadratic N p / familyDenominator medium long := by
  unfold familyCharge sharpFamily
  rw [Finset.sum_biUnion (orderedFamily_pairwiseDisjoint medium long N z y T _)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have hpN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hprod := orderedFamily_product ht
  have he : N-t.1*t.2.1*t.2.2 = p := by omega
  rw [he]

/-- Both large-only families remain; no geometric emptiness is assumed. -/
def fourFamilyCharge (quadratic : Bool) (N T : ℕ) (b δ z y : ℝ) : ℝ :=
  (familyCharge quadratic true false N T b δ z y +
   familyCharge quadratic true true N T b δ z y) +
  (familyCharge quadratic false false N T b δ z y +
   familyCharge quadratic false true N T b δ z y)

theorem largePrimeTripleCharge_eq_four (quadratic : Bool) (N T : ℕ)
    {b δ z y : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hz : 0 < z)
    (hzy : z < y) (hb : Real.log (N:ℝ) ≤ b) :
    largePrimeTripleCharge quadratic N z y T =
      fourFamilyCharge quadratic N T b δ z y := by
  unfold fourFamilyCharge
  simp only [familyCharge_eq_indexed, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [tripleSummand_eq_ordered quadratic N p hzy]
  have hm := complement_le_sourceProductCap p hN hb hδ.le
  have hsm := switched_one_short (N-p) z y z (sourceProductCap b δ)
    (sourceShortCap b δ z) hz (sourceShortCap_nonneg _ _ _) hm
    (sourceShortCap_identity b δ hz).ge
    (by intro q r s ht; exact (mem_orderedSwitchedFactors.mp ht).2.2.2.1.le)
  have hsl := large_one_short (N-p) y (sourceProductCap b δ)
    (sourceShortCap b δ y) (hz.trans hzy) (sourceShortCap_nonneg _ _ _) hm
    (sourceShortCap_identity b δ (hz.trans hzy)).ge
  have h1 := switched_short_long_identity (N-p) z y (sourceShortCap b δ z)
    (Section4.primeWeight quadratic N p) hsm
  have h2 := large_short_long_identity (N-p) y (sourceShortCap b δ y)
    (Section4.primeWeight quadratic N p) hsl
  simpa [orderedFamily, familyShortCap, familyDenominator]
    using congrArg₂ (fun a b : ℝ => a+b) h1 h2

/-- The deletion cost is paid before the exact source decomposition. -/
theorem positiveTripleSum_le_four (quadratic : Bool) (N T : ℕ)
    {b δ z y : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hz : 0 < z)
    (hzy : z < y) (hb : Real.log (N:ℝ) ≤ b) :
    positiveTripleSum quadratic N z y ≤ Real.log (N:ℝ)*(T:ℝ) +
      fourFamilyCharge quadratic N T b δ z y := by
  rw [← largePrimeTripleCharge_eq_four quadratic N T hN hδ hz hzy hb]
  exact positiveTripleSum_le_smallPrime_budget quadratic hN z y (Nat.cast_nonneg T)

/-- The quadratic family is definitionally the existing checked source family. -/
theorem quadratic_family_eq (medium long : Bool) (N T : ℕ) (b δ z y : ℝ) :
    familyCharge true medium long N T b δ z y =
      SourcePrimeTriples.familyCharge medium long N T b δ z y := rfl

/-- Source-selected weight and original cutoffs; no caller-selected cell data. -/
def paperFourFamilyCharge (c : Cell) (N T : ℕ) (δ : ℝ) : ℝ :=
  fourFamilyCharge (quadraticCell c) N T (cellUpper c) δ (paperZ c) (paperY c)

/-- Uniform exact actual-family reduction, not a numerical triples_upper. -/
theorem paper_source_triple_reduction (c : Cell) (hc : c ∈ paperCells)
    (N T : ℕ) (hcell : InCell c N) {δ : ℝ} (hδ : 0 < δ) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      (Real.log (N:ℝ)*(T:ℝ) + paperFourFamilyCharge c N T δ) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  have hlo := (OrdinarySourceParameters.paper_parameter_domain c hc N hcell).2.2.1
  have hn : 0 < N := nat_pos_of_log_ge_43 hlo
  have hz : 0 < paperZ c := lt_of_lt_of_le (by norm_num) (paperZ_ge_one c hc)
  have h := positiveTripleSum_le_four (quadraticCell c) N T hn hδ hz
    (paperZ_lt_paperY c hc) (log_le_cellUpper hcell)
  exact div_le_div_of_nonneg_right h (normalizingMass_pos (quadraticCell c) hn (paperZ c)).le

end
end Section4Integration.ParametricSourceTriples
