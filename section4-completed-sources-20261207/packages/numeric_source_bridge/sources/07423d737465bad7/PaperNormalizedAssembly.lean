import Section4Integration.ParametricSourceTriples
import Section4.RosserLocalDensity

/-!
Source-normalized assembly for either polynomial weight and arbitrary finite
families of actual local Rosser masses. No table coefficient or endpoint budget
is asserted here. In particular, the caller must prove the actual four-family
to-group estimate and the actual localMass/eulerProduct ratios. All four source
families, the original cell cutoffs and the original normalizer are retained.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Section4Integration.PaperNormalizedAssembly
open scoped BigOperators Classical
open Section4 Section4.Strategy Section4.RosserLocalDensity
open Section4Integration Section4Integration.TriangularTriple
open Section4Integration.ParametricSourceTriples
open Section4Integration.PrimeWindowPlateau
noncomputable section

/-- Reciprocal of the source polynomial's integral: linear 2, quadratic 6. -/
def normalizationCoefficient (quadratic : Bool) : ℝ := if quadratic then 6 else 2

@[simp] theorem normalizationCoefficient_false : normalizationCoefficient false = 2 := rfl
@[simp] theorem normalizationCoefficient_true : normalizationCoefficient true = 6 := rfl

theorem normalizationCoefficient_pos (quadratic : Bool) :
    0 < normalizationCoefficient quadratic := by cases quadratic <;> norm_num [normalizationCoefficient]

theorem normalizingMass_eq (quadratic : Bool) (N : ℕ) (z : ℝ) :
    normalizingMass quadratic N z =
      ((N : ℝ) / normalizationCoefficient quadratic) * eulerProduct N z := by
  cases quadratic <;> rfl

/-- The group mass G must come from the same source estimate used in assembly. -/
def normalizedGroup (quadratic : Bool) (N : ℕ) (G : ℝ) : ℝ :=
  (normalizationCoefficient quadratic * Real.log (N : ℝ) / (N : ℝ)) * G

theorem normalizedGroup_nonneg (quadratic : Bool) (N : ℕ) {G : ℝ} (hG : 0 ≤ G) :
    0 ≤ normalizedGroup quadratic N G :=
  mul_nonneg (div_nonneg (mul_nonneg (normalizationCoefficient_pos quadratic).le
    (Real.log_natCast_nonneg N)) (Nat.cast_nonneg N)) hG

/-- Exact algebra with the actual source normalizingMass, not a surrogate mass. -/
theorem mass_normalization (quadratic : Bool) {N : ℕ} (hN : 0 < N)
    (z L G : ℝ) :
    Real.log (N : ℝ) * (L * G) / normalizingMass quadratic N z =
      (L / eulerProduct N z) * normalizedGroup quadratic N G := by
  have hn : (N : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hN)
  have hv := (eulerProduct_pos N z).ne'
  have hk := (normalizationCoefficient_pos quadratic).ne'
  rw [normalizingMass_eq]
  unfold normalizedGroup
  field_simp

/-- Retains checked, cost, cap, actual prime list and N-dependent deletion. -/
theorem localMass_normalization (quadratic : Bool) {N : ℕ} (hN : 0 < N)
    (z : ℝ) (cost : ℕ → ℕ) (checked : Bool) (k : ℕ) (ps : List ℕ) (G : ℝ) :
    Real.log (N : ℝ) * (localMass cost checked k ps N * G) /
        normalizingMass quadratic N z =
      (localMass cost checked k ps N / eulerProduct N z) *
        normalizedGroup quadratic N G :=
  mass_normalization quadratic hN z _ G

/-- A ratio estimate is an explicit remaining obligation, never an assumed
numerical certificate. No sign assumption on individual Rosser coefficients. -/
theorem normalized_localMass_le (quadratic : Bool) {N : ℕ} (hN : 0 < N)
    (z : ℝ) (cost : ℕ → ℕ) (checked : Bool) (k : ℕ) (ps : List ℕ)
    {G factor : ℝ} (hG : 0 ≤ G)
    (hratio : localMass cost checked k ps N / eulerProduct N z ≤ factor) :
    Real.log (N : ℝ) * (localMass cost checked k ps N * G) /
        normalizingMass quadratic N z ≤ factor * normalizedGroup quadratic N G := by
  rw [localMass_normalization quadratic hN]
  exact mul_le_mul_of_nonneg_right hratio (normalizedGroup_nonneg quadratic N hG)

/-- Every term uses a genuine prime complement in the original source range. -/
theorem familyCharge_nonneg (quadratic medium long : Bool) (N T : ℕ)
    (b δ z y : ℝ) : 0 ≤ familyCharge quadratic medium long N T b δ z y := by
  rw [familyCharge_eq_indexed]
  apply Finset.sum_nonneg
  intro p hp
  have hp0 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  apply Finset.sum_nonneg
  intro t ht
  exact div_nonneg (primeWeight_pos quadratic hp0.2.1 (Finset.mem_range.mp hp0.1)).le
    (familyDenominator_pos medium long).le

theorem fourFamilyCharge_nonneg (quadratic : Bool) (N T : ℕ) (b δ z y : ℝ) :
    0 ≤ fourFamilyCharge quadratic N T b δ z y := by
  exact add_nonneg
    (add_nonneg (familyCharge_nonneg quadratic true false N T b δ z y)
      (familyCharge_nonneg quadratic true true N T b δ z y))
    (add_nonneg (familyCharge_nonneg quadratic false false N T b δ z y)
      (familyCharge_nonneg quadratic false true N T b δ z y))

/-- Finite indexing keeps medium/all-large and short/long, including all four. -/
theorem fourFamilyCharge_eq_sum (quadratic : Bool) (N T : ℕ) (b δ z y : ℝ) :
    fourFamilyCharge quadratic N T b δ z y =
      ∑ medium : Bool, ∑ long : Bool, familyCharge quadratic medium long N T b δ z y := by
  simp only [fourFamilyCharge, Fintype.sum_bool]
  ring

/-- Assemble four separately proved, genuine family estimates without dropping
an all-large or long family. H may contain signed Rosser sums. -/
theorem fourFamilyCharge_le_groups (quadratic : Bool) (N T : ℕ) (b δ z y : ℝ)
    (H : Bool → Bool → ℝ)
    (hfam : ∀ medium long, familyCharge quadratic medium long N T b δ z y ≤
      Real.log (N : ℝ) * H medium long) :
    fourFamilyCharge quadratic N T b δ z y ≤
      Real.log (N : ℝ) * ∑ medium : Bool, ∑ long : Bool, H medium long := by
  rw [fourFamilyCharge_eq_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro medium hm
  apply Finset.sum_le_sum
  intro long hl
  exact hfam medium long

variable {ι : Type*} [Fintype ι]

/-- Caller-provided group data retain their real local-mass and complex error. -/
def localGroupSum (N : ℕ) (cost : ι → ℕ → ℕ) (checked : ι → Bool)
    (cap : ι → ℕ) (primes : ι → List ℕ) (G : ι → ℝ) (E : ι → ℂ) : ℝ :=
  ∑ i, (localMass (cost i) (checked i) (cap i) (primes i) N * G i + ‖E i‖)

def normalizedPrincipal (quadratic : Bool) (N : ℕ) (factor G : ι → ℝ) : ℝ :=
  ∑ i, factor i * normalizedGroup quadratic N (G i)

def normalizedCharacters (quadratic : Bool) (N : ℕ) (z : ℝ) (E : ι → ℂ) : ℝ :=
  ∑ i, Real.log (N : ℝ) * ‖E i‖ / normalizingMass quadratic N z

theorem normalizedCharacters_nonneg (quadratic : Bool) {N : ℕ}
    (hN : 0 < N) (z : ℝ) (E : ι → ℂ) :
    0 ≤ normalizedCharacters quadratic N z E := by
  exact Finset.sum_nonneg fun i _ => div_nonneg
    (mul_nonneg (Real.log_natCast_nonneg N) (norm_nonneg _))
    (normalizingMass_pos quadratic hN z).le

/-- Arbitrary finite group count; neither Fin 5 nor the two first-cell tables
are hardcoded. All ratios refer to the exact source Euler product. -/
theorem localGroupSum_normalized_le (quadratic : Bool) {N : ℕ} (hN : 0 < N)
    (z : ℝ) (cost : ι → ℕ → ℕ) (checked : ι → Bool) (cap : ι → ℕ)
    (primes : ι → List ℕ) (G : ι → ℝ) (E : ι → ℂ) (factor : ι → ℝ)
    (hG : ∀ i, 0 ≤ G i)
    (hratio : ∀ i, localMass (cost i) (checked i) (cap i) (primes i) N /
      eulerProduct N z ≤ factor i) :
    Real.log (N : ℝ) * localGroupSum N cost checked cap primes G E /
        normalizingMass quadratic N z ≤
      normalizedPrincipal quadratic N factor G + normalizedCharacters quadratic N z E := by
  simp only [localGroupSum, normalizedPrincipal, normalizedCharacters,
    Finset.mul_sum, Finset.sum_div, mul_add, add_div, Finset.sum_add_distrib]
  apply add_le_add _ le_rfl
  apply Finset.sum_le_sum
  intro i hi
  exact normalized_localMass_le quadratic hN z (cost i) (checked i) (cap i)
    (primes i) (hG i) (hratio i)

/-- Parameter-level assembly. The four-family-to-group estimate must already
be proved for the actual source object; this theorem supplies no sieve bound. -/
theorem positiveTripleSum_normalized_le_groups (quadratic : Bool) {N : ℕ}
    (T : ℕ) {b δ z y : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hz : 0 < z)
    (hzy : z < y) (hb : Real.log (N : ℝ) ≤ b)
    (cost : ι → ℕ → ℕ) (checked : ι → Bool) (cap : ι → ℕ)
    (primes : ι → List ℕ) (G : ι → ℝ) (E : ι → ℂ) (factor : ι → ℝ)
    (hG : ∀ i, 0 ≤ G i)
    (hratio : ∀ i, localMass (cost i) (checked i) (cap i) (primes i) N /
      eulerProduct N z ≤ factor i)
    (hgroups : fourFamilyCharge quadratic N T b δ z y ≤
      Real.log (N : ℝ) * localGroupSum N cost checked cap primes G E) :
    positiveTripleSum quadratic N z y / normalizingMass quadratic N z ≤
      normalizedPrincipal quadratic N factor G + normalizedCharacters quadratic N z E +
        Real.log (N : ℝ) * (T : ℝ) / normalizingMass quadratic N z := by
  have hsource := positiveTripleSum_le_four quadratic N T hN hδ hz hzy hb
  have hmass := (normalizingMass_pos quadratic hN z).le
  have hsum := localGroupSum_normalized_le quadratic hN z cost checked cap primes G E factor hG hratio
  calc
    _ ≤ (Real.log (N : ℝ) * (T : ℝ) + fourFamilyCharge quadratic N T b δ z y) /
        normalizingMass quadratic N z := div_le_div_of_nonneg_right hsource hmass
    _ ≤ (Real.log (N : ℝ) * (T : ℝ) +
        Real.log (N : ℝ) * localGroupSum N cost checked cap primes G E) /
        normalizingMass quadratic N z :=
      div_le_div_of_nonneg_right (add_le_add le_rfl hgroups) hmass
    _ = Real.log (N : ℝ) * (T : ℝ) / normalizingMass quadratic N z +
        Real.log (N : ℝ) * localGroupSum N cost checked cap primes G E /
        normalizingMass quadratic N z := add_div _ _ _
    _ ≤ Real.log (N : ℝ) * (T : ℝ) / normalizingMass quadratic N z +
        (normalizedPrincipal quadratic N factor G + normalizedCharacters quadratic N z E) :=
      add_le_add le_rfl hsum
    _ = _ := by ring

/-- Original cell, switch, cutoffs and normalizer; no substituted first-cell data. -/
theorem paper_normalized_le_groups (c : Cell) (hc : c ∈ paperCells) (N T : ℕ)
    (hcell : InCell c N) {δ : ℝ} (hδ : 0 < δ)
    (cost : ι → ℕ → ℕ) (checked : ι → Bool) (cap : ι → ℕ)
    (primes : ι → List ℕ) (G : ι → ℝ) (E : ι → ℂ) (factor : ι → ℝ)
    (hG : ∀ i, 0 ≤ G i)
    (hratio : ∀ i, localMass (cost i) (checked i) (cap i) (primes i) N /
      eulerProduct N (paperZ c) ≤ factor i)
    (hgroups : paperFourFamilyCharge c N T δ ≤
      Real.log (N : ℝ) * localGroupSum N cost checked cap primes G E) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      normalizedPrincipal (quadraticCell c) N factor G +
        normalizedCharacters (quadraticCell c) N (paperZ c) E +
        Real.log (N : ℝ) * (T : ℝ) / normalizingMass (quadraticCell c) N (paperZ c) := by
  have hlo := (OrdinarySourceParameters.paper_parameter_domain c hc N hcell).2.2.1
  have hn : 0 < N := nat_pos_of_log_ge_43 hlo
  have hz : 0 < paperZ c := lt_of_lt_of_le (by norm_num) (paperZ_ge_one c hc)
  exact positiveTripleSum_normalized_le_groups (quadraticCell c) T hn hδ hz
    (paperZ_lt_paperY c hc) (log_le_cellUpper hcell)
    cost checked cap primes G E factor hG hratio hgroups

/-- A joint P+C allocation is permitted only within this cell's original
printed P+C total. The endpoint is a separate explicit source obligation. -/
theorem paper_upper_of_joint_estimates (c : Cell) (hc : c ∈ paperCells) (N T : ℕ)
    (hcell : InCell c N) {δ : ℝ} (hδ : 0 < δ)
    (cost : ι → ℕ → ℕ) (checked : ι → Bool) (cap : ι → ℕ)
    (primes : ι → List ℕ) (G : ι → ℝ) (E : ι → ℂ) (factor : ι → ℝ)
    (hG : ∀ i, 0 ≤ G i)
    (hratio : ∀ i, localMass (cost i) (checked i) (cap i) (primes i) N /
      eulerProduct N (paperZ c) ≤ factor i)
    (hgroups : paperFourFamilyCharge c N T δ ≤
      Real.log (N : ℝ) * localGroupSum N cost checked cap primes G E)
    (hpc : normalizedPrincipal (quadraticCell c) N factor G +
      normalizedCharacters (quadraticCell c) N (paperZ c) E ≤
        (c.principal : ℝ) / valueScale + (c.character : ℝ) / valueScale)
    (hend : Real.log (N : ℝ) * (T : ℝ) / normalizingMass (quadraticCell c) N (paperZ c) ≤
      (c.endpoint : ℝ) / valueScale) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      (c.principal : ℝ) / valueScale + (c.character : ℝ) / valueScale +
        (c.endpoint : ℝ) / valueScale :=
  (paper_normalized_le_groups c hc N T hcell hδ cost checked cap primes G E factor
    hG hratio hgroups).trans (add_le_add hpc hend)

end
end Section4Integration.PaperNormalizedAssembly
