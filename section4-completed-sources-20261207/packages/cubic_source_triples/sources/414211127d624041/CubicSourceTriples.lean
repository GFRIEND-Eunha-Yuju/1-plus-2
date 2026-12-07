import Section4Integration.ParametricSourceTriples

/-!
Exact removal of the two all-large source families when the TRUE product cap
N ≤ y^3 is available. The smoothing parameter is not folded into that cap.
No numerical sieve estimate is asserted, and cells failing this hypothesis
retain all four families.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Section4Integration.CubicSourceTriples
open scoped BigOperators Classical
open Section4 Section4.Strategy Section4.ConvertedMajorant
open Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.TriangularTriple
open Section4Integration Section4Integration.PrimeWindowPlateau
open Section4Integration.ParametricSourceTriples
noncomputable section

/-- This is emptiness of the actual source family, not of an extended window. -/
theorem orderedFamily_false_eq_empty (long : Bool) (N p : ℕ) (z y R : ℝ)
    (hy : 0 < y) (hcap : (N:ℝ) ≤ y^3) :
    orderedFamily false long N p z y R = ∅ := by
  have hsub : ((N-p:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sub_le N p
  have h := allLarge_empty_of_cubic_cap (N-p) y (N:ℝ) hy hsub hcap
  simp [orderedFamily, h]

/-- Both polynomial weights and either long/short all-large family are covered. -/
theorem familyCharge_false_eq_zero (quadratic long : Bool) (N T : ℕ)
    (b δ z y : ℝ) (hy : 0 < y) (hcap : (N:ℝ) ≤ y^3) :
    familyCharge quadratic false long N T b δ z y = 0 := by
  rw [familyCharge_eq_indexed]
  apply Finset.sum_eq_zero
  intro p hp
  rw [orderedFamily_false_eq_empty long N p z y _ hy hcap]
  simp

/-- The retained source coefficients are unchanged (1/4 and 1/2). -/
def twoFamilyCharge (quadratic : Bool) (N T : ℕ) (b δ z y : ℝ) : ℝ :=
  familyCharge quadratic true false N T b δ z y +
  familyCharge quadratic true true N T b δ z y

theorem fourFamilyCharge_eq_two (quadratic : Bool) (N T : ℕ) (b δ z y : ℝ)
    (hy : 0 < y) (hcap : (N:ℝ) ≤ y^3) :
    fourFamilyCharge quadratic N T b δ z y =
      twoFamilyCharge quadratic N T b δ z y := by
  simp [fourFamilyCharge, twoFamilyCharge,
    familyCharge_false_eq_zero quadratic false N T b δ z y hy hcap,
    familyCharge_false_eq_zero quadratic true N T b δ z y hy hcap]

/-- Convert an exact logarithmic source cap to the true product inequality. -/
theorem nat_le_cube_of_log_le (N : ℕ) (y : ℝ) (hN : 0 < N) (hy : 0 < y)
    (hlog : Real.log (N:ℝ) ≤ 3 * Real.log y) : (N:ℝ) ≤ y^3 := by
  apply (Real.log_le_log_iff (by exact_mod_cast hN) (pow_pos hy 3)).mp
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlog

/-- No blanket assertion that all source cells satisfy the cubic condition. -/
theorem paper_product_cap (c : Cell) (hc : c ∈ paperCells) (N : ℕ)
    (hcell : InCell c N) (hcap : cellUpper c ≤ 3 * Real.log (paperY c)) :
    (N:ℝ) ≤ (paperY c)^3 := by
  have hlo := (OrdinarySourceParameters.paper_parameter_domain c hc N hcell).2.2.1
  have hn := nat_pos_of_log_ge_43 hlo
  have hz : 0 < paperZ c := lt_of_lt_of_le (by norm_num) (paperZ_ge_one c hc)
  exact nat_le_cube_of_log_le N (paperY c) hn
    (hz.trans (paperZ_lt_paperY c hc)) ((log_le_cellUpper hcell).trans hcap)

/-- Actual source triple bound with only the two medium families, on valid caps. -/
theorem paper_source_triple_reduction_of_cubic_cap (c : Cell) (hc : c ∈ paperCells)
    (N T : ℕ) (hcell : InCell c N) {δ : ℝ} (hδ : 0 < δ)
    (hcap : cellUpper c ≤ 3 * Real.log (paperY c)) :
    positiveTripleSum (quadraticCell c) N (paperZ c) (paperY c) /
        normalizingMass (quadraticCell c) N (paperZ c) ≤
      (Real.log (N:ℝ)*(T:ℝ) +
        twoFamilyCharge (quadraticCell c) N T (cellUpper c) δ (paperZ c) (paperY c)) /
        normalizingMass (quadraticCell c) N (paperZ c) := by
  have hz : 0 < paperZ c := lt_of_lt_of_le (by norm_num) (paperZ_ge_one c hc)
  have hy := hz.trans (paperZ_lt_paperY c hc)
  have hp := paper_product_cap c hc N hcell hcap
  have h := paper_source_triple_reduction c hc N T hcell hδ
  simpa only [paperFourFamilyCharge, fourFamilyCharge_eq_two _ _ _ _ _ _ _ hy hp]
    using h

end
end Section4Integration.CubicSourceTriples
