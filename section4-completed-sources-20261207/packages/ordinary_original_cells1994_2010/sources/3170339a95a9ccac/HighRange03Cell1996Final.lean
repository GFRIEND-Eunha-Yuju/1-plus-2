import Section4Integration.HighRange03TightBin
import Section4Integration.HighRange03Cell1996Certificate
import Section4Integration.HighRange03Cell1996Data
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
namespace Section4Integration.HighRange03.Cell1996
open Real Section4 Section4.Strategy Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.Linear80Upper Section4Integration.Linear80ReservedCell
open Section4Integration.LinearSharpCountInput
open Section4Integration.HighRange01
open scoped BigOperators
noncomputable section

theorem cell_error_numeric (state : Bool) (k : ℕ) (hk : k ≤ 2173) (t : ℝ)
    (hlevel : t+(k:ℝ) = 3480/2-2) (C : ℝ)
    (hc : (countRatio:ℝ)^k*rosserCount (logCost 1) state k (completeOddPrimes 1 334) ≤ C) :
    exp t * cellError state 3480 3520 1 334 k t ≤ 118275*C := by
  apply exp_cellError_tight state 334 k hk 3480 3520 t C
    (1000000000000000000000000/2143657558580515875335) (18733/20:ℝ) 118275 (by norm_num) hlevel
  · exact euler_prefix_inverse 334 (by norm_num) 2143657558580515875335 _ euler_row_integer (by norm_num) (by norm_num)
  · have hl : t+1*(k:ℝ) = 1738 := by linarith only [hlevel]
    rw [hl]
    norm_num
  · norm_num
  · exact hc

theorem middleK_le_cap (i : ℕ) : middleK i ≤ 2173 := by unfold middleK; omega

theorem middle_level (i : ℕ) (hi : i < 814) :
    (334:ℝ)+i+1+(middleK i:ℝ) = 1738 := by
  have hn : 334+i+1+middleK i = 1738 := by unfold middleK; omega
  exact_mod_cast hn

/-- Actual bin bound using the frozen original stage rows. -/
theorem middle_bin_numeric (i : ℕ) (hi : i < 814) :
    cellBinUpper 3480 3520 1 334 (middleK i) (1*(334+i)) (1*(334+i+1)) ≤
      (middleUnits i:ℝ)/1000000000000 := by
  have hg := actual_gap334 true ⟨middleK i, by
    change middleK i < 2301; have := middleK_le_cap i; omega⟩
  change normalizedGap (logCost 1) fullDensity true (middleK i) (completeOddPrimes 1 334) ≤
    (middleGapInt i:ℝ)/1000000000000 at hg
  have hc := actual_count334 true ⟨middleK i, by
    change middleK i < 2174; have := middleK_le_cap i; omega⟩
  change (countRatio:ℝ)^(middleK i)*rosserCount (logCost 1) true (middleK i)
    (completeOddPrimes 1 334) ≤ (middleCountInt i:ℝ)/1000000000000000000000000 at hc
  have hg0 : 0 ≤ (middleGapInt i:ℝ) := by exact_mod_cast (middleCert_all i hi).1
  have hc0 : 0 ≤ (middleCountInt i:ℝ) := by exact_mod_cast (middleCert_all i hi).2.1
  have hr : (i:ℝ) ≤ 813 := by exact_mod_cast (show i ≤ 813 by omega)
  have ha : (201:ℝ) ≤ 334+i := by
    have hn := Nat.cast_nonneg (α := ℝ) i
    linarith only [hn]
  have hb : (334:ℝ)+i+1 ≤ 1500 := by linarith only [hr]
  have hl : (334:ℝ)+i+1+(middleK i:ℝ) = 3480/2-2 := by
    have := middle_level i hi; norm_num; exact this
  have he := cell_error_numeric true (middleK i) (middleK_le_cap i) (334+i+1) hl _ hc
  have hbin := cell_bin_tight_upper 3480 3520 (334+i) (middleGapInt i) (middleCountInt i)
    118275 334 (middleK i) (by norm_num) ha hb hg0 hc0 hg he
  have hcoef : (118275:ℝ)*16/25 = 75696 := by norm_num
  rw [hcoef] at hbin
  have hrat : tightRationalBin 75696 (334+i) (middleGapInt i) (middleCountInt i) ≤
      (middleUnits i:ℝ)/1000000000000 := by
    apply tight_rational_middle_bound 75696 (334+(i:ℝ)) (middleGapInt i) (middleCountInt i) (middleUnits i) (by positivity)
    exact_mod_cast (middleCert_all i hi).2.2.2
  simpa only [one_mul] using hbin.trans hrat

/-- Integer certificate bounds the complete original middle interval. -/
theorem middle_numeric :
    (∑ i ∈ Finset.range 814, cellBinUpper 3480 3520 1 334 (middleK i)
      (1*(334+i)) (1*(334+i+1))) ≤ (759770323327:ℝ)/1000000000000 := by
  calc
    _ ≤ ∑ i ∈ Finset.range 814, (middleUnits i:ℝ)/1000000000000 := by
      apply Finset.sum_le_sum
      intro i hi
      exact middle_bin_numeric i (Finset.mem_range.mp hi)
    _ = _ := by
      have hs : (∑ i ∈ Finset.range 814, (middleUnits i:ℝ)) = 759770323327 := by
        exact_mod_cast middleUnits_sum
      rw [← Finset.sum_div, hs]

theorem main_gap_numeric : normalizedGap (logCost 1) fullDensity false 1738
    (completeOddPrimes 1 334) ≤ (1178959235:ℝ)/1000000000000 := by
  have hg := actual_gap334 false ⟨1738, by decide⟩
  change normalizedGap (logCost 1) fullDensity false 1738 (completeOddPrimes 1 334) ≤
    (Section4Integration.LinearProductionGap.lower_334.get 1738:ℝ)/1000000000000 at hg
  rw [main_gap_integer] at hg
  exact hg

theorem main_error_numeric : cellError false 3480 3520 1 334 1738 0 ≤
    118275*((56296202570424:ℝ)/1000000000000000000000000) := by
  have hc := actual_count334 false ⟨1738, by decide⟩
  change (countRatio:ℝ)^1738*rosserCount (logCost 1) false 1738 (completeOddPrimes 1 334) ≤
    (Section4Integration.CountRecovery416.Stage334.lower.get 1738:ℝ)/1000000000000000000000000 at hc
  rw [main_count_integer] at hc
  have he := cell_error_numeric false 1738 (by norm_num) 0 (by norm_num)
    ((56296202570424:ℝ)/1000000000000000000000000) hc
  simpa only [Real.exp_zero, one_mul] using he

/-- Main, middle, and all square/deletion debits are paid at the original cutoffs. -/
theorem actual_ordinary_3480_3520 {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : (3480:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 3520) :
    (239027639:ℝ)/1000000000 ≤ ordinaryPrimeSum false N (Real.exp 334) (Real.exp 1148) /
      normalizingMass false N (Real.exp 334) := by
  have h := ordinary_lower_cell hN he (by norm_num : (42.83:ℝ) ≤ 3480) hlo hhi
    (by norm_num) 1 (by norm_num) (by norm_num) 334 1738 814 middleK
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      intro i hi
      have hl := middle_level i (Finset.mem_range.mp hi)
      norm_num only [one_mul, Nat.cast_ofNat]
      linarith only [hl])
  dsimp only [cellLower] at h
  have hm := middle_numeric
  norm_num only [one_mul, Nat.cast_ofNat, Nat.reduceAdd] at h hm
  linarith only [h, hm, main_gap_numeric, main_error_numeric]

/-- Exactly the original paper-cell ordinary obligation; no free budget premise. -/
theorem original_cell1996_ordinary {N : ℕ} (he : Even N) (h : InCell originalCell1996 N) :
    (originalCell1996.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell1996) N
        (paperZ originalCell1996) (paperY originalCell1996) /
      normalizingMass (quadraticCell originalCell1996) N (paperZ originalCell1996) := by
  obtain ⟨hlo,hhi⟩ := original_cell_log_bounds h
  have hN := nat_pos_of_log_ge_43 (N := N) (by linarith)
  rw [original_cell_linear, original_cell_z, original_cell_y]
  exact actual_ordinary_3480_3520 hN he hlo hhi
end
end Section4Integration.HighRange03.Cell1996
