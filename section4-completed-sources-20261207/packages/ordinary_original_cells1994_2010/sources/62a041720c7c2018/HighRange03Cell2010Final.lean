import Section4Integration.HighRange03Bin
import Section4Integration.HighRange03Cell2010Certificate
import Section4Integration.HighRange03Cell2010Data
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
namespace Section4Integration.HighRange03.Cell2010
open Real Section4 Section4.Strategy Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.Linear80Upper Section4Integration.Linear80ReservedCell
open Section4Integration.LinearSharpCountInput
open Section4Integration.HighRange01
open scoped BigOperators
noncomputable section

theorem middleK_le_cap (i : ℕ) : middleK i ≤ 2173 := by unfold middleK; omega

theorem middle_level (i : ℕ) (hi : i < 970) :
    (398:ℝ)+i+1+(middleK i:ℝ) = 2073 := by
  have hn : 398+i+1+middleK i = 2073 := by unfold middleK; omega
  exact_mod_cast hn

/-- Actual bin bound using the frozen original stage rows. -/
theorem middle_bin_numeric (i : ℕ) (hi : i < 970) :
    cellBinUpper 4150 4200 1 398 (middleK i) (1*(398+i)) (1*(398+i+1)) ≤
      (middleUnits i:ℝ)/1000000000000 := by
  have hg := actual_gap398 true ⟨middleK i, by
    change middleK i < 2301; have := middleK_le_cap i; omega⟩
  change normalizedGap (logCost 1) fullDensity true (middleK i) (completeOddPrimes 1 398) ≤
    (middleGapInt i:ℝ)/1000000000000 at hg
  have hc := actual_count398 true ⟨middleK i, by
    change middleK i < 2174; have := middleK_le_cap i; omega⟩
  change (countRatio:ℝ)^(middleK i)*rosserCount (logCost 1) true (middleK i)
    (completeOddPrimes 1 398) ≤ (middleCountInt i:ℝ)/1000000000000000000000000 at hc
  have hg0 : 0 ≤ (middleGapInt i:ℝ) := by exact_mod_cast (middleCert_all i hi).1
  have hc0 : 0 ≤ (middleCountInt i:ℝ) := by exact_mod_cast (middleCert_all i hi).2.1
  have hr : (i:ℝ) ≤ 969 := by exact_mod_cast (show i ≤ 969 by omega)
  have ha : (201:ℝ) ≤ 398+i := by
    have hn := Nat.cast_nonneg (α := ℝ) i
    linarith only [hn]
  have hb : (398:ℝ)+i+1 ≤ 1500 := by linarith only [hr]
  have hl : (398:ℝ)+i+1+(middleK i:ℝ) = 4150/2-2 := by
    have := middle_level i hi; norm_num; exact this
  have hbin := Section4Integration.HighRange03.cell_bin_upper 4150 4200 (398+i) (middleGapInt i) (middleCountInt i)
    398 (middleK i) (by norm_num) (middleK_le_cap i) (by norm_num) (by norm_num)
    (by norm_num) ha hb hl hg0 hc0 hg hc
  have hrat : rationalBin (398+i) (middleGapInt i) (middleCountInt i) ≤
      (middleUnits i:ℝ)/1000000000000 := by
    apply rational_middle_bound (398+(i:ℝ)) (middleGapInt i) (middleCountInt i) (middleUnits i) (by positivity)
    exact_mod_cast (middleCert_all i hi).2.2.2
  simpa only [one_mul] using hbin.trans hrat

/-- Integer certificate bounds the complete original middle interval. -/
theorem middle_numeric :
    (∑ i ∈ Finset.range 970, cellBinUpper 4150 4200 1 398 (middleK i)
      (1*(398+i)) (1*(398+i+1))) ≤ (757638176927:ℝ)/1000000000000 := by
  calc
    _ ≤ ∑ i ∈ Finset.range 970, (middleUnits i:ℝ)/1000000000000 := by
      apply Finset.sum_le_sum
      intro i hi
      exact middle_bin_numeric i (Finset.mem_range.mp hi)
    _ = _ := by
      have hs : (∑ i ∈ Finset.range 970, (middleUnits i:ℝ)) = 757638176927 := by
        exact_mod_cast middleUnits_sum
      rw [← Finset.sum_div, hs]

theorem main_gap_numeric : normalizedGap (logCost 1) fullDensity false 2073
    (completeOddPrimes 1 398) ≤ (1179264416:ℝ)/1000000000000 := by
  have hg := actual_gap398 false ⟨2073, by decide⟩
  change normalizedGap (logCost 1) fullDensity false 2073 (completeOddPrimes 1 398) ≤
    (Section4Integration.LinearProductionGap.lower_398.get 2073:ℝ)/1000000000000 at hg
  rw [main_gap_integer] at hg
  exact hg

theorem main_error_numeric : cellError false 4150 4200 1 398 2073 0 ≤
    185000*((27120346086876:ℝ)/1000000000000000000000000) := by
  have hc := actual_count398 false ⟨2073, by decide⟩
  change (countRatio:ℝ)^2073*rosserCount (logCost 1) false 2073 (completeOddPrimes 1 398) ≤
    (Section4Integration.CountRecovery416.Stage398.lower.get 2073:ℝ)/1000000000000000000000000 at hc
  rw [main_count_integer] at hc
  have he := exp_cellError_upper false 398 2073 (by norm_num) (by norm_num)
    4150 4200 0 ((27120346086876:ℝ)/1000000000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  simpa only [Real.exp_zero, one_mul] using he

/-- Main, middle, and all square/deletion debits are paid at the original cutoffs. -/
theorem actual_ordinary_4150_4200 {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : (4150:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 4200) :
    (241142270:ℝ)/1000000000 ≤ ordinaryPrimeSum false N (Real.exp 398) (Real.exp 1368) /
      normalizingMass false N (Real.exp 398) := by
  have h := ordinary_lower_cell hN he (by norm_num : (42.83:ℝ) ≤ 4150) hlo hhi
    (by norm_num) 1 (by norm_num) (by norm_num) 398 2073 970 middleK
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
theorem original_cell2010_ordinary {N : ℕ} (he : Even N) (h : InCell originalCell2010 N) :
    (originalCell2010.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell2010) N
        (paperZ originalCell2010) (paperY originalCell2010) /
      normalizingMass (quadraticCell originalCell2010) N (paperZ originalCell2010) := by
  obtain ⟨hlo,hhi⟩ := original_cell_log_bounds h
  have hN := nat_pos_of_log_ge_43 (N := N) (by linarith)
  rw [original_cell_linear, original_cell_z, original_cell_y]
  exact actual_ordinary_4150_4200 hN he hlo hhi
end
end Section4Integration.HighRange03.Cell2010
