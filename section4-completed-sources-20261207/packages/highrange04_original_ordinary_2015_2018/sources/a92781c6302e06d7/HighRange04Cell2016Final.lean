import Section4Integration.HighRange03TightBin
import Section4Integration.HighRange04Scale
import Section4Integration.HighRange04Euler
import Section4Integration.HighRange04CountFinal
import Section4Integration.HighRange04GapFinal
import Section4Integration.HighRange04Cell2016Certificate
import Section4Integration.HighRange04Cell2016Data
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
namespace Section4Integration.HighRange04.Cell2016
open Real Section4 Section4.Strategy Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.Linear80Upper Section4Integration.Linear80ReservedCell
open Section4Integration.LinearSharpCountInput
open Section4Integration.HighRange01
open Section4Integration.HighRange03
open Section4Integration.HighRange04.Count
open scoped BigOperators
noncomputable section

theorem cell_error_numeric (state : Bool) (k : ℕ) (hk : k ≤ 2273) (t : ℝ)
    (hlevel : t+(k:ℝ) = 4450/2-2) (C : ℝ)
    (hc : (countRatio:ℝ)^k*rosserCount (logCost 1) state k (completeOddPrimes 1 426) ≤ C) :
    exp t * cellError state 4450 4500 1 426 k t ≤ 192950*C := by
  apply Section4Integration.HighRange04.exp_cellError_tight state 426 k hk 4450 4500 t C
    (1000000000000000000000000/1680708036116276442089) (766737/640:ℝ) 192950 (by norm_num) hlevel
  · exact Section4Integration.HighRange04.Euler.inverse426
  · have hl : t+1*(k:ℝ) = 2223 := by linarith only [hlevel]
    rw [hl]
    norm_num
  · norm_num
  · exact hc

theorem middleK_le_cap (i : ℕ) : middleK i ≤ 2273 := by unfold middleK; omega

theorem middle_level (i : ℕ) (hi : i < 1042) :
    (426:ℝ)+i+1+(middleK i:ℝ) = 2223 := by
  have hn : 426+i+1+middleK i = 2223 := by unfold middleK; omega
  exact_mod_cast hn

/-- Actual bin bound using the new support rows at the unchanged original cutoff. -/
theorem middle_bin_numeric (i : ℕ) (hi : i < 1042) :
    cellBinUpper 4450 4500 1 426 (middleK i) (1*(426+i)) (1*(426+i+1)) ≤
      (middleUnits i:ℝ)/1000000000000 := by
  have hg := actual_gap426 true ⟨middleK i, by
    change middleK i < 2301; have := middleK_le_cap i; omega⟩
  change normalizedGap (logCost 1) fullDensity true (middleK i) (completeOddPrimes 1 426) ≤
    (middleGapInt i:ℝ)/1000000000000 at hg
  have hc := actual_count426 true ⟨middleK i, by
    change middleK i < 2274; have := middleK_le_cap i; omega⟩
  change (countRatio:ℝ)^(middleK i)*rosserCount (logCost 1) true (middleK i)
    (completeOddPrimes 1 426) ≤ (middleCountInt i:ℝ)/1000000000000000000000000 at hc
  have hg0 : 0 ≤ (middleGapInt i:ℝ) := by exact_mod_cast (middleCert_all i hi).1
  have hc0 : 0 ≤ (middleCountInt i:ℝ) := by exact_mod_cast (middleCert_all i hi).2.1
  have hr : (i:ℝ) ≤ 1041 := by exact_mod_cast (show i ≤ 1041 by omega)
  have ha : (201:ℝ) ≤ 426+i := by
    have hn := Nat.cast_nonneg (α := ℝ) i
    linarith only [hn]
  have hb : (426:ℝ)+i+1 ≤ 1500 := by linarith only [hr]
  have hl : (426:ℝ)+i+1+(middleK i:ℝ) = 4450/2-2 := by
    have := middle_level i hi; norm_num; exact this
  have he := cell_error_numeric true (middleK i) (middleK_le_cap i) (426+i+1) hl _ hc
  have hbin := cell_bin_tight_upper 4450 4500 (426+i) (middleGapInt i) (middleCountInt i)
    192950 426 (middleK i) (by norm_num) ha hb hg0 hc0 hg he
  have hcoef : (192950:ℝ)*16/25 = 123488 := by norm_num
  rw [hcoef] at hbin
  have hrat : tightRationalBin 123488 (426+i) (middleGapInt i) (middleCountInt i) ≤
      (middleUnits i:ℝ)/1000000000000 := by
    apply tight_rational_middle_bound 123488 (426+(i:ℝ)) (middleGapInt i) (middleCountInt i) (middleUnits i) (by positivity)
    exact_mod_cast (middleCert_all i hi).2.2.2
  simpa only [one_mul] using hbin.trans hrat

/-- Integer certificate bounds the complete original middle interval. -/
theorem middle_numeric :
    (∑ i ∈ Finset.range 1042, cellBinUpper 4450 4500 1 426 (middleK i)
      (1*(426+i)) (1*(426+i+1))) ≤ (757820058306:ℝ)/1000000000000 := by
  calc
    _ ≤ ∑ i ∈ Finset.range 1042, (middleUnits i:ℝ)/1000000000000 := by
      apply Finset.sum_le_sum
      intro i hi
      exact middle_bin_numeric i (Finset.mem_range.mp hi)
    _ = _ := by
      have hs : (∑ i ∈ Finset.range 1042, (middleUnits i:ℝ)) = 757820058306 := by
        exact_mod_cast middleUnits_sum
      rw [← Finset.sum_div, hs]

theorem main_gap_numeric : normalizedGap (logCost 1) fullDensity false 2223
    (completeOddPrimes 1 426) ≤ (1162450611:ℝ)/1000000000000 := by
  have hg := actual_gap426 false ⟨2223, by decide⟩
  change normalizedGap (logCost 1) fullDensity false 2223 (completeOddPrimes 1 426) ≤
    (Section4Integration.HighRange04.Gap426.lower.get 2223:ℝ)/1000000000000 at hg
  rw [main_gap_integer] at hg
  exact hg

theorem main_error_numeric : cellError false 4450 4500 1 426 2223 0 ≤
    192950*((20270682686510:ℝ)/1000000000000000000000000) := by
  have hc := actual_count426 false ⟨2223, by decide⟩
  change (countRatio:ℝ)^2223*rosserCount (logCost 1) false 2223 (completeOddPrimes 1 426) ≤
    (Section4Integration.HighRange04.Count.Stage426.lower.get 2223:ℝ)/1000000000000000000000000 at hc
  rw [main_count_integer] at hc
  have he := cell_error_numeric false 2223 (by norm_num) 0 (by norm_num)
    ((20270682686510:ℝ)/1000000000000000000000000) hc
  simpa only [Real.exp_zero, one_mul] using he

/-- Main, middle, and all square/deletion debits are paid at the original cutoffs. -/
theorem actual_ordinary_4450_4500 {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : (4450:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 4500) :
    (240895260:ℝ)/1000000000 ≤ ordinaryPrimeSum false N (Real.exp 426) (Real.exp 1468) /
      normalizingMass false N (Real.exp 426) := by
  have h := ordinary_lower_cell hN he (by norm_num : (42.83:ℝ) ≤ 4450) hlo hhi
    (by norm_num) 1 (by norm_num) (by norm_num) 426 2223 1042 middleK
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
theorem original_cell2016_ordinary {N : ℕ} (he : Even N) (h : InCell originalCell2016 N) :
    (originalCell2016.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell2016) N
        (paperZ originalCell2016) (paperY originalCell2016) /
      normalizingMass (quadraticCell originalCell2016) N (paperZ originalCell2016) := by
  obtain ⟨hlo,hhi⟩ := original_cell_log_bounds h
  have hN := nat_pos_of_log_ge_43 (N := N) (by linarith)
  rw [original_cell_linear, original_cell_z, original_cell_y]
  exact actual_ordinary_4450_4500 hN he hlo hhi
end
end Section4Integration.HighRange04.Cell2016
