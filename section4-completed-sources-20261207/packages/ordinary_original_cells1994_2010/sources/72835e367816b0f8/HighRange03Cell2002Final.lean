import Section4Integration.HighRange03TightBin
import Section4Integration.HighRange03Cell2002Certificate
import Section4Integration.HighRange03Cell2002Data
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
namespace Section4Integration.HighRange03.Cell2002
open Real Section4 Section4.Strategy Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.Linear80Upper Section4Integration.Linear80ReservedCell
open Section4Integration.LinearSharpCountInput
open Section4Integration.HighRange01
open scoped BigOperators
noncomputable section

theorem cell_error_numeric (state : Bool) (k : ℕ) (hk : k ≤ 2173) (t : ℝ)
    (hlevel : t+(k:ℝ) = 3750/2-2) (C : ℝ)
    (hc : (countRatio:ℝ)^k*rosserCount (logCost 1) state k (completeOddPrimes 1 360) ≤ C) :
    exp t * cellError state 3750 3800 1 360 k t ≤ 137400*C := by
  apply exp_cellError_tight state 360 k hk 3750 3800 t C
    (1000000000000000000000000/1988837844747822830960) (323011/320:ℝ) 137400 (by norm_num) hlevel
  · exact euler_prefix_inverse 360 (by norm_num) 1988837844747822830960 _ euler_row_integer (by norm_num) (by norm_num)
  · have hl : t+1*(k:ℝ) = 1873 := by linarith only [hlevel]
    rw [hl]
    norm_num
  · norm_num
  · exact hc

theorem middleK_le_cap (i : ℕ) : middleK i ≤ 2173 := by unfold middleK; omega

theorem middle_level (i : ℕ) (hi : i < 876) :
    (360:ℝ)+i+1+(middleK i:ℝ) = 1873 := by
  have hn : 360+i+1+middleK i = 1873 := by unfold middleK; omega
  exact_mod_cast hn

/-- Actual bin bound using the frozen original stage rows. -/
theorem middle_bin_numeric (i : ℕ) (hi : i < 876) :
    cellBinUpper 3750 3800 1 360 (middleK i) (1*(360+i)) (1*(360+i+1)) ≤
      (middleUnits i:ℝ)/1000000000000 := by
  have hg := actual_gap360 true ⟨middleK i, by
    change middleK i < 2301; have := middleK_le_cap i; omega⟩
  change normalizedGap (logCost 1) fullDensity true (middleK i) (completeOddPrimes 1 360) ≤
    (middleGapInt i:ℝ)/1000000000000 at hg
  have hc := actual_count360 true ⟨middleK i, by
    change middleK i < 2174; have := middleK_le_cap i; omega⟩
  change (countRatio:ℝ)^(middleK i)*rosserCount (logCost 1) true (middleK i)
    (completeOddPrimes 1 360) ≤ (middleCountInt i:ℝ)/1000000000000000000000000 at hc
  have hg0 : 0 ≤ (middleGapInt i:ℝ) := by exact_mod_cast (middleCert_all i hi).1
  have hc0 : 0 ≤ (middleCountInt i:ℝ) := by exact_mod_cast (middleCert_all i hi).2.1
  have hr : (i:ℝ) ≤ 875 := by exact_mod_cast (show i ≤ 875 by omega)
  have ha : (201:ℝ) ≤ 360+i := by
    have hn := Nat.cast_nonneg (α := ℝ) i
    linarith only [hn]
  have hb : (360:ℝ)+i+1 ≤ 1500 := by linarith only [hr]
  have hl : (360:ℝ)+i+1+(middleK i:ℝ) = 3750/2-2 := by
    have := middle_level i hi; norm_num; exact this
  have he := cell_error_numeric true (middleK i) (middleK_le_cap i) (360+i+1) hl _ hc
  have hbin := cell_bin_tight_upper 3750 3800 (360+i) (middleGapInt i) (middleCountInt i)
    137400 360 (middleK i) (by norm_num) ha hb hg0 hc0 hg he
  have hcoef : (137400:ℝ)*16/25 = 87936 := by norm_num
  rw [hcoef] at hbin
  have hrat : tightRationalBin 87936 (360+i) (middleGapInt i) (middleCountInt i) ≤
      (middleUnits i:ℝ)/1000000000000 := by
    apply tight_rational_middle_bound 87936 (360+(i:ℝ)) (middleGapInt i) (middleCountInt i) (middleUnits i) (by positivity)
    exact_mod_cast (middleCert_all i hi).2.2.2
  simpa only [one_mul] using hbin.trans hrat

/-- Integer certificate bounds the complete original middle interval. -/
theorem middle_numeric :
    (∑ i ∈ Finset.range 876, cellBinUpper 3750 3800 1 360 (middleK i)
      (1*(360+i)) (1*(360+i+1))) ≤ (758240822746:ℝ)/1000000000000 := by
  calc
    _ ≤ ∑ i ∈ Finset.range 876, (middleUnits i:ℝ)/1000000000000 := by
      apply Finset.sum_le_sum
      intro i hi
      exact middle_bin_numeric i (Finset.mem_range.mp hi)
    _ = _ := by
      have hs : (∑ i ∈ Finset.range 876, (middleUnits i:ℝ)) = 758240822746 := by
        exact_mod_cast middleUnits_sum
      rw [← Finset.sum_div, hs]

theorem main_gap_numeric : normalizedGap (logCost 1) fullDensity false 1873
    (completeOddPrimes 1 360) ≤ (1185591993:ℝ)/1000000000000 := by
  have hg := actual_gap360 false ⟨1873, by decide⟩
  change normalizedGap (logCost 1) fullDensity false 1873 (completeOddPrimes 1 360) ≤
    (Section4Integration.LinearProductionGap.lower_360.get 1873:ℝ)/1000000000000 at hg
  rw [main_gap_integer] at hg
  exact hg

theorem main_error_numeric : cellError false 3750 3800 1 360 1873 0 ≤
    137400*((41158672907149:ℝ)/1000000000000000000000000) := by
  have hc := actual_count360 false ⟨1873, by decide⟩
  change (countRatio:ℝ)^1873*rosserCount (logCost 1) false 1873 (completeOddPrimes 1 360) ≤
    (Section4Integration.CountRecovery416.Stage360.lower.get 1873:ℝ)/1000000000000000000000000 at hc
  rw [main_count_integer] at hc
  have he := cell_error_numeric false 1873 (by norm_num) 0 (by norm_num)
    ((41158672907149:ℝ)/1000000000000000000000000) hc
  simpa only [Real.exp_zero, one_mul] using he

/-- Main, middle, and all square/deletion debits are paid at the original cutoffs. -/
theorem actual_ordinary_3750_3800 {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : (3750:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 3800) :
    (240482680:ℝ)/1000000000 ≤ ordinaryPrimeSum false N (Real.exp 360) (Real.exp 1236) /
      normalizingMass false N (Real.exp 360) := by
  have h := ordinary_lower_cell hN he (by norm_num : (42.83:ℝ) ≤ 3750) hlo hhi
    (by norm_num) 1 (by norm_num) (by norm_num) 360 1873 876 middleK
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
theorem original_cell2002_ordinary {N : ℕ} (he : Even N) (h : InCell originalCell2002 N) :
    (originalCell2002.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell2002) N
        (paperZ originalCell2002) (paperY originalCell2002) /
      normalizingMass (quadraticCell originalCell2002) N (paperZ originalCell2002) := by
  obtain ⟨hlo,hhi⟩ := original_cell_log_bounds h
  have hN := nat_pos_of_log_ge_43 (N := N) (by linarith)
  rw [original_cell_linear, original_cell_z, original_cell_y]
  exact actual_ordinary_3750_3800 hN he hlo hhi
end
end Section4Integration.HighRange03.Cell2002
