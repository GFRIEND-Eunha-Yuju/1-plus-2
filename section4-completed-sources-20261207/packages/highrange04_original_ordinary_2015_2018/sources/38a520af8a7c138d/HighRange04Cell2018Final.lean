import Section4Integration.HighRange03TightBin
import Section4Integration.HighRange04Scale
import Section4Integration.HighRange04Euler
import Section4Integration.HighRange04CountFinal
import Section4Integration.HighRange04GapFinal
import Section4Integration.HighRange04Cell2018Certificate
import Section4Integration.HighRange04Cell2018Data
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
namespace Section4Integration.HighRange04.Cell2018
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
    (hlevel : t+(k:ℝ) = 4550/2-2) (C : ℝ)
    (hc : (countRatio:ℝ)^k*rosserCount (logCost 1) state k (completeOddPrimes 1 436) ≤ C) :
    exp t * cellError state 4550 4600 1 436 k t ≤ 201925*C := by
  apply Section4Integration.HighRange04.exp_cellError_tight state 436 k hk 4550 4600 t C
    (1000000000000000000000000/1642159686490954447174) (391991/320:ℝ) 201925 (by norm_num) hlevel
  · exact Section4Integration.HighRange04.Euler.inverse436
  · have hl : t+1*(k:ℝ) = 2273 := by linarith only [hlevel]
    rw [hl]
    norm_num
  · norm_num
  · exact hc

theorem middleK_le_cap (i : ℕ) : middleK i ≤ 2273 := by unfold middleK; omega

theorem middle_level (i : ℕ) (hi : i < 1064) :
    (436:ℝ)+i+1+(middleK i:ℝ) = 2273 := by
  have hn : 436+i+1+middleK i = 2273 := by unfold middleK; omega
  exact_mod_cast hn

/-- Actual bin bound using the new support rows at the unchanged original cutoff. -/
theorem middle_bin_numeric (i : ℕ) (hi : i < 1064) :
    cellBinUpper 4550 4600 1 436 (middleK i) (1*(436+i)) (1*(436+i+1)) ≤
      (middleUnits i:ℝ)/1000000000000 := by
  have hg := actual_gap436 true ⟨middleK i, by
    change middleK i < 2301; have := middleK_le_cap i; omega⟩
  change normalizedGap (logCost 1) fullDensity true (middleK i) (completeOddPrimes 1 436) ≤
    (middleGapInt i:ℝ)/1000000000000 at hg
  have hc := actual_count436 true ⟨middleK i, by
    change middleK i < 2274; have := middleK_le_cap i; omega⟩
  change (countRatio:ℝ)^(middleK i)*rosserCount (logCost 1) true (middleK i)
    (completeOddPrimes 1 436) ≤ (middleCountInt i:ℝ)/1000000000000000000000000 at hc
  have hg0 : 0 ≤ (middleGapInt i:ℝ) := by exact_mod_cast (middleCert_all i hi).1
  have hc0 : 0 ≤ (middleCountInt i:ℝ) := by exact_mod_cast (middleCert_all i hi).2.1
  have hr : (i:ℝ) ≤ 1063 := by exact_mod_cast (show i ≤ 1063 by omega)
  have ha : (201:ℝ) ≤ 436+i := by
    have hn := Nat.cast_nonneg (α := ℝ) i
    linarith only [hn]
  have hb : (436:ℝ)+i+1 ≤ 1500 := by linarith only [hr]
  have hl : (436:ℝ)+i+1+(middleK i:ℝ) = 4550/2-2 := by
    have := middle_level i hi; norm_num; exact this
  have he := cell_error_numeric true (middleK i) (middleK_le_cap i) (436+i+1) hl _ hc
  have hbin := cell_bin_tight_upper 4550 4600 (436+i) (middleGapInt i) (middleCountInt i)
    201925 436 (middleK i) (by norm_num) ha hb hg0 hc0 hg he
  have hcoef : (201925:ℝ)*16/25 = 129232 := by norm_num
  rw [hcoef] at hbin
  have hrat : tightRationalBin 129232 (436+i) (middleGapInt i) (middleCountInt i) ≤
      (middleUnits i:ℝ)/1000000000000 := by
    apply tight_rational_middle_bound 129232 (436+(i:ℝ)) (middleGapInt i) (middleCountInt i) (middleUnits i) (by positivity)
    exact_mod_cast (middleCert_all i hi).2.2.2
  simpa only [one_mul] using hbin.trans hrat

/-- Integer certificate bounds the complete original middle interval. -/
theorem middle_numeric :
    (∑ i ∈ Finset.range 1064, cellBinUpper 4550 4600 1 436 (middleK i)
      (1*(436+i)) (1*(436+i+1))) ≤ (757000340541:ℝ)/1000000000000 := by
  calc
    _ ≤ ∑ i ∈ Finset.range 1064, (middleUnits i:ℝ)/1000000000000 := by
      apply Finset.sum_le_sum
      intro i hi
      exact middle_bin_numeric i (Finset.mem_range.mp hi)
    _ = _ := by
      have hs : (∑ i ∈ Finset.range 1064, (middleUnits i:ℝ)) = 757000340541 := by
        exact_mod_cast middleUnits_sum
      rw [← Finset.sum_div, hs]

theorem main_gap_numeric : normalizedGap (logCost 1) fullDensity false 2273
    (completeOddPrimes 1 436) ≤ (1181905335:ℝ)/1000000000000 := by
  have hg := actual_gap436 false ⟨2273, by decide⟩
  change normalizedGap (logCost 1) fullDensity false 2273 (completeOddPrimes 1 436) ≤
    (Section4Integration.HighRange04.Gap436.lower.get 2273:ℝ)/1000000000000 at hg
  rw [main_gap_integer] at hg
  exact hg

theorem main_error_numeric : cellError false 4550 4600 1 436 2273 0 ≤
    201925*((18855749292446:ℝ)/1000000000000000000000000) := by
  have hc := actual_count436 false ⟨2273, by decide⟩
  change (countRatio:ℝ)^2273*rosserCount (logCost 1) false 2273 (completeOddPrimes 1 436) ≤
    (Section4Integration.HighRange04.Count.Stage436.lower.get 2273:ℝ)/1000000000000000000000000 at hc
  rw [main_count_integer] at hc
  have he := cell_error_numeric false 2273 (by norm_num) 0 (by norm_num)
    ((18855749292446:ℝ)/1000000000000000000000000) hc
  simpa only [Real.exp_zero, one_mul] using he

/-- Main, middle, and all square/deletion debits are paid at the original cutoffs. -/
theorem actual_ordinary_4550_4600 {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : (4550:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 4600) :
    (241696297:ℝ)/1000000000 ≤ ordinaryPrimeSum false N (Real.exp 436) (Real.exp 1500) /
      normalizingMass false N (Real.exp 436) := by
  have h := ordinary_lower_cell hN he (by norm_num : (42.83:ℝ) ≤ 4550) hlo hhi
    (by norm_num) 1 (by norm_num) (by norm_num) 436 2273 1064 middleK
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
theorem original_cell2018_ordinary {N : ℕ} (he : Even N) (h : InCell originalCell2018 N) :
    (originalCell2018.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell originalCell2018) N
        (paperZ originalCell2018) (paperY originalCell2018) /
      normalizingMass (quadraticCell originalCell2018) N (paperZ originalCell2018) := by
  obtain ⟨hlo,hhi⟩ := original_cell_log_bounds h
  have hN := nat_pos_of_log_ge_43 (N := N) (by linarith)
  rw [original_cell_linear, original_cell_z, original_cell_y]
  exact actual_ordinary_4550_4600 hN he hlo hhi
end
end Section4Integration.HighRange04.Cell2018
