import Section4Integration.LinearProductionPrefix004
import Section4Integration.LinearProductionStep005
import Section4Integration.LinearProductionStep006
import Section4Integration.LinearProductionStep007
import Section4Integration.LinearProductionStep008
import Section4Integration.LinearProductionStep009
import Section4Integration.LinearProductionStep010
import Section4Integration.LinearProductionStep011
import Section4Integration.LinearProductionStep012
import Section4Integration.LinearProductionStep013
import Section4Integration.LinearProductionStep014
import Section4Integration.LinearProductionStep015
import Section4Integration.LinearProductionStep016

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
noncomputable section

open Section4Integration.LinearPsiSieveBins

/-- Actual gap after 5 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_5 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 5) ≤
      (table capacity upper_5 lower_5 b k : ℝ)/scale := by
  have hd := inputs_actual 416 5 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_4 lower_4 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 6 upper_4 lower_4
      (by decide) (by decide) bounds_5_false bounds_5_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 5 (by decide) scale
    (by decide) (binData 416 5) hd (table capacity upper_4 lower_4)
    (stagePrimes (binData 416) 4) (positive_stage 4 (by decide)) hn gap_4 b k
  have hc : (tableStep capacity scale 5 (binData 416 5)
      (table capacity upper_4 lower_4) b k : ℝ) ≤
        (table capacity upper_5 lower_5 b k : ℝ) := by exact_mod_cast step_5 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 6 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_6 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 6) ≤
      (table capacity upper_6 lower_6 b k : ℝ)/scale := by
  have hd := inputs_actual 416 6 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_5 lower_5 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 8 upper_5 lower_5
      (by decide) (by decide) bounds_6_false bounds_6_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 6 (by decide) scale
    (by decide) (binData 416 6) hd (table capacity upper_5 lower_5)
    (stagePrimes (binData 416) 5) (positive_stage 5 (by decide)) hn gap_5 b k
  have hc : (tableStep capacity scale 6 (binData 416 6)
      (table capacity upper_5 lower_5) b k : ℝ) ≤
        (table capacity upper_6 lower_6 b k : ℝ) := by exact_mod_cast step_6 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 7 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_7 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 7) ≤
      (table capacity upper_7 lower_7 b k : ℝ)/scale := by
  have hd := inputs_actual 416 7 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_6 lower_6 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 10 upper_6 lower_6
      (by decide) (by decide) bounds_7_false bounds_7_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 7 (by decide) scale
    (by decide) (binData 416 7) hd (table capacity upper_6 lower_6)
    (stagePrimes (binData 416) 6) (positive_stage 6 (by decide)) hn gap_6 b k
  have hc : (tableStep capacity scale 7 (binData 416 7)
      (table capacity upper_6 lower_6) b k : ℝ) ≤
        (table capacity upper_7 lower_7 b k : ℝ) := by exact_mod_cast step_7 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 8 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_8 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 8) ≤
      (table capacity upper_8 lower_8 b k : ℝ)/scale := by
  have hd := inputs_actual 416 8 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_7 lower_7 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 13 upper_7 lower_7
      (by decide) (by decide) bounds_8_false bounds_8_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 8 (by decide) scale
    (by decide) (binData 416 8) hd (table capacity upper_7 lower_7)
    (stagePrimes (binData 416) 7) (positive_stage 7 (by decide)) hn gap_7 b k
  have hc : (tableStep capacity scale 8 (binData 416 8)
      (table capacity upper_7 lower_7) b k : ℝ) ≤
        (table capacity upper_8 lower_8 b k : ℝ) := by exact_mod_cast step_8 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 9 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_9 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 9) ≤
      (table capacity upper_9 lower_9 b k : ℝ)/scale := by
  have hd := inputs_actual 416 9 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_8 lower_8 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 17 upper_8 lower_8
      (by decide) (by decide) bounds_9_false bounds_9_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 9 (by decide) scale
    (by decide) (binData 416 9) hd (table capacity upper_8 lower_8)
    (stagePrimes (binData 416) 8) (positive_stage 8 (by decide)) hn gap_8 b k
  have hc : (tableStep capacity scale 9 (binData 416 9)
      (table capacity upper_8 lower_8) b k : ℝ) ≤
        (table capacity upper_9 lower_9 b k : ℝ) := by exact_mod_cast step_9 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 10 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_10 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 10) ≤
      (table capacity upper_10 lower_10 b k : ℝ)/scale := by
  have hd := inputs_actual 416 10 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_9 lower_9 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 19 upper_9 lower_9
      (by decide) (by decide) bounds_10_false bounds_10_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 10 (by decide) scale
    (by decide) (binData 416 10) hd (table capacity upper_9 lower_9)
    (stagePrimes (binData 416) 9) (positive_stage 9 (by decide)) hn gap_9 b k
  have hc : (tableStep capacity scale 10 (binData 416 10)
      (table capacity upper_9 lower_9) b k : ℝ) ≤
        (table capacity upper_10 lower_10 b k : ℝ) := by exact_mod_cast step_10 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 11 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_11 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 11) ≤
      (table capacity upper_11 lower_11 b k : ℝ)/scale := by
  have hd := inputs_actual 416 11 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_10 lower_10 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 21 upper_10 lower_10
      (by decide) (by decide) bounds_11_false bounds_11_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 11 (by decide) scale
    (by decide) (binData 416 11) hd (table capacity upper_10 lower_10)
    (stagePrimes (binData 416) 10) (positive_stage 10 (by decide)) hn gap_10 b k
  have hc : (tableStep capacity scale 11 (binData 416 11)
      (table capacity upper_10 lower_10) b k : ℝ) ≤
        (table capacity upper_11 lower_11 b k : ℝ) := by exact_mod_cast step_11 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 12 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_12 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 12) ≤
      (table capacity upper_12 lower_12 b k : ℝ)/scale := by
  have hd := inputs_actual 416 12 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_11 lower_11 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 24 upper_11 lower_11
      (by decide) (by decide) bounds_12_false bounds_12_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 12 (by decide) scale
    (by decide) (binData 416 12) hd (table capacity upper_11 lower_11)
    (stagePrimes (binData 416) 11) (positive_stage 11 (by decide)) hn gap_11 b k
  have hc : (tableStep capacity scale 12 (binData 416 12)
      (table capacity upper_11 lower_11) b k : ℝ) ≤
        (table capacity upper_12 lower_12 b k : ℝ) := by exact_mod_cast step_12 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 13 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_13 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 13) ≤
      (table capacity upper_13 lower_13 b k : ℝ)/scale := by
  have hd := inputs_actual 416 13 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_12 lower_12 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 26 upper_12 lower_12
      (by decide) (by decide) bounds_13_false bounds_13_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 13 (by decide) scale
    (by decide) (binData 416 13) hd (table capacity upper_12 lower_12)
    (stagePrimes (binData 416) 12) (positive_stage 12 (by decide)) hn gap_12 b k
  have hc : (tableStep capacity scale 13 (binData 416 13)
      (table capacity upper_12 lower_12) b k : ℝ) ≤
        (table capacity upper_13 lower_13 b k : ℝ) := by exact_mod_cast step_13 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 14 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_14 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 14) ≤
      (table capacity upper_14 lower_14 b k : ℝ)/scale := by
  have hd := inputs_actual 416 14 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_13 lower_13 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 28 upper_13 lower_13
      (by decide) (by decide) bounds_14_false bounds_14_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 14 (by decide) scale
    (by decide) (binData 416 14) hd (table capacity upper_13 lower_13)
    (stagePrimes (binData 416) 13) (positive_stage 13 (by decide)) hn gap_13 b k
  have hc : (tableStep capacity scale 14 (binData 416 14)
      (table capacity upper_13 lower_13) b k : ℝ) ≤
        (table capacity upper_14 lower_14 b k : ℝ) := by exact_mod_cast step_14 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 15 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_15 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 15) ≤
      (table capacity upper_15 lower_15 b k : ℝ)/scale := by
  have hd := inputs_actual 416 15 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_14 lower_14 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 30 upper_14 lower_14
      (by decide) (by decide) bounds_15_false bounds_15_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 15 (by decide) scale
    (by decide) (binData 416 15) hd (table capacity upper_14 lower_14)
    (stagePrimes (binData 416) 14) (positive_stage 14 (by decide)) hn gap_14 b k
  have hc : (tableStep capacity scale 15 (binData 416 15)
      (table capacity upper_14 lower_14) b k : ℝ) ≤
        (table capacity upper_15 lower_15 b k : ℝ) := by exact_mod_cast step_15 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 16 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_16 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 16) ≤
      (table capacity upper_16 lower_16 b k : ℝ)/scale := by
  have hd := inputs_actual 416 16 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_15 lower_15 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 32 upper_15 lower_15
      (by decide) (by decide) bounds_16_false bounds_16_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 16 (by decide) scale
    (by decide) (binData 416 16) hd (table capacity upper_15 lower_15)
    (stagePrimes (binData 416) 15) (positive_stage 15 (by decide)) hn gap_15 b k
  have hc : (tableStep capacity scale 16 (binData 416 16)
      (table capacity upper_15 lower_15) b k : ℝ) ≤
        (table capacity upper_16 lower_16 b k : ℝ) := by exact_mod_cast step_16 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))


end
end Section4Integration.LinearProductionGap
