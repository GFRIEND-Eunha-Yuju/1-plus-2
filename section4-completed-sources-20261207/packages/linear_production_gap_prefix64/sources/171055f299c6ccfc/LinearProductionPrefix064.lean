import Section4Integration.LinearProductionPrefix032
import Section4Integration.LinearProductionStage064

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

/-- Actual gap after 33 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_33 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 33) ≤
      (table capacity upper_33 lower_33 b k : ℝ)/scale := by
  have hd := inputs_actual 416 33 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_32 lower_32 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 68 upper_32 lower_32
      (by decide) (by decide) bounds_33_false bounds_33_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 33 (by decide) scale
    (by decide) (binData 416 33) hd (table capacity upper_32 lower_32)
    (stagePrimes (binData 416) 32) (positive_stage 32 (by decide)) hn gap_32 b k
  have hc : (tableStep capacity scale 33 (binData 416 33)
      (table capacity upper_32 lower_32) b k : ℝ) ≤
        (table capacity upper_33 lower_33 b k : ℝ) := by exact_mod_cast step_33 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 34 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_34 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 34) ≤
      (table capacity upper_34 lower_34 b k : ℝ)/scale := by
  have hd := inputs_actual 416 34 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_33 lower_33 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 71 upper_33 lower_33
      (by decide) (by decide) bounds_34_false bounds_34_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 34 (by decide) scale
    (by decide) (binData 416 34) hd (table capacity upper_33 lower_33)
    (stagePrimes (binData 416) 33) (positive_stage 33 (by decide)) hn gap_33 b k
  have hc : (tableStep capacity scale 34 (binData 416 34)
      (table capacity upper_33 lower_33) b k : ℝ) ≤
        (table capacity upper_34 lower_34 b k : ℝ) := by exact_mod_cast step_34 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 35 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_35 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 35) ≤
      (table capacity upper_35 lower_35 b k : ℝ)/scale := by
  have hd := inputs_actual 416 35 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_34 lower_34 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 73 upper_34 lower_34
      (by decide) (by decide) bounds_35_false bounds_35_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 35 (by decide) scale
    (by decide) (binData 416 35) hd (table capacity upper_34 lower_34)
    (stagePrimes (binData 416) 34) (positive_stage 34 (by decide)) hn gap_34 b k
  have hc : (tableStep capacity scale 35 (binData 416 35)
      (table capacity upper_34 lower_34) b k : ℝ) ≤
        (table capacity upper_35 lower_35 b k : ℝ) := by exact_mod_cast step_35 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 36 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_36 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 36) ≤
      (table capacity upper_36 lower_36 b k : ℝ)/scale := by
  have hd := inputs_actual 416 36 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_35 lower_35 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 75 upper_35 lower_35
      (by decide) (by decide) bounds_36_false bounds_36_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 36 (by decide) scale
    (by decide) (binData 416 36) hd (table capacity upper_35 lower_35)
    (stagePrimes (binData 416) 35) (positive_stage 35 (by decide)) hn gap_35 b k
  have hc : (tableStep capacity scale 36 (binData 416 36)
      (table capacity upper_35 lower_35) b k : ℝ) ≤
        (table capacity upper_36 lower_36 b k : ℝ) := by exact_mod_cast step_36 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 37 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_37 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 37) ≤
      (table capacity upper_37 lower_37 b k : ℝ)/scale := by
  have hd := inputs_actual 416 37 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_36 lower_36 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 77 upper_36 lower_36
      (by decide) (by decide) bounds_37_false bounds_37_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 37 (by decide) scale
    (by decide) (binData 416 37) hd (table capacity upper_36 lower_36)
    (stagePrimes (binData 416) 36) (positive_stage 36 (by decide)) hn gap_36 b k
  have hc : (tableStep capacity scale 37 (binData 416 37)
      (table capacity upper_36 lower_36) b k : ℝ) ≤
        (table capacity upper_37 lower_37 b k : ℝ) := by exact_mod_cast step_37 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 38 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_38 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 38) ≤
      (table capacity upper_38 lower_38 b k : ℝ)/scale := by
  have hd := inputs_actual 416 38 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_37 lower_37 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 79 upper_37 lower_37
      (by decide) (by decide) bounds_38_false bounds_38_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 38 (by decide) scale
    (by decide) (binData 416 38) hd (table capacity upper_37 lower_37)
    (stagePrimes (binData 416) 37) (positive_stage 37 (by decide)) hn gap_37 b k
  have hc : (tableStep capacity scale 38 (binData 416 38)
      (table capacity upper_37 lower_37) b k : ℝ) ≤
        (table capacity upper_38 lower_38 b k : ℝ) := by exact_mod_cast step_38 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 39 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_39 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 39) ≤
      (table capacity upper_39 lower_39 b k : ℝ)/scale := by
  have hd := inputs_actual 416 39 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_38 lower_38 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 81 upper_38 lower_38
      (by decide) (by decide) bounds_39_false bounds_39_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 39 (by decide) scale
    (by decide) (binData 416 39) hd (table capacity upper_38 lower_38)
    (stagePrimes (binData 416) 38) (positive_stage 38 (by decide)) hn gap_38 b k
  have hc : (tableStep capacity scale 39 (binData 416 39)
      (table capacity upper_38 lower_38) b k : ℝ) ≤
        (table capacity upper_39 lower_39 b k : ℝ) := by exact_mod_cast step_39 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 40 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_40 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 40) ≤
      (table capacity upper_40 lower_40 b k : ℝ)/scale := by
  have hd := inputs_actual 416 40 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_39 lower_39 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 83 upper_39 lower_39
      (by decide) (by decide) bounds_40_false bounds_40_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 40 (by decide) scale
    (by decide) (binData 416 40) hd (table capacity upper_39 lower_39)
    (stagePrimes (binData 416) 39) (positive_stage 39 (by decide)) hn gap_39 b k
  have hc : (tableStep capacity scale 40 (binData 416 40)
      (table capacity upper_39 lower_39) b k : ℝ) ≤
        (table capacity upper_40 lower_40 b k : ℝ) := by exact_mod_cast step_40 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 41 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_41 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 41) ≤
      (table capacity upper_41 lower_41 b k : ℝ)/scale := by
  have hd := inputs_actual 416 41 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_40 lower_40 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 85 upper_40 lower_40
      (by decide) (by decide) bounds_41_false bounds_41_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 41 (by decide) scale
    (by decide) (binData 416 41) hd (table capacity upper_40 lower_40)
    (stagePrimes (binData 416) 40) (positive_stage 40 (by decide)) hn gap_40 b k
  have hc : (tableStep capacity scale 41 (binData 416 41)
      (table capacity upper_40 lower_40) b k : ℝ) ≤
        (table capacity upper_41 lower_41 b k : ℝ) := by exact_mod_cast step_41 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 42 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_42 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 42) ≤
      (table capacity upper_42 lower_42 b k : ℝ)/scale := by
  have hd := inputs_actual 416 42 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_41 lower_41 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 88 upper_41 lower_41
      (by decide) (by decide) bounds_42_false bounds_42_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 42 (by decide) scale
    (by decide) (binData 416 42) hd (table capacity upper_41 lower_41)
    (stagePrimes (binData 416) 41) (positive_stage 41 (by decide)) hn gap_41 b k
  have hc : (tableStep capacity scale 42 (binData 416 42)
      (table capacity upper_41 lower_41) b k : ℝ) ≤
        (table capacity upper_42 lower_42 b k : ℝ) := by exact_mod_cast step_42 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 43 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_43 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 43) ≤
      (table capacity upper_43 lower_43 b k : ℝ)/scale := by
  have hd := inputs_actual 416 43 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_42 lower_42 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 90 upper_42 lower_42
      (by decide) (by decide) bounds_43_false bounds_43_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 43 (by decide) scale
    (by decide) (binData 416 43) hd (table capacity upper_42 lower_42)
    (stagePrimes (binData 416) 42) (positive_stage 42 (by decide)) hn gap_42 b k
  have hc : (tableStep capacity scale 43 (binData 416 43)
      (table capacity upper_42 lower_42) b k : ℝ) ≤
        (table capacity upper_43 lower_43 b k : ℝ) := by exact_mod_cast step_43 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 44 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_44 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 44) ≤
      (table capacity upper_44 lower_44 b k : ℝ)/scale := by
  have hd := inputs_actual 416 44 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_43 lower_43 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 92 upper_43 lower_43
      (by decide) (by decide) bounds_44_false bounds_44_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 44 (by decide) scale
    (by decide) (binData 416 44) hd (table capacity upper_43 lower_43)
    (stagePrimes (binData 416) 43) (positive_stage 43 (by decide)) hn gap_43 b k
  have hc : (tableStep capacity scale 44 (binData 416 44)
      (table capacity upper_43 lower_43) b k : ℝ) ≤
        (table capacity upper_44 lower_44 b k : ℝ) := by exact_mod_cast step_44 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 45 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_45 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 45) ≤
      (table capacity upper_45 lower_45 b k : ℝ)/scale := by
  have hd := inputs_actual 416 45 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_44 lower_44 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 94 upper_44 lower_44
      (by decide) (by decide) bounds_45_false bounds_45_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 45 (by decide) scale
    (by decide) (binData 416 45) hd (table capacity upper_44 lower_44)
    (stagePrimes (binData 416) 44) (positive_stage 44 (by decide)) hn gap_44 b k
  have hc : (tableStep capacity scale 45 (binData 416 45)
      (table capacity upper_44 lower_44) b k : ℝ) ≤
        (table capacity upper_45 lower_45 b k : ℝ) := by exact_mod_cast step_45 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 46 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_46 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 46) ≤
      (table capacity upper_46 lower_46 b k : ℝ)/scale := by
  have hd := inputs_actual 416 46 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_45 lower_45 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 96 upper_45 lower_45
      (by decide) (by decide) bounds_46_false bounds_46_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 46 (by decide) scale
    (by decide) (binData 416 46) hd (table capacity upper_45 lower_45)
    (stagePrimes (binData 416) 45) (positive_stage 45 (by decide)) hn gap_45 b k
  have hc : (tableStep capacity scale 46 (binData 416 46)
      (table capacity upper_45 lower_45) b k : ℝ) ≤
        (table capacity upper_46 lower_46 b k : ℝ) := by exact_mod_cast step_46 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 47 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_47 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 47) ≤
      (table capacity upper_47 lower_47 b k : ℝ)/scale := by
  have hd := inputs_actual 416 47 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_46 lower_46 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 98 upper_46 lower_46
      (by decide) (by decide) bounds_47_false bounds_47_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 47 (by decide) scale
    (by decide) (binData 416 47) hd (table capacity upper_46 lower_46)
    (stagePrimes (binData 416) 46) (positive_stage 46 (by decide)) hn gap_46 b k
  have hc : (tableStep capacity scale 47 (binData 416 47)
      (table capacity upper_46 lower_46) b k : ℝ) ≤
        (table capacity upper_47 lower_47 b k : ℝ) := by exact_mod_cast step_47 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 48 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_48 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 48) ≤
      (table capacity upper_48 lower_48 b k : ℝ)/scale := by
  have hd := inputs_actual 416 48 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_47 lower_47 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 100 upper_47 lower_47
      (by decide) (by decide) bounds_48_false bounds_48_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 48 (by decide) scale
    (by decide) (binData 416 48) hd (table capacity upper_47 lower_47)
    (stagePrimes (binData 416) 47) (positive_stage 47 (by decide)) hn gap_47 b k
  have hc : (tableStep capacity scale 48 (binData 416 48)
      (table capacity upper_47 lower_47) b k : ℝ) ≤
        (table capacity upper_48 lower_48 b k : ℝ) := by exact_mod_cast step_48 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 49 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_49 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 49) ≤
      (table capacity upper_49 lower_49 b k : ℝ)/scale := by
  have hd := inputs_actual 416 49 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_48 lower_48 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 102 upper_48 lower_48
      (by decide) (by decide) bounds_49_false bounds_49_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 49 (by decide) scale
    (by decide) (binData 416 49) hd (table capacity upper_48 lower_48)
    (stagePrimes (binData 416) 48) (positive_stage 48 (by decide)) hn gap_48 b k
  have hc : (tableStep capacity scale 49 (binData 416 49)
      (table capacity upper_48 lower_48) b k : ℝ) ≤
        (table capacity upper_49 lower_49 b k : ℝ) := by exact_mod_cast step_49 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 50 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_50 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 50) ≤
      (table capacity upper_50 lower_50 b k : ℝ)/scale := by
  have hd := inputs_actual 416 50 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_49 lower_49 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 105 upper_49 lower_49
      (by decide) (by decide) bounds_50_false bounds_50_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 50 (by decide) scale
    (by decide) (binData 416 50) hd (table capacity upper_49 lower_49)
    (stagePrimes (binData 416) 49) (positive_stage 49 (by decide)) hn gap_49 b k
  have hc : (tableStep capacity scale 50 (binData 416 50)
      (table capacity upper_49 lower_49) b k : ℝ) ≤
        (table capacity upper_50 lower_50 b k : ℝ) := by exact_mod_cast step_50 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 51 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_51 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 51) ≤
      (table capacity upper_51 lower_51 b k : ℝ)/scale := by
  have hd := inputs_actual 416 51 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_50 lower_50 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 107 upper_50 lower_50
      (by decide) (by decide) bounds_51_false bounds_51_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 51 (by decide) scale
    (by decide) (binData 416 51) hd (table capacity upper_50 lower_50)
    (stagePrimes (binData 416) 50) (positive_stage 50 (by decide)) hn gap_50 b k
  have hc : (tableStep capacity scale 51 (binData 416 51)
      (table capacity upper_50 lower_50) b k : ℝ) ≤
        (table capacity upper_51 lower_51 b k : ℝ) := by exact_mod_cast step_51 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 52 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_52 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 52) ≤
      (table capacity upper_52 lower_52 b k : ℝ)/scale := by
  have hd := inputs_actual 416 52 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_51 lower_51 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 109 upper_51 lower_51
      (by decide) (by decide) bounds_52_false bounds_52_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 52 (by decide) scale
    (by decide) (binData 416 52) hd (table capacity upper_51 lower_51)
    (stagePrimes (binData 416) 51) (positive_stage 51 (by decide)) hn gap_51 b k
  have hc : (tableStep capacity scale 52 (binData 416 52)
      (table capacity upper_51 lower_51) b k : ℝ) ≤
        (table capacity upper_52 lower_52 b k : ℝ) := by exact_mod_cast step_52 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 53 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_53 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 53) ≤
      (table capacity upper_53 lower_53 b k : ℝ)/scale := by
  have hd := inputs_actual 416 53 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_52 lower_52 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 111 upper_52 lower_52
      (by decide) (by decide) bounds_53_false bounds_53_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 53 (by decide) scale
    (by decide) (binData 416 53) hd (table capacity upper_52 lower_52)
    (stagePrimes (binData 416) 52) (positive_stage 52 (by decide)) hn gap_52 b k
  have hc : (tableStep capacity scale 53 (binData 416 53)
      (table capacity upper_52 lower_52) b k : ℝ) ≤
        (table capacity upper_53 lower_53 b k : ℝ) := by exact_mod_cast step_53 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 54 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_54 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 54) ≤
      (table capacity upper_54 lower_54 b k : ℝ)/scale := by
  have hd := inputs_actual 416 54 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_53 lower_53 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 113 upper_53 lower_53
      (by decide) (by decide) bounds_54_false bounds_54_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 54 (by decide) scale
    (by decide) (binData 416 54) hd (table capacity upper_53 lower_53)
    (stagePrimes (binData 416) 53) (positive_stage 53 (by decide)) hn gap_53 b k
  have hc : (tableStep capacity scale 54 (binData 416 54)
      (table capacity upper_53 lower_53) b k : ℝ) ≤
        (table capacity upper_54 lower_54 b k : ℝ) := by exact_mod_cast step_54 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 55 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_55 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 55) ≤
      (table capacity upper_55 lower_55 b k : ℝ)/scale := by
  have hd := inputs_actual 416 55 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_54 lower_54 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 115 upper_54 lower_54
      (by decide) (by decide) bounds_55_false bounds_55_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 55 (by decide) scale
    (by decide) (binData 416 55) hd (table capacity upper_54 lower_54)
    (stagePrimes (binData 416) 54) (positive_stage 54 (by decide)) hn gap_54 b k
  have hc : (tableStep capacity scale 55 (binData 416 55)
      (table capacity upper_54 lower_54) b k : ℝ) ≤
        (table capacity upper_55 lower_55 b k : ℝ) := by exact_mod_cast step_55 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 56 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_56 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 56) ≤
      (table capacity upper_56 lower_56 b k : ℝ)/scale := by
  have hd := inputs_actual 416 56 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_55 lower_55 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 117 upper_55 lower_55
      (by decide) (by decide) bounds_56_false bounds_56_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 56 (by decide) scale
    (by decide) (binData 416 56) hd (table capacity upper_55 lower_55)
    (stagePrimes (binData 416) 55) (positive_stage 55 (by decide)) hn gap_55 b k
  have hc : (tableStep capacity scale 56 (binData 416 56)
      (table capacity upper_55 lower_55) b k : ℝ) ≤
        (table capacity upper_56 lower_56 b k : ℝ) := by exact_mod_cast step_56 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 57 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_57 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 57) ≤
      (table capacity upper_57 lower_57 b k : ℝ)/scale := by
  have hd := inputs_actual 416 57 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_56 lower_56 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 119 upper_56 lower_56
      (by decide) (by decide) bounds_57_false bounds_57_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 57 (by decide) scale
    (by decide) (binData 416 57) hd (table capacity upper_56 lower_56)
    (stagePrimes (binData 416) 56) (positive_stage 56 (by decide)) hn gap_56 b k
  have hc : (tableStep capacity scale 57 (binData 416 57)
      (table capacity upper_56 lower_56) b k : ℝ) ≤
        (table capacity upper_57 lower_57 b k : ℝ) := by exact_mod_cast step_57 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 58 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_58 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 58) ≤
      (table capacity upper_58 lower_58 b k : ℝ)/scale := by
  have hd := inputs_actual 416 58 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_57 lower_57 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 122 upper_57 lower_57
      (by decide) (by decide) bounds_58_false bounds_58_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 58 (by decide) scale
    (by decide) (binData 416 58) hd (table capacity upper_57 lower_57)
    (stagePrimes (binData 416) 57) (positive_stage 57 (by decide)) hn gap_57 b k
  have hc : (tableStep capacity scale 58 (binData 416 58)
      (table capacity upper_57 lower_57) b k : ℝ) ≤
        (table capacity upper_58 lower_58 b k : ℝ) := by exact_mod_cast step_58 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 59 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_59 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 59) ≤
      (table capacity upper_59 lower_59 b k : ℝ)/scale := by
  have hd := inputs_actual 416 59 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_58 lower_58 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 124 upper_58 lower_58
      (by decide) (by decide) bounds_59_false bounds_59_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 59 (by decide) scale
    (by decide) (binData 416 59) hd (table capacity upper_58 lower_58)
    (stagePrimes (binData 416) 58) (positive_stage 58 (by decide)) hn gap_58 b k
  have hc : (tableStep capacity scale 59 (binData 416 59)
      (table capacity upper_58 lower_58) b k : ℝ) ≤
        (table capacity upper_59 lower_59 b k : ℝ) := by exact_mod_cast step_59 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 60 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_60 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 60) ≤
      (table capacity upper_60 lower_60 b k : ℝ)/scale := by
  have hd := inputs_actual 416 60 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_59 lower_59 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 126 upper_59 lower_59
      (by decide) (by decide) bounds_60_false bounds_60_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 60 (by decide) scale
    (by decide) (binData 416 60) hd (table capacity upper_59 lower_59)
    (stagePrimes (binData 416) 59) (positive_stage 59 (by decide)) hn gap_59 b k
  have hc : (tableStep capacity scale 60 (binData 416 60)
      (table capacity upper_59 lower_59) b k : ℝ) ≤
        (table capacity upper_60 lower_60 b k : ℝ) := by exact_mod_cast step_60 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 61 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_61 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 61) ≤
      (table capacity upper_61 lower_61 b k : ℝ)/scale := by
  have hd := inputs_actual 416 61 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_60 lower_60 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 128 upper_60 lower_60
      (by decide) (by decide) bounds_61_false bounds_61_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 61 (by decide) scale
    (by decide) (binData 416 61) hd (table capacity upper_60 lower_60)
    (stagePrimes (binData 416) 60) (positive_stage 60 (by decide)) hn gap_60 b k
  have hc : (tableStep capacity scale 61 (binData 416 61)
      (table capacity upper_60 lower_60) b k : ℝ) ≤
        (table capacity upper_61 lower_61 b k : ℝ) := by exact_mod_cast step_61 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 62 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_62 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 62) ≤
      (table capacity upper_62 lower_62 b k : ℝ)/scale := by
  have hd := inputs_actual 416 62 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_61 lower_61 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 130 upper_61 lower_61
      (by decide) (by decide) bounds_62_false bounds_62_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 62 (by decide) scale
    (by decide) (binData 416 62) hd (table capacity upper_61 lower_61)
    (stagePrimes (binData 416) 61) (positive_stage 61 (by decide)) hn gap_61 b k
  have hc : (tableStep capacity scale 62 (binData 416 62)
      (table capacity upper_61 lower_61) b k : ℝ) ≤
        (table capacity upper_62 lower_62 b k : ℝ) := by exact_mod_cast step_62 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 63 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_63 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 63) ≤
      (table capacity upper_63 lower_63 b k : ℝ)/scale := by
  have hd := inputs_actual 416 63 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_62 lower_62 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 132 upper_62 lower_62
      (by decide) (by decide) bounds_63_false bounds_63_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 63 (by decide) scale
    (by decide) (binData 416 63) hd (table capacity upper_62 lower_62)
    (stagePrimes (binData 416) 62) (positive_stage 62 (by decide)) hn gap_62 b k
  have hc : (tableStep capacity scale 63 (binData 416 63)
      (table capacity upper_62 lower_62) b k : ℝ) ≤
        (table capacity upper_63 lower_63 b k : ℝ) := by exact_mod_cast step_63 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 64 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_64 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 64) ≤
      (table capacity upper_64 lower_64 b k : ℝ)/scale := by
  have hd := inputs_actual 416 64 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_63 lower_63 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 134 upper_63 lower_63
      (by decide) (by decide) bounds_64_false bounds_64_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 64 (by decide) scale
    (by decide) (binData 416 64) hd (table capacity upper_63 lower_63)
    (stagePrimes (binData 416) 63) (positive_stage 63 (by decide)) hn gap_63 b k
  have hc : (tableStep capacity scale 64 (binData 416 64)
      (table capacity upper_63 lower_63) b k : ℝ) ≤
        (table capacity upper_64 lower_64 b k : ℝ) := by exact_mod_cast step_64 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Exact value of the accepted integer prefix row at original cell2014 capacity. -/
theorem row_64_false_2173 :
    table capacity upper_64 lower_64 false ⟨2173, by decide⟩ = 2343660 := by
  decide +kernel

/-- Literal actual-gap consequence, not an endpoint416 or original-cell claim. -/
theorem gap_64_false_2173 :
    normalizedGap (logCost 1) primeDensity false 2173 (stagePrimes (binData 416) 64) ≤
      (2343660 : ℝ) / 1000000000000 := by
  have h := gap_64 false ⟨2173, by decide⟩
  rw [row_64_false_2173] at h
  exact h

/-- Exact value of the accepted integer prefix row at original cell2014 capacity. -/
theorem row_64_true_2173 :
    table capacity upper_64 lower_64 true ⟨2173, by decide⟩ = 2343660 := by
  decide +kernel

/-- Literal actual-gap consequence, not an endpoint416 or original-cell claim. -/
theorem gap_64_true_2173 :
    normalizedGap (logCost 1) primeDensity true 2173 (stagePrimes (binData 416) 64) ≤
      (2343660 : ℝ) / 1000000000000 := by
  have h := gap_64 true ⟨2173, by decide⟩
  rw [row_64_true_2173] at h
  exact h


end
end Section4Integration.LinearProductionGap
