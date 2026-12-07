import Section4Integration.LinearProductionPrefix064
import Section4Integration.LinearProductionStage096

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

/-- Actual gap after 65 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_65 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 65) ≤
      (table capacity upper_65 lower_65 b k : ℝ)/scale := by
  have hd := inputs_actual 416 65 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_64 lower_64 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 136 upper_64 lower_64
      (by decide) (by decide) bounds_65_false bounds_65_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 65 (by decide) scale
    (by decide) (binData 416 65) hd (table capacity upper_64 lower_64)
    (stagePrimes (binData 416) 64) (positive_stage 64 (by decide)) hn gap_64 b k
  have hc : (tableStep capacity scale 65 (binData 416 65)
      (table capacity upper_64 lower_64) b k : ℝ) ≤
        (table capacity upper_65 lower_65 b k : ℝ) := by exact_mod_cast step_65 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 66 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_66 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 66) ≤
      (table capacity upper_66 lower_66 b k : ℝ)/scale := by
  have hd := inputs_actual 416 66 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_65 lower_65 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 139 upper_65 lower_65
      (by decide) (by decide) bounds_66_false bounds_66_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 66 (by decide) scale
    (by decide) (binData 416 66) hd (table capacity upper_65 lower_65)
    (stagePrimes (binData 416) 65) (positive_stage 65 (by decide)) hn gap_65 b k
  have hc : (tableStep capacity scale 66 (binData 416 66)
      (table capacity upper_65 lower_65) b k : ℝ) ≤
        (table capacity upper_66 lower_66 b k : ℝ) := by exact_mod_cast step_66 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 67 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_67 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 67) ≤
      (table capacity upper_67 lower_67 b k : ℝ)/scale := by
  have hd := inputs_actual 416 67 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_66 lower_66 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 141 upper_66 lower_66
      (by decide) (by decide) bounds_67_false bounds_67_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 67 (by decide) scale
    (by decide) (binData 416 67) hd (table capacity upper_66 lower_66)
    (stagePrimes (binData 416) 66) (positive_stage 66 (by decide)) hn gap_66 b k
  have hc : (tableStep capacity scale 67 (binData 416 67)
      (table capacity upper_66 lower_66) b k : ℝ) ≤
        (table capacity upper_67 lower_67 b k : ℝ) := by exact_mod_cast step_67 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 68 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_68 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 68) ≤
      (table capacity upper_68 lower_68 b k : ℝ)/scale := by
  have hd := inputs_actual 416 68 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_67 lower_67 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 143 upper_67 lower_67
      (by decide) (by decide) bounds_68_false bounds_68_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 68 (by decide) scale
    (by decide) (binData 416 68) hd (table capacity upper_67 lower_67)
    (stagePrimes (binData 416) 67) (positive_stage 67 (by decide)) hn gap_67 b k
  have hc : (tableStep capacity scale 68 (binData 416 68)
      (table capacity upper_67 lower_67) b k : ℝ) ≤
        (table capacity upper_68 lower_68 b k : ℝ) := by exact_mod_cast step_68 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 69 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_69 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 69) ≤
      (table capacity upper_69 lower_69 b k : ℝ)/scale := by
  have hd := inputs_actual 416 69 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_68 lower_68 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 145 upper_68 lower_68
      (by decide) (by decide) bounds_69_false bounds_69_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 69 (by decide) scale
    (by decide) (binData 416 69) hd (table capacity upper_68 lower_68)
    (stagePrimes (binData 416) 68) (positive_stage 68 (by decide)) hn gap_68 b k
  have hc : (tableStep capacity scale 69 (binData 416 69)
      (table capacity upper_68 lower_68) b k : ℝ) ≤
        (table capacity upper_69 lower_69 b k : ℝ) := by exact_mod_cast step_69 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 70 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_70 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 70) ≤
      (table capacity upper_70 lower_70 b k : ℝ)/scale := by
  have hd := inputs_actual 416 70 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_69 lower_69 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 147 upper_69 lower_69
      (by decide) (by decide) bounds_70_false bounds_70_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 70 (by decide) scale
    (by decide) (binData 416 70) hd (table capacity upper_69 lower_69)
    (stagePrimes (binData 416) 69) (positive_stage 69 (by decide)) hn gap_69 b k
  have hc : (tableStep capacity scale 70 (binData 416 70)
      (table capacity upper_69 lower_69) b k : ℝ) ≤
        (table capacity upper_70 lower_70 b k : ℝ) := by exact_mod_cast step_70 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 71 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_71 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 71) ≤
      (table capacity upper_71 lower_71 b k : ℝ)/scale := by
  have hd := inputs_actual 416 71 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_70 lower_70 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 149 upper_70 lower_70
      (by decide) (by decide) bounds_71_false bounds_71_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 71 (by decide) scale
    (by decide) (binData 416 71) hd (table capacity upper_70 lower_70)
    (stagePrimes (binData 416) 70) (positive_stage 70 (by decide)) hn gap_70 b k
  have hc : (tableStep capacity scale 71 (binData 416 71)
      (table capacity upper_70 lower_70) b k : ℝ) ≤
        (table capacity upper_71 lower_71 b k : ℝ) := by exact_mod_cast step_71 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 72 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_72 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 72) ≤
      (table capacity upper_72 lower_72 b k : ℝ)/scale := by
  have hd := inputs_actual 416 72 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_71 lower_71 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 151 upper_71 lower_71
      (by decide) (by decide) bounds_72_false bounds_72_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 72 (by decide) scale
    (by decide) (binData 416 72) hd (table capacity upper_71 lower_71)
    (stagePrimes (binData 416) 71) (positive_stage 71 (by decide)) hn gap_71 b k
  have hc : (tableStep capacity scale 72 (binData 416 72)
      (table capacity upper_71 lower_71) b k : ℝ) ≤
        (table capacity upper_72 lower_72 b k : ℝ) := by exact_mod_cast step_72 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 73 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_73 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 73) ≤
      (table capacity upper_73 lower_73 b k : ℝ)/scale := by
  have hd := inputs_actual 416 73 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_72 lower_72 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 153 upper_72 lower_72
      (by decide) (by decide) bounds_73_false bounds_73_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 73 (by decide) scale
    (by decide) (binData 416 73) hd (table capacity upper_72 lower_72)
    (stagePrimes (binData 416) 72) (positive_stage 72 (by decide)) hn gap_72 b k
  have hc : (tableStep capacity scale 73 (binData 416 73)
      (table capacity upper_72 lower_72) b k : ℝ) ≤
        (table capacity upper_73 lower_73 b k : ℝ) := by exact_mod_cast step_73 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 74 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_74 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 74) ≤
      (table capacity upper_74 lower_74 b k : ℝ)/scale := by
  have hd := inputs_actual 416 74 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_73 lower_73 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 156 upper_73 lower_73
      (by decide) (by decide) bounds_74_false bounds_74_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 74 (by decide) scale
    (by decide) (binData 416 74) hd (table capacity upper_73 lower_73)
    (stagePrimes (binData 416) 73) (positive_stage 73 (by decide)) hn gap_73 b k
  have hc : (tableStep capacity scale 74 (binData 416 74)
      (table capacity upper_73 lower_73) b k : ℝ) ≤
        (table capacity upper_74 lower_74 b k : ℝ) := by exact_mod_cast step_74 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 75 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_75 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 75) ≤
      (table capacity upper_75 lower_75 b k : ℝ)/scale := by
  have hd := inputs_actual 416 75 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_74 lower_74 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 158 upper_74 lower_74
      (by decide) (by decide) bounds_75_false bounds_75_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 75 (by decide) scale
    (by decide) (binData 416 75) hd (table capacity upper_74 lower_74)
    (stagePrimes (binData 416) 74) (positive_stage 74 (by decide)) hn gap_74 b k
  have hc : (tableStep capacity scale 75 (binData 416 75)
      (table capacity upper_74 lower_74) b k : ℝ) ≤
        (table capacity upper_75 lower_75 b k : ℝ) := by exact_mod_cast step_75 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 76 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_76 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 76) ≤
      (table capacity upper_76 lower_76 b k : ℝ)/scale := by
  have hd := inputs_actual 416 76 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_75 lower_75 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 160 upper_75 lower_75
      (by decide) (by decide) bounds_76_false bounds_76_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 76 (by decide) scale
    (by decide) (binData 416 76) hd (table capacity upper_75 lower_75)
    (stagePrimes (binData 416) 75) (positive_stage 75 (by decide)) hn gap_75 b k
  have hc : (tableStep capacity scale 76 (binData 416 76)
      (table capacity upper_75 lower_75) b k : ℝ) ≤
        (table capacity upper_76 lower_76 b k : ℝ) := by exact_mod_cast step_76 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 77 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_77 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 77) ≤
      (table capacity upper_77 lower_77 b k : ℝ)/scale := by
  have hd := inputs_actual 416 77 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_76 lower_76 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 162 upper_76 lower_76
      (by decide) (by decide) bounds_77_false bounds_77_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 77 (by decide) scale
    (by decide) (binData 416 77) hd (table capacity upper_76 lower_76)
    (stagePrimes (binData 416) 76) (positive_stage 76 (by decide)) hn gap_76 b k
  have hc : (tableStep capacity scale 77 (binData 416 77)
      (table capacity upper_76 lower_76) b k : ℝ) ≤
        (table capacity upper_77 lower_77 b k : ℝ) := by exact_mod_cast step_77 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 78 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_78 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 78) ≤
      (table capacity upper_78 lower_78 b k : ℝ)/scale := by
  have hd := inputs_actual 416 78 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_77 lower_77 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 164 upper_77 lower_77
      (by decide) (by decide) bounds_78_false bounds_78_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 78 (by decide) scale
    (by decide) (binData 416 78) hd (table capacity upper_77 lower_77)
    (stagePrimes (binData 416) 77) (positive_stage 77 (by decide)) hn gap_77 b k
  have hc : (tableStep capacity scale 78 (binData 416 78)
      (table capacity upper_77 lower_77) b k : ℝ) ≤
        (table capacity upper_78 lower_78 b k : ℝ) := by exact_mod_cast step_78 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 79 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_79 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 79) ≤
      (table capacity upper_79 lower_79 b k : ℝ)/scale := by
  have hd := inputs_actual 416 79 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_78 lower_78 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 166 upper_78 lower_78
      (by decide) (by decide) bounds_79_false bounds_79_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 79 (by decide) scale
    (by decide) (binData 416 79) hd (table capacity upper_78 lower_78)
    (stagePrimes (binData 416) 78) (positive_stage 78 (by decide)) hn gap_78 b k
  have hc : (tableStep capacity scale 79 (binData 416 79)
      (table capacity upper_78 lower_78) b k : ℝ) ≤
        (table capacity upper_79 lower_79 b k : ℝ) := by exact_mod_cast step_79 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 80 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_80 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 80) ≤
      (table capacity upper_80 lower_80 b k : ℝ)/scale := by
  have hd := inputs_actual 416 80 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_79 lower_79 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 168 upper_79 lower_79
      (by decide) (by decide) bounds_80_false bounds_80_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 80 (by decide) scale
    (by decide) (binData 416 80) hd (table capacity upper_79 lower_79)
    (stagePrimes (binData 416) 79) (positive_stage 79 (by decide)) hn gap_79 b k
  have hc : (tableStep capacity scale 80 (binData 416 80)
      (table capacity upper_79 lower_79) b k : ℝ) ≤
        (table capacity upper_80 lower_80 b k : ℝ) := by exact_mod_cast step_80 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 81 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_81 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 81) ≤
      (table capacity upper_81 lower_81 b k : ℝ)/scale := by
  have hd := inputs_actual 416 81 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_80 lower_80 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 170 upper_80 lower_80
      (by decide) (by decide) bounds_81_false bounds_81_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 81 (by decide) scale
    (by decide) (binData 416 81) hd (table capacity upper_80 lower_80)
    (stagePrimes (binData 416) 80) (positive_stage 80 (by decide)) hn gap_80 b k
  have hc : (tableStep capacity scale 81 (binData 416 81)
      (table capacity upper_80 lower_80) b k : ℝ) ≤
        (table capacity upper_81 lower_81 b k : ℝ) := by exact_mod_cast step_81 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 82 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_82 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 82) ≤
      (table capacity upper_82 lower_82 b k : ℝ)/scale := by
  have hd := inputs_actual 416 82 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_81 lower_81 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 173 upper_81 lower_81
      (by decide) (by decide) bounds_82_false bounds_82_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 82 (by decide) scale
    (by decide) (binData 416 82) hd (table capacity upper_81 lower_81)
    (stagePrimes (binData 416) 81) (positive_stage 81 (by decide)) hn gap_81 b k
  have hc : (tableStep capacity scale 82 (binData 416 82)
      (table capacity upper_81 lower_81) b k : ℝ) ≤
        (table capacity upper_82 lower_82 b k : ℝ) := by exact_mod_cast step_82 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 83 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_83 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 83) ≤
      (table capacity upper_83 lower_83 b k : ℝ)/scale := by
  have hd := inputs_actual 416 83 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_82 lower_82 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 175 upper_82 lower_82
      (by decide) (by decide) bounds_83_false bounds_83_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 83 (by decide) scale
    (by decide) (binData 416 83) hd (table capacity upper_82 lower_82)
    (stagePrimes (binData 416) 82) (positive_stage 82 (by decide)) hn gap_82 b k
  have hc : (tableStep capacity scale 83 (binData 416 83)
      (table capacity upper_82 lower_82) b k : ℝ) ≤
        (table capacity upper_83 lower_83 b k : ℝ) := by exact_mod_cast step_83 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 84 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_84 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 84) ≤
      (table capacity upper_84 lower_84 b k : ℝ)/scale := by
  have hd := inputs_actual 416 84 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_83 lower_83 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 177 upper_83 lower_83
      (by decide) (by decide) bounds_84_false bounds_84_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 84 (by decide) scale
    (by decide) (binData 416 84) hd (table capacity upper_83 lower_83)
    (stagePrimes (binData 416) 83) (positive_stage 83 (by decide)) hn gap_83 b k
  have hc : (tableStep capacity scale 84 (binData 416 84)
      (table capacity upper_83 lower_83) b k : ℝ) ≤
        (table capacity upper_84 lower_84 b k : ℝ) := by exact_mod_cast step_84 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 85 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_85 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 85) ≤
      (table capacity upper_85 lower_85 b k : ℝ)/scale := by
  have hd := inputs_actual 416 85 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_84 lower_84 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 179 upper_84 lower_84
      (by decide) (by decide) bounds_85_false bounds_85_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 85 (by decide) scale
    (by decide) (binData 416 85) hd (table capacity upper_84 lower_84)
    (stagePrimes (binData 416) 84) (positive_stage 84 (by decide)) hn gap_84 b k
  have hc : (tableStep capacity scale 85 (binData 416 85)
      (table capacity upper_84 lower_84) b k : ℝ) ≤
        (table capacity upper_85 lower_85 b k : ℝ) := by exact_mod_cast step_85 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 86 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_86 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 86) ≤
      (table capacity upper_86 lower_86 b k : ℝ)/scale := by
  have hd := inputs_actual 416 86 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_85 lower_85 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 181 upper_85 lower_85
      (by decide) (by decide) bounds_86_false bounds_86_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 86 (by decide) scale
    (by decide) (binData 416 86) hd (table capacity upper_85 lower_85)
    (stagePrimes (binData 416) 85) (positive_stage 85 (by decide)) hn gap_85 b k
  have hc : (tableStep capacity scale 86 (binData 416 86)
      (table capacity upper_85 lower_85) b k : ℝ) ≤
        (table capacity upper_86 lower_86 b k : ℝ) := by exact_mod_cast step_86 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 87 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_87 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 87) ≤
      (table capacity upper_87 lower_87 b k : ℝ)/scale := by
  have hd := inputs_actual 416 87 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_86 lower_86 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 183 upper_86 lower_86
      (by decide) (by decide) bounds_87_false bounds_87_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 87 (by decide) scale
    (by decide) (binData 416 87) hd (table capacity upper_86 lower_86)
    (stagePrimes (binData 416) 86) (positive_stage 86 (by decide)) hn gap_86 b k
  have hc : (tableStep capacity scale 87 (binData 416 87)
      (table capacity upper_86 lower_86) b k : ℝ) ≤
        (table capacity upper_87 lower_87 b k : ℝ) := by exact_mod_cast step_87 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 88 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_88 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 88) ≤
      (table capacity upper_88 lower_88 b k : ℝ)/scale := by
  have hd := inputs_actual 416 88 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_87 lower_87 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 185 upper_87 lower_87
      (by decide) (by decide) bounds_88_false bounds_88_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 88 (by decide) scale
    (by decide) (binData 416 88) hd (table capacity upper_87 lower_87)
    (stagePrimes (binData 416) 87) (positive_stage 87 (by decide)) hn gap_87 b k
  have hc : (tableStep capacity scale 88 (binData 416 88)
      (table capacity upper_87 lower_87) b k : ℝ) ≤
        (table capacity upper_88 lower_88 b k : ℝ) := by exact_mod_cast step_88 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 89 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_89 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 89) ≤
      (table capacity upper_89 lower_89 b k : ℝ)/scale := by
  have hd := inputs_actual 416 89 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_88 lower_88 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 187 upper_88 lower_88
      (by decide) (by decide) bounds_89_false bounds_89_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 89 (by decide) scale
    (by decide) (binData 416 89) hd (table capacity upper_88 lower_88)
    (stagePrimes (binData 416) 88) (positive_stage 88 (by decide)) hn gap_88 b k
  have hc : (tableStep capacity scale 89 (binData 416 89)
      (table capacity upper_88 lower_88) b k : ℝ) ≤
        (table capacity upper_89 lower_89 b k : ℝ) := by exact_mod_cast step_89 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 90 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_90 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 90) ≤
      (table capacity upper_90 lower_90 b k : ℝ)/scale := by
  have hd := inputs_actual 416 90 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_89 lower_89 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 190 upper_89 lower_89
      (by decide) (by decide) bounds_90_false bounds_90_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 90 (by decide) scale
    (by decide) (binData 416 90) hd (table capacity upper_89 lower_89)
    (stagePrimes (binData 416) 89) (positive_stage 89 (by decide)) hn gap_89 b k
  have hc : (tableStep capacity scale 90 (binData 416 90)
      (table capacity upper_89 lower_89) b k : ℝ) ≤
        (table capacity upper_90 lower_90 b k : ℝ) := by exact_mod_cast step_90 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 91 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_91 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 91) ≤
      (table capacity upper_91 lower_91 b k : ℝ)/scale := by
  have hd := inputs_actual 416 91 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_90 lower_90 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 192 upper_90 lower_90
      (by decide) (by decide) bounds_91_false bounds_91_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 91 (by decide) scale
    (by decide) (binData 416 91) hd (table capacity upper_90 lower_90)
    (stagePrimes (binData 416) 90) (positive_stage 90 (by decide)) hn gap_90 b k
  have hc : (tableStep capacity scale 91 (binData 416 91)
      (table capacity upper_90 lower_90) b k : ℝ) ≤
        (table capacity upper_91 lower_91 b k : ℝ) := by exact_mod_cast step_91 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 92 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_92 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 92) ≤
      (table capacity upper_92 lower_92 b k : ℝ)/scale := by
  have hd := inputs_actual 416 92 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_91 lower_91 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 194 upper_91 lower_91
      (by decide) (by decide) bounds_92_false bounds_92_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 92 (by decide) scale
    (by decide) (binData 416 92) hd (table capacity upper_91 lower_91)
    (stagePrimes (binData 416) 91) (positive_stage 91 (by decide)) hn gap_91 b k
  have hc : (tableStep capacity scale 92 (binData 416 92)
      (table capacity upper_91 lower_91) b k : ℝ) ≤
        (table capacity upper_92 lower_92 b k : ℝ) := by exact_mod_cast step_92 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 93 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_93 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 93) ≤
      (table capacity upper_93 lower_93 b k : ℝ)/scale := by
  have hd := inputs_actual 416 93 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_92 lower_92 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 196 upper_92 lower_92
      (by decide) (by decide) bounds_93_false bounds_93_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 93 (by decide) scale
    (by decide) (binData 416 93) hd (table capacity upper_92 lower_92)
    (stagePrimes (binData 416) 92) (positive_stage 92 (by decide)) hn gap_92 b k
  have hc : (tableStep capacity scale 93 (binData 416 93)
      (table capacity upper_92 lower_92) b k : ℝ) ≤
        (table capacity upper_93 lower_93 b k : ℝ) := by exact_mod_cast step_93 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 94 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_94 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 94) ≤
      (table capacity upper_94 lower_94 b k : ℝ)/scale := by
  have hd := inputs_actual 416 94 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_93 lower_93 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 198 upper_93 lower_93
      (by decide) (by decide) bounds_94_false bounds_94_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 94 (by decide) scale
    (by decide) (binData 416 94) hd (table capacity upper_93 lower_93)
    (stagePrimes (binData 416) 93) (positive_stage 93 (by decide)) hn gap_93 b k
  have hc : (tableStep capacity scale 94 (binData 416 94)
      (table capacity upper_93 lower_93) b k : ℝ) ≤
        (table capacity upper_94 lower_94 b k : ℝ) := by exact_mod_cast step_94 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 95 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_95 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 95) ≤
      (table capacity upper_95 lower_95 b k : ℝ)/scale := by
  have hd := inputs_actual 416 95 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_94 lower_94 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 200 upper_94 lower_94
      (by decide) (by decide) bounds_95_false bounds_95_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 95 (by decide) scale
    (by decide) (binData 416 95) hd (table capacity upper_94 lower_94)
    (stagePrimes (binData 416) 94) (positive_stage 94 (by decide)) hn gap_94 b k
  have hc : (tableStep capacity scale 95 (binData 416 95)
      (table capacity upper_94 lower_94) b k : ℝ) ≤
        (table capacity upper_95 lower_95 b k : ℝ) := by exact_mod_cast step_95 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 96 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_96 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 96) ≤
      (table capacity upper_96 lower_96 b k : ℝ)/scale := by
  have hd := inputs_actual 416 96 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_95 lower_95 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 202 upper_95 lower_95
      (by decide) (by decide) bounds_96_false bounds_96_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 96 (by decide) scale
    (by decide) (binData 416 96) hd (table capacity upper_95 lower_95)
    (stagePrimes (binData 416) 95) (positive_stage 95 (by decide)) hn gap_95 b k
  have hc : (tableStep capacity scale 96 (binData 416 96)
      (table capacity upper_95 lower_95) b k : ℝ) ≤
        (table capacity upper_96 lower_96 b k : ℝ) := by exact_mod_cast step_96 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Exact value of the accepted integer prefix row at original cell2014 capacity. -/
theorem row_96_false_2173 :
    table capacity upper_96 lower_96 false ⟨2173, by decide⟩ = 5387097 := by
  decide +kernel

/-- Literal actual-gap consequence, not an endpoint416 or original-cell claim. -/
theorem gap_96_false_2173 :
    normalizedGap (logCost 1) primeDensity false 2173 (stagePrimes (binData 416) 96) ≤
      (5387097 : ℝ) / 1000000000000 := by
  have h := gap_96 false ⟨2173, by decide⟩
  rw [row_96_false_2173] at h
  exact h

/-- Exact value of the accepted integer prefix row at original cell2014 capacity. -/
theorem row_96_true_2173 :
    table capacity upper_96 lower_96 true ⟨2173, by decide⟩ = 5387097 := by
  decide +kernel

/-- Literal actual-gap consequence, not an endpoint416 or original-cell claim. -/
theorem gap_96_true_2173 :
    normalizedGap (logCost 1) primeDensity true 2173 (stagePrimes (binData 416) 96) ≤
      (5387097 : ℝ) / 1000000000000 := by
  have h := gap_96 true ⟨2173, by decide⟩
  rw [row_96_true_2173] at h
  exact h


end
end Section4Integration.LinearProductionGap
