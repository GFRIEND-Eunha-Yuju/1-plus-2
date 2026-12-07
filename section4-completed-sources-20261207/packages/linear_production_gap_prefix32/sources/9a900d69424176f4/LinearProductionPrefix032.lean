import Section4Integration.LinearProductionPrefix016
import Section4Integration.LinearProductionStage032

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

/-- Actual gap after 17 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_17 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 17) ≤
      (table capacity upper_17 lower_17 b k : ℝ)/scale := by
  have hd := inputs_actual 416 17 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_16 lower_16 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 34 upper_16 lower_16
      (by decide) (by decide) bounds_17_false bounds_17_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 17 (by decide) scale
    (by decide) (binData 416 17) hd (table capacity upper_16 lower_16)
    (stagePrimes (binData 416) 16) (positive_stage 16 (by decide)) hn gap_16 b k
  have hc : (tableStep capacity scale 17 (binData 416 17)
      (table capacity upper_16 lower_16) b k : ℝ) ≤
        (table capacity upper_17 lower_17 b k : ℝ) := by exact_mod_cast step_17 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 18 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_18 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 18) ≤
      (table capacity upper_18 lower_18 b k : ℝ)/scale := by
  have hd := inputs_actual 416 18 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_17 lower_17 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 37 upper_17 lower_17
      (by decide) (by decide) bounds_18_false bounds_18_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 18 (by decide) scale
    (by decide) (binData 416 18) hd (table capacity upper_17 lower_17)
    (stagePrimes (binData 416) 17) (positive_stage 17 (by decide)) hn gap_17 b k
  have hc : (tableStep capacity scale 18 (binData 416 18)
      (table capacity upper_17 lower_17) b k : ℝ) ≤
        (table capacity upper_18 lower_18 b k : ℝ) := by exact_mod_cast step_18 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 19 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_19 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 19) ≤
      (table capacity upper_19 lower_19 b k : ℝ)/scale := by
  have hd := inputs_actual 416 19 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_18 lower_18 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 39 upper_18 lower_18
      (by decide) (by decide) bounds_19_false bounds_19_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 19 (by decide) scale
    (by decide) (binData 416 19) hd (table capacity upper_18 lower_18)
    (stagePrimes (binData 416) 18) (positive_stage 18 (by decide)) hn gap_18 b k
  have hc : (tableStep capacity scale 19 (binData 416 19)
      (table capacity upper_18 lower_18) b k : ℝ) ≤
        (table capacity upper_19 lower_19 b k : ℝ) := by exact_mod_cast step_19 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 20 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_20 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 20) ≤
      (table capacity upper_20 lower_20 b k : ℝ)/scale := by
  have hd := inputs_actual 416 20 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_19 lower_19 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 41 upper_19 lower_19
      (by decide) (by decide) bounds_20_false bounds_20_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 20 (by decide) scale
    (by decide) (binData 416 20) hd (table capacity upper_19 lower_19)
    (stagePrimes (binData 416) 19) (positive_stage 19 (by decide)) hn gap_19 b k
  have hc : (tableStep capacity scale 20 (binData 416 20)
      (table capacity upper_19 lower_19) b k : ℝ) ≤
        (table capacity upper_20 lower_20 b k : ℝ) := by exact_mod_cast step_20 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 21 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_21 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 21) ≤
      (table capacity upper_21 lower_21 b k : ℝ)/scale := by
  have hd := inputs_actual 416 21 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_20 lower_20 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 43 upper_20 lower_20
      (by decide) (by decide) bounds_21_false bounds_21_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 21 (by decide) scale
    (by decide) (binData 416 21) hd (table capacity upper_20 lower_20)
    (stagePrimes (binData 416) 20) (positive_stage 20 (by decide)) hn gap_20 b k
  have hc : (tableStep capacity scale 21 (binData 416 21)
      (table capacity upper_20 lower_20) b k : ℝ) ≤
        (table capacity upper_21 lower_21 b k : ℝ) := by exact_mod_cast step_21 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 22 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_22 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 22) ≤
      (table capacity upper_22 lower_22 b k : ℝ)/scale := by
  have hd := inputs_actual 416 22 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_21 lower_21 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 45 upper_21 lower_21
      (by decide) (by decide) bounds_22_false bounds_22_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 22 (by decide) scale
    (by decide) (binData 416 22) hd (table capacity upper_21 lower_21)
    (stagePrimes (binData 416) 21) (positive_stage 21 (by decide)) hn gap_21 b k
  have hc : (tableStep capacity scale 22 (binData 416 22)
      (table capacity upper_21 lower_21) b k : ℝ) ≤
        (table capacity upper_22 lower_22 b k : ℝ) := by exact_mod_cast step_22 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 23 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_23 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 23) ≤
      (table capacity upper_23 lower_23 b k : ℝ)/scale := by
  have hd := inputs_actual 416 23 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_22 lower_22 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 47 upper_22 lower_22
      (by decide) (by decide) bounds_23_false bounds_23_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 23 (by decide) scale
    (by decide) (binData 416 23) hd (table capacity upper_22 lower_22)
    (stagePrimes (binData 416) 22) (positive_stage 22 (by decide)) hn gap_22 b k
  have hc : (tableStep capacity scale 23 (binData 416 23)
      (table capacity upper_22 lower_22) b k : ℝ) ≤
        (table capacity upper_23 lower_23 b k : ℝ) := by exact_mod_cast step_23 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 24 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_24 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 24) ≤
      (table capacity upper_24 lower_24 b k : ℝ)/scale := by
  have hd := inputs_actual 416 24 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_23 lower_23 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 49 upper_23 lower_23
      (by decide) (by decide) bounds_24_false bounds_24_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 24 (by decide) scale
    (by decide) (binData 416 24) hd (table capacity upper_23 lower_23)
    (stagePrimes (binData 416) 23) (positive_stage 23 (by decide)) hn gap_23 b k
  have hc : (tableStep capacity scale 24 (binData 416 24)
      (table capacity upper_23 lower_23) b k : ℝ) ≤
        (table capacity upper_24 lower_24 b k : ℝ) := by exact_mod_cast step_24 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 25 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_25 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 25) ≤
      (table capacity upper_25 lower_25 b k : ℝ)/scale := by
  have hd := inputs_actual 416 25 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_24 lower_24 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 51 upper_24 lower_24
      (by decide) (by decide) bounds_25_false bounds_25_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 25 (by decide) scale
    (by decide) (binData 416 25) hd (table capacity upper_24 lower_24)
    (stagePrimes (binData 416) 24) (positive_stage 24 (by decide)) hn gap_24 b k
  have hc : (tableStep capacity scale 25 (binData 416 25)
      (table capacity upper_24 lower_24) b k : ℝ) ≤
        (table capacity upper_25 lower_25 b k : ℝ) := by exact_mod_cast step_25 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 26 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_26 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 26) ≤
      (table capacity upper_26 lower_26 b k : ℝ)/scale := by
  have hd := inputs_actual 416 26 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_25 lower_25 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 54 upper_25 lower_25
      (by decide) (by decide) bounds_26_false bounds_26_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 26 (by decide) scale
    (by decide) (binData 416 26) hd (table capacity upper_25 lower_25)
    (stagePrimes (binData 416) 25) (positive_stage 25 (by decide)) hn gap_25 b k
  have hc : (tableStep capacity scale 26 (binData 416 26)
      (table capacity upper_25 lower_25) b k : ℝ) ≤
        (table capacity upper_26 lower_26 b k : ℝ) := by exact_mod_cast step_26 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 27 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_27 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 27) ≤
      (table capacity upper_27 lower_27 b k : ℝ)/scale := by
  have hd := inputs_actual 416 27 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_26 lower_26 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 56 upper_26 lower_26
      (by decide) (by decide) bounds_27_false bounds_27_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 27 (by decide) scale
    (by decide) (binData 416 27) hd (table capacity upper_26 lower_26)
    (stagePrimes (binData 416) 26) (positive_stage 26 (by decide)) hn gap_26 b k
  have hc : (tableStep capacity scale 27 (binData 416 27)
      (table capacity upper_26 lower_26) b k : ℝ) ≤
        (table capacity upper_27 lower_27 b k : ℝ) := by exact_mod_cast step_27 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 28 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_28 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 28) ≤
      (table capacity upper_28 lower_28 b k : ℝ)/scale := by
  have hd := inputs_actual 416 28 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_27 lower_27 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 58 upper_27 lower_27
      (by decide) (by decide) bounds_28_false bounds_28_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 28 (by decide) scale
    (by decide) (binData 416 28) hd (table capacity upper_27 lower_27)
    (stagePrimes (binData 416) 27) (positive_stage 27 (by decide)) hn gap_27 b k
  have hc : (tableStep capacity scale 28 (binData 416 28)
      (table capacity upper_27 lower_27) b k : ℝ) ≤
        (table capacity upper_28 lower_28 b k : ℝ) := by exact_mod_cast step_28 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 29 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_29 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 29) ≤
      (table capacity upper_29 lower_29 b k : ℝ)/scale := by
  have hd := inputs_actual 416 29 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_28 lower_28 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 60 upper_28 lower_28
      (by decide) (by decide) bounds_29_false bounds_29_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 29 (by decide) scale
    (by decide) (binData 416 29) hd (table capacity upper_28 lower_28)
    (stagePrimes (binData 416) 28) (positive_stage 28 (by decide)) hn gap_28 b k
  have hc : (tableStep capacity scale 29 (binData 416 29)
      (table capacity upper_28 lower_28) b k : ℝ) ≤
        (table capacity upper_29 lower_29 b k : ℝ) := by exact_mod_cast step_29 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 30 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_30 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 30) ≤
      (table capacity upper_30 lower_30 b k : ℝ)/scale := by
  have hd := inputs_actual 416 30 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_29 lower_29 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 62 upper_29 lower_29
      (by decide) (by decide) bounds_30_false bounds_30_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 30 (by decide) scale
    (by decide) (binData 416 30) hd (table capacity upper_29 lower_29)
    (stagePrimes (binData 416) 29) (positive_stage 29 (by decide)) hn gap_29 b k
  have hc : (tableStep capacity scale 30 (binData 416 30)
      (table capacity upper_29 lower_29) b k : ℝ) ≤
        (table capacity upper_30 lower_30 b k : ℝ) := by exact_mod_cast step_30 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 31 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_31 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 31) ≤
      (table capacity upper_31 lower_31 b k : ℝ)/scale := by
  have hd := inputs_actual 416 31 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_30 lower_30 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 64 upper_30 lower_30
      (by decide) (by decide) bounds_31_false bounds_31_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 31 (by decide) scale
    (by decide) (binData 416 31) hd (table capacity upper_30 lower_30)
    (stagePrimes (binData 416) 30) (positive_stage 30 (by decide)) hn gap_30 b k
  have hc : (tableStep capacity scale 31 (binData 416 31)
      (table capacity upper_30 lower_30) b k : ℝ) ≤
        (table capacity upper_31 lower_31 b k : ℝ) := by exact_mod_cast step_31 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Actual gap after 32 bins; the induction starts at the accepted empty row.
No old-gap bound or numerical budget is left as a hypothesis. -/
theorem gap_32 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 32) ≤
      (table capacity upper_32 lower_32 b k : ℝ)/scale := by
  have hd := inputs_actual 416 32 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_31 lower_31 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 66 upper_31 lower_31
      (by decide) (by decide) bounds_32_false bounds_32_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 32 (by decide) scale
    (by decide) (binData 416 32) hd (table capacity upper_31 lower_31)
    (stagePrimes (binData 416) 31) (positive_stage 31 (by decide)) hn gap_31 b k
  have hc : (tableStep capacity scale 32 (binData 416 32)
      (table capacity upper_31 lower_31) b k : ℝ) ≤
        (table capacity upper_32 lower_32 b k : ℝ) := by exact_mod_cast step_32 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

/-- Exact value of the accepted integer prefix row at original cell2014 capacity. -/
theorem row_32_false_2173 :
    table capacity upper_32 lower_32 false ⟨2173, by decide⟩ = 526450 := by
  decide +kernel

/-- Literal actual-gap consequence, not an endpoint416 or original-cell claim. -/
theorem gap_32_false_2173 :
    normalizedGap (logCost 1) primeDensity false 2173 (stagePrimes (binData 416) 32) ≤
      (526450 : ℝ) / 1000000000000 := by
  have h := gap_32 false ⟨2173, by decide⟩
  rw [row_32_false_2173] at h
  exact h

/-- Exact value of the accepted integer prefix row at original cell2014 capacity. -/
theorem row_32_true_2173 :
    table capacity upper_32 lower_32 true ⟨2173, by decide⟩ = 526450 := by
  decide +kernel

/-- Literal actual-gap consequence, not an endpoint416 or original-cell claim. -/
theorem gap_32_true_2173 :
    normalizedGap (logCost 1) primeDensity true 2173 (stagePrimes (binData 416) 32) ≤
      (526450 : ℝ) / 1000000000000 := by
  have h := gap_32 true ⟨2173, by decide⟩
  rw [row_32_true_2173] at h
  exact h


end
end Section4Integration.LinearProductionGap
