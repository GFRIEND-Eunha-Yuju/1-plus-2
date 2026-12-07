import Section4Integration.LinearProductionPrefix096
import Section4Integration.LinearIndependentTransition097
import Section4Integration.LinearIndependentTransition098
import Section4Integration.LinearIndependentTransition099
import Section4Integration.LinearIndependentTransition100
import Section4Integration.LinearIndependentTransition101
import Section4Integration.LinearIndependentTransition102
import Section4Integration.LinearIndependentTransition103
import Section4Integration.LinearIndependentTransition104
import Section4Integration.LinearIndependentTransition105
import Section4Integration.LinearIndependentTransition106
import Section4Integration.LinearIndependentTransition107
import Section4Integration.LinearIndependentTransition108
import Section4Integration.LinearIndependentTransition109
import Section4Integration.LinearIndependentTransition110
import Section4Integration.LinearIndependentTransition111
import Section4Integration.LinearIndependentTransition112
import Section4Integration.LinearIndependentTransition113
import Section4Integration.LinearIndependentTransition114
import Section4Integration.LinearIndependentTransition115
import Section4Integration.LinearIndependentTransition116
import Section4Integration.LinearIndependentTransition117
import Section4Integration.LinearIndependentTransition118
import Section4Integration.LinearIndependentTransition119
import Section4Integration.LinearIndependentTransition120
import Section4Integration.LinearIndependentTransition121
import Section4Integration.LinearIndependentTransition122
import Section4Integration.LinearIndependentTransition123
import Section4Integration.LinearIndependentTransition124
import Section4Integration.LinearIndependentTransition125
import Section4Integration.LinearIndependentTransition126
import Section4Integration.LinearIndependentTransition127
import Section4Integration.LinearIndependentTransition128

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
open Section4Integration.LinearPsiSieveBins
noncomputable section

def upper_97 : Row := Section4Integration.LinearIndependentTransitions.Stage097.upper
def lower_97 : Row := Section4Integration.LinearIndependentTransitions.Stage097.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_97 : Section4Integration.LinearIndependentTransitions.Stage097.previous_upper = upper_96 := rfl
theorem previous_lower_97 : Section4Integration.LinearIndependentTransitions.Stage097.previous_lower = lower_96 := rfl

theorem bounds_97_false : boundsCheck capacity scale 204 upper_96 lower_96 false = true := by
  rw [← previous_upper_97, ← previous_lower_97]
  exact Section4Integration.LinearIndependentTransitions.Stage097.bounds_false

theorem bounds_97_true : boundsCheck capacity scale 204 upper_96 lower_96 true = true := by
  rw [← previous_upper_97, ← previous_lower_97]
  exact Section4Integration.LinearIndependentTransitions.Stage097.bounds_true

theorem step_97 : ∀ b k,
    tableStep capacity scale 97 (binData 416 97) (table capacity upper_96 lower_96) b k ≤
      table capacity upper_97 lower_97 b k := by
  rw [← previous_upper_97, ← previous_lower_97]
  exact Section4Integration.LinearIndependentTransitions.Stage097.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_97 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 97) ≤
      (table capacity upper_97 lower_97 b k : ℝ)/scale := by
  have hd := inputs_actual 416 97 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_96 lower_96 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 204 upper_96 lower_96
      (by decide) (by decide) bounds_97_false bounds_97_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 97 (by decide) scale
    (by decide) (binData 416 97) hd (table capacity upper_96 lower_96)
    (stagePrimes (binData 416) 96) (positive_stage 96 (by decide)) hn gap_96 b k
  have hc : (tableStep capacity scale 97 (binData 416 97)
      (table capacity upper_96 lower_96) b k : ℝ) ≤
        (table capacity upper_97 lower_97 b k : ℝ) := by exact_mod_cast step_97 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_98 : Row := Section4Integration.LinearIndependentTransitions.Stage098.upper
def lower_98 : Row := Section4Integration.LinearIndependentTransitions.Stage098.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_98 : Section4Integration.LinearIndependentTransitions.Stage098.previous_upper = upper_97 := rfl
theorem previous_lower_98 : Section4Integration.LinearIndependentTransitions.Stage098.previous_lower = lower_97 := rfl

theorem bounds_98_false : boundsCheck capacity scale 207 upper_97 lower_97 false = true := by
  rw [← previous_upper_98, ← previous_lower_98]
  exact Section4Integration.LinearIndependentTransitions.Stage098.bounds_false

theorem bounds_98_true : boundsCheck capacity scale 207 upper_97 lower_97 true = true := by
  rw [← previous_upper_98, ← previous_lower_98]
  exact Section4Integration.LinearIndependentTransitions.Stage098.bounds_true

theorem step_98 : ∀ b k,
    tableStep capacity scale 98 (binData 416 98) (table capacity upper_97 lower_97) b k ≤
      table capacity upper_98 lower_98 b k := by
  rw [← previous_upper_98, ← previous_lower_98]
  exact Section4Integration.LinearIndependentTransitions.Stage098.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_98 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 98) ≤
      (table capacity upper_98 lower_98 b k : ℝ)/scale := by
  have hd := inputs_actual 416 98 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_97 lower_97 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 207 upper_97 lower_97
      (by decide) (by decide) bounds_98_false bounds_98_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 98 (by decide) scale
    (by decide) (binData 416 98) hd (table capacity upper_97 lower_97)
    (stagePrimes (binData 416) 97) (positive_stage 97 (by decide)) hn gap_97 b k
  have hc : (tableStep capacity scale 98 (binData 416 98)
      (table capacity upper_97 lower_97) b k : ℝ) ≤
        (table capacity upper_98 lower_98 b k : ℝ) := by exact_mod_cast step_98 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_99 : Row := Section4Integration.LinearIndependentTransitions.Stage099.upper
def lower_99 : Row := Section4Integration.LinearIndependentTransitions.Stage099.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_99 : Section4Integration.LinearIndependentTransitions.Stage099.previous_upper = upper_98 := rfl
theorem previous_lower_99 : Section4Integration.LinearIndependentTransitions.Stage099.previous_lower = lower_98 := rfl

theorem bounds_99_false : boundsCheck capacity scale 209 upper_98 lower_98 false = true := by
  rw [← previous_upper_99, ← previous_lower_99]
  exact Section4Integration.LinearIndependentTransitions.Stage099.bounds_false

theorem bounds_99_true : boundsCheck capacity scale 209 upper_98 lower_98 true = true := by
  rw [← previous_upper_99, ← previous_lower_99]
  exact Section4Integration.LinearIndependentTransitions.Stage099.bounds_true

theorem step_99 : ∀ b k,
    tableStep capacity scale 99 (binData 416 99) (table capacity upper_98 lower_98) b k ≤
      table capacity upper_99 lower_99 b k := by
  rw [← previous_upper_99, ← previous_lower_99]
  exact Section4Integration.LinearIndependentTransitions.Stage099.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_99 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 99) ≤
      (table capacity upper_99 lower_99 b k : ℝ)/scale := by
  have hd := inputs_actual 416 99 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_98 lower_98 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 209 upper_98 lower_98
      (by decide) (by decide) bounds_99_false bounds_99_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 99 (by decide) scale
    (by decide) (binData 416 99) hd (table capacity upper_98 lower_98)
    (stagePrimes (binData 416) 98) (positive_stage 98 (by decide)) hn gap_98 b k
  have hc : (tableStep capacity scale 99 (binData 416 99)
      (table capacity upper_98 lower_98) b k : ℝ) ≤
        (table capacity upper_99 lower_99 b k : ℝ) := by exact_mod_cast step_99 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_100 : Row := Section4Integration.LinearIndependentTransitions.Stage100.upper
def lower_100 : Row := Section4Integration.LinearIndependentTransitions.Stage100.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_100 : Section4Integration.LinearIndependentTransitions.Stage100.previous_upper = upper_99 := rfl
theorem previous_lower_100 : Section4Integration.LinearIndependentTransitions.Stage100.previous_lower = lower_99 := rfl

theorem bounds_100_false : boundsCheck capacity scale 211 upper_99 lower_99 false = true := by
  rw [← previous_upper_100, ← previous_lower_100]
  exact Section4Integration.LinearIndependentTransitions.Stage100.bounds_false

theorem bounds_100_true : boundsCheck capacity scale 211 upper_99 lower_99 true = true := by
  rw [← previous_upper_100, ← previous_lower_100]
  exact Section4Integration.LinearIndependentTransitions.Stage100.bounds_true

theorem step_100 : ∀ b k,
    tableStep capacity scale 100 (binData 416 100) (table capacity upper_99 lower_99) b k ≤
      table capacity upper_100 lower_100 b k := by
  rw [← previous_upper_100, ← previous_lower_100]
  exact Section4Integration.LinearIndependentTransitions.Stage100.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_100 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 100) ≤
      (table capacity upper_100 lower_100 b k : ℝ)/scale := by
  have hd := inputs_actual 416 100 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_99 lower_99 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 211 upper_99 lower_99
      (by decide) (by decide) bounds_100_false bounds_100_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 100 (by decide) scale
    (by decide) (binData 416 100) hd (table capacity upper_99 lower_99)
    (stagePrimes (binData 416) 99) (positive_stage 99 (by decide)) hn gap_99 b k
  have hc : (tableStep capacity scale 100 (binData 416 100)
      (table capacity upper_99 lower_99) b k : ℝ) ≤
        (table capacity upper_100 lower_100 b k : ℝ) := by exact_mod_cast step_100 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_101 : Row := Section4Integration.LinearIndependentTransitions.Stage101.upper
def lower_101 : Row := Section4Integration.LinearIndependentTransitions.Stage101.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_101 : Section4Integration.LinearIndependentTransitions.Stage101.previous_upper = upper_100 := rfl
theorem previous_lower_101 : Section4Integration.LinearIndependentTransitions.Stage101.previous_lower = lower_100 := rfl

theorem bounds_101_false : boundsCheck capacity scale 213 upper_100 lower_100 false = true := by
  rw [← previous_upper_101, ← previous_lower_101]
  exact Section4Integration.LinearIndependentTransitions.Stage101.bounds_false

theorem bounds_101_true : boundsCheck capacity scale 213 upper_100 lower_100 true = true := by
  rw [← previous_upper_101, ← previous_lower_101]
  exact Section4Integration.LinearIndependentTransitions.Stage101.bounds_true

theorem step_101 : ∀ b k,
    tableStep capacity scale 101 (binData 416 101) (table capacity upper_100 lower_100) b k ≤
      table capacity upper_101 lower_101 b k := by
  rw [← previous_upper_101, ← previous_lower_101]
  exact Section4Integration.LinearIndependentTransitions.Stage101.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_101 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 101) ≤
      (table capacity upper_101 lower_101 b k : ℝ)/scale := by
  have hd := inputs_actual 416 101 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_100 lower_100 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 213 upper_100 lower_100
      (by decide) (by decide) bounds_101_false bounds_101_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 101 (by decide) scale
    (by decide) (binData 416 101) hd (table capacity upper_100 lower_100)
    (stagePrimes (binData 416) 100) (positive_stage 100 (by decide)) hn gap_100 b k
  have hc : (tableStep capacity scale 101 (binData 416 101)
      (table capacity upper_100 lower_100) b k : ℝ) ≤
        (table capacity upper_101 lower_101 b k : ℝ) := by exact_mod_cast step_101 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_102 : Row := Section4Integration.LinearIndependentTransitions.Stage102.upper
def lower_102 : Row := Section4Integration.LinearIndependentTransitions.Stage102.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_102 : Section4Integration.LinearIndependentTransitions.Stage102.previous_upper = upper_101 := rfl
theorem previous_lower_102 : Section4Integration.LinearIndependentTransitions.Stage102.previous_lower = lower_101 := rfl

theorem bounds_102_false : boundsCheck capacity scale 215 upper_101 lower_101 false = true := by
  rw [← previous_upper_102, ← previous_lower_102]
  exact Section4Integration.LinearIndependentTransitions.Stage102.bounds_false

theorem bounds_102_true : boundsCheck capacity scale 215 upper_101 lower_101 true = true := by
  rw [← previous_upper_102, ← previous_lower_102]
  exact Section4Integration.LinearIndependentTransitions.Stage102.bounds_true

theorem step_102 : ∀ b k,
    tableStep capacity scale 102 (binData 416 102) (table capacity upper_101 lower_101) b k ≤
      table capacity upper_102 lower_102 b k := by
  rw [← previous_upper_102, ← previous_lower_102]
  exact Section4Integration.LinearIndependentTransitions.Stage102.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_102 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 102) ≤
      (table capacity upper_102 lower_102 b k : ℝ)/scale := by
  have hd := inputs_actual 416 102 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_101 lower_101 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 215 upper_101 lower_101
      (by decide) (by decide) bounds_102_false bounds_102_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 102 (by decide) scale
    (by decide) (binData 416 102) hd (table capacity upper_101 lower_101)
    (stagePrimes (binData 416) 101) (positive_stage 101 (by decide)) hn gap_101 b k
  have hc : (tableStep capacity scale 102 (binData 416 102)
      (table capacity upper_101 lower_101) b k : ℝ) ≤
        (table capacity upper_102 lower_102 b k : ℝ) := by exact_mod_cast step_102 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_103 : Row := Section4Integration.LinearIndependentTransitions.Stage103.upper
def lower_103 : Row := Section4Integration.LinearIndependentTransitions.Stage103.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_103 : Section4Integration.LinearIndependentTransitions.Stage103.previous_upper = upper_102 := rfl
theorem previous_lower_103 : Section4Integration.LinearIndependentTransitions.Stage103.previous_lower = lower_102 := rfl

theorem bounds_103_false : boundsCheck capacity scale 217 upper_102 lower_102 false = true := by
  rw [← previous_upper_103, ← previous_lower_103]
  exact Section4Integration.LinearIndependentTransitions.Stage103.bounds_false

theorem bounds_103_true : boundsCheck capacity scale 217 upper_102 lower_102 true = true := by
  rw [← previous_upper_103, ← previous_lower_103]
  exact Section4Integration.LinearIndependentTransitions.Stage103.bounds_true

theorem step_103 : ∀ b k,
    tableStep capacity scale 103 (binData 416 103) (table capacity upper_102 lower_102) b k ≤
      table capacity upper_103 lower_103 b k := by
  rw [← previous_upper_103, ← previous_lower_103]
  exact Section4Integration.LinearIndependentTransitions.Stage103.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_103 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 103) ≤
      (table capacity upper_103 lower_103 b k : ℝ)/scale := by
  have hd := inputs_actual 416 103 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_102 lower_102 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 217 upper_102 lower_102
      (by decide) (by decide) bounds_103_false bounds_103_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 103 (by decide) scale
    (by decide) (binData 416 103) hd (table capacity upper_102 lower_102)
    (stagePrimes (binData 416) 102) (positive_stage 102 (by decide)) hn gap_102 b k
  have hc : (tableStep capacity scale 103 (binData 416 103)
      (table capacity upper_102 lower_102) b k : ℝ) ≤
        (table capacity upper_103 lower_103 b k : ℝ) := by exact_mod_cast step_103 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_104 : Row := Section4Integration.LinearIndependentTransitions.Stage104.upper
def lower_104 : Row := Section4Integration.LinearIndependentTransitions.Stage104.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_104 : Section4Integration.LinearIndependentTransitions.Stage104.previous_upper = upper_103 := rfl
theorem previous_lower_104 : Section4Integration.LinearIndependentTransitions.Stage104.previous_lower = lower_103 := rfl

theorem bounds_104_false : boundsCheck capacity scale 219 upper_103 lower_103 false = true := by
  rw [← previous_upper_104, ← previous_lower_104]
  exact Section4Integration.LinearIndependentTransitions.Stage104.bounds_false

theorem bounds_104_true : boundsCheck capacity scale 219 upper_103 lower_103 true = true := by
  rw [← previous_upper_104, ← previous_lower_104]
  exact Section4Integration.LinearIndependentTransitions.Stage104.bounds_true

theorem step_104 : ∀ b k,
    tableStep capacity scale 104 (binData 416 104) (table capacity upper_103 lower_103) b k ≤
      table capacity upper_104 lower_104 b k := by
  rw [← previous_upper_104, ← previous_lower_104]
  exact Section4Integration.LinearIndependentTransitions.Stage104.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_104 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 104) ≤
      (table capacity upper_104 lower_104 b k : ℝ)/scale := by
  have hd := inputs_actual 416 104 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_103 lower_103 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 219 upper_103 lower_103
      (by decide) (by decide) bounds_104_false bounds_104_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 104 (by decide) scale
    (by decide) (binData 416 104) hd (table capacity upper_103 lower_103)
    (stagePrimes (binData 416) 103) (positive_stage 103 (by decide)) hn gap_103 b k
  have hc : (tableStep capacity scale 104 (binData 416 104)
      (table capacity upper_103 lower_103) b k : ℝ) ≤
        (table capacity upper_104 lower_104 b k : ℝ) := by exact_mod_cast step_104 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_105 : Row := Section4Integration.LinearIndependentTransitions.Stage105.upper
def lower_105 : Row := Section4Integration.LinearIndependentTransitions.Stage105.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_105 : Section4Integration.LinearIndependentTransitions.Stage105.previous_upper = upper_104 := rfl
theorem previous_lower_105 : Section4Integration.LinearIndependentTransitions.Stage105.previous_lower = lower_104 := rfl

theorem bounds_105_false : boundsCheck capacity scale 221 upper_104 lower_104 false = true := by
  rw [← previous_upper_105, ← previous_lower_105]
  exact Section4Integration.LinearIndependentTransitions.Stage105.bounds_false

theorem bounds_105_true : boundsCheck capacity scale 221 upper_104 lower_104 true = true := by
  rw [← previous_upper_105, ← previous_lower_105]
  exact Section4Integration.LinearIndependentTransitions.Stage105.bounds_true

theorem step_105 : ∀ b k,
    tableStep capacity scale 105 (binData 416 105) (table capacity upper_104 lower_104) b k ≤
      table capacity upper_105 lower_105 b k := by
  rw [← previous_upper_105, ← previous_lower_105]
  exact Section4Integration.LinearIndependentTransitions.Stage105.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_105 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 105) ≤
      (table capacity upper_105 lower_105 b k : ℝ)/scale := by
  have hd := inputs_actual 416 105 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_104 lower_104 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 221 upper_104 lower_104
      (by decide) (by decide) bounds_105_false bounds_105_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 105 (by decide) scale
    (by decide) (binData 416 105) hd (table capacity upper_104 lower_104)
    (stagePrimes (binData 416) 104) (positive_stage 104 (by decide)) hn gap_104 b k
  have hc : (tableStep capacity scale 105 (binData 416 105)
      (table capacity upper_104 lower_104) b k : ℝ) ≤
        (table capacity upper_105 lower_105 b k : ℝ) := by exact_mod_cast step_105 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_106 : Row := Section4Integration.LinearIndependentTransitions.Stage106.upper
def lower_106 : Row := Section4Integration.LinearIndependentTransitions.Stage106.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_106 : Section4Integration.LinearIndependentTransitions.Stage106.previous_upper = upper_105 := rfl
theorem previous_lower_106 : Section4Integration.LinearIndependentTransitions.Stage106.previous_lower = lower_105 := rfl

theorem bounds_106_false : boundsCheck capacity scale 224 upper_105 lower_105 false = true := by
  rw [← previous_upper_106, ← previous_lower_106]
  exact Section4Integration.LinearIndependentTransitions.Stage106.bounds_false

theorem bounds_106_true : boundsCheck capacity scale 224 upper_105 lower_105 true = true := by
  rw [← previous_upper_106, ← previous_lower_106]
  exact Section4Integration.LinearIndependentTransitions.Stage106.bounds_true

theorem step_106 : ∀ b k,
    tableStep capacity scale 106 (binData 416 106) (table capacity upper_105 lower_105) b k ≤
      table capacity upper_106 lower_106 b k := by
  rw [← previous_upper_106, ← previous_lower_106]
  exact Section4Integration.LinearIndependentTransitions.Stage106.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_106 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 106) ≤
      (table capacity upper_106 lower_106 b k : ℝ)/scale := by
  have hd := inputs_actual 416 106 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_105 lower_105 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 224 upper_105 lower_105
      (by decide) (by decide) bounds_106_false bounds_106_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 106 (by decide) scale
    (by decide) (binData 416 106) hd (table capacity upper_105 lower_105)
    (stagePrimes (binData 416) 105) (positive_stage 105 (by decide)) hn gap_105 b k
  have hc : (tableStep capacity scale 106 (binData 416 106)
      (table capacity upper_105 lower_105) b k : ℝ) ≤
        (table capacity upper_106 lower_106 b k : ℝ) := by exact_mod_cast step_106 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_107 : Row := Section4Integration.LinearIndependentTransitions.Stage107.upper
def lower_107 : Row := Section4Integration.LinearIndependentTransitions.Stage107.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_107 : Section4Integration.LinearIndependentTransitions.Stage107.previous_upper = upper_106 := rfl
theorem previous_lower_107 : Section4Integration.LinearIndependentTransitions.Stage107.previous_lower = lower_106 := rfl

theorem bounds_107_false : boundsCheck capacity scale 226 upper_106 lower_106 false = true := by
  rw [← previous_upper_107, ← previous_lower_107]
  exact Section4Integration.LinearIndependentTransitions.Stage107.bounds_false

theorem bounds_107_true : boundsCheck capacity scale 226 upper_106 lower_106 true = true := by
  rw [← previous_upper_107, ← previous_lower_107]
  exact Section4Integration.LinearIndependentTransitions.Stage107.bounds_true

theorem step_107 : ∀ b k,
    tableStep capacity scale 107 (binData 416 107) (table capacity upper_106 lower_106) b k ≤
      table capacity upper_107 lower_107 b k := by
  rw [← previous_upper_107, ← previous_lower_107]
  exact Section4Integration.LinearIndependentTransitions.Stage107.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_107 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 107) ≤
      (table capacity upper_107 lower_107 b k : ℝ)/scale := by
  have hd := inputs_actual 416 107 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_106 lower_106 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 226 upper_106 lower_106
      (by decide) (by decide) bounds_107_false bounds_107_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 107 (by decide) scale
    (by decide) (binData 416 107) hd (table capacity upper_106 lower_106)
    (stagePrimes (binData 416) 106) (positive_stage 106 (by decide)) hn gap_106 b k
  have hc : (tableStep capacity scale 107 (binData 416 107)
      (table capacity upper_106 lower_106) b k : ℝ) ≤
        (table capacity upper_107 lower_107 b k : ℝ) := by exact_mod_cast step_107 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_108 : Row := Section4Integration.LinearIndependentTransitions.Stage108.upper
def lower_108 : Row := Section4Integration.LinearIndependentTransitions.Stage108.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_108 : Section4Integration.LinearIndependentTransitions.Stage108.previous_upper = upper_107 := rfl
theorem previous_lower_108 : Section4Integration.LinearIndependentTransitions.Stage108.previous_lower = lower_107 := rfl

theorem bounds_108_false : boundsCheck capacity scale 228 upper_107 lower_107 false = true := by
  rw [← previous_upper_108, ← previous_lower_108]
  exact Section4Integration.LinearIndependentTransitions.Stage108.bounds_false

theorem bounds_108_true : boundsCheck capacity scale 228 upper_107 lower_107 true = true := by
  rw [← previous_upper_108, ← previous_lower_108]
  exact Section4Integration.LinearIndependentTransitions.Stage108.bounds_true

theorem step_108 : ∀ b k,
    tableStep capacity scale 108 (binData 416 108) (table capacity upper_107 lower_107) b k ≤
      table capacity upper_108 lower_108 b k := by
  rw [← previous_upper_108, ← previous_lower_108]
  exact Section4Integration.LinearIndependentTransitions.Stage108.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_108 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 108) ≤
      (table capacity upper_108 lower_108 b k : ℝ)/scale := by
  have hd := inputs_actual 416 108 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_107 lower_107 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 228 upper_107 lower_107
      (by decide) (by decide) bounds_108_false bounds_108_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 108 (by decide) scale
    (by decide) (binData 416 108) hd (table capacity upper_107 lower_107)
    (stagePrimes (binData 416) 107) (positive_stage 107 (by decide)) hn gap_107 b k
  have hc : (tableStep capacity scale 108 (binData 416 108)
      (table capacity upper_107 lower_107) b k : ℝ) ≤
        (table capacity upper_108 lower_108 b k : ℝ) := by exact_mod_cast step_108 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_109 : Row := Section4Integration.LinearIndependentTransitions.Stage109.upper
def lower_109 : Row := Section4Integration.LinearIndependentTransitions.Stage109.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_109 : Section4Integration.LinearIndependentTransitions.Stage109.previous_upper = upper_108 := rfl
theorem previous_lower_109 : Section4Integration.LinearIndependentTransitions.Stage109.previous_lower = lower_108 := rfl

theorem bounds_109_false : boundsCheck capacity scale 230 upper_108 lower_108 false = true := by
  rw [← previous_upper_109, ← previous_lower_109]
  exact Section4Integration.LinearIndependentTransitions.Stage109.bounds_false

theorem bounds_109_true : boundsCheck capacity scale 230 upper_108 lower_108 true = true := by
  rw [← previous_upper_109, ← previous_lower_109]
  exact Section4Integration.LinearIndependentTransitions.Stage109.bounds_true

theorem step_109 : ∀ b k,
    tableStep capacity scale 109 (binData 416 109) (table capacity upper_108 lower_108) b k ≤
      table capacity upper_109 lower_109 b k := by
  rw [← previous_upper_109, ← previous_lower_109]
  exact Section4Integration.LinearIndependentTransitions.Stage109.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_109 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 109) ≤
      (table capacity upper_109 lower_109 b k : ℝ)/scale := by
  have hd := inputs_actual 416 109 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_108 lower_108 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 230 upper_108 lower_108
      (by decide) (by decide) bounds_109_false bounds_109_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 109 (by decide) scale
    (by decide) (binData 416 109) hd (table capacity upper_108 lower_108)
    (stagePrimes (binData 416) 108) (positive_stage 108 (by decide)) hn gap_108 b k
  have hc : (tableStep capacity scale 109 (binData 416 109)
      (table capacity upper_108 lower_108) b k : ℝ) ≤
        (table capacity upper_109 lower_109 b k : ℝ) := by exact_mod_cast step_109 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_110 : Row := Section4Integration.LinearIndependentTransitions.Stage110.upper
def lower_110 : Row := Section4Integration.LinearIndependentTransitions.Stage110.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_110 : Section4Integration.LinearIndependentTransitions.Stage110.previous_upper = upper_109 := rfl
theorem previous_lower_110 : Section4Integration.LinearIndependentTransitions.Stage110.previous_lower = lower_109 := rfl

theorem bounds_110_false : boundsCheck capacity scale 232 upper_109 lower_109 false = true := by
  rw [← previous_upper_110, ← previous_lower_110]
  exact Section4Integration.LinearIndependentTransitions.Stage110.bounds_false

theorem bounds_110_true : boundsCheck capacity scale 232 upper_109 lower_109 true = true := by
  rw [← previous_upper_110, ← previous_lower_110]
  exact Section4Integration.LinearIndependentTransitions.Stage110.bounds_true

theorem step_110 : ∀ b k,
    tableStep capacity scale 110 (binData 416 110) (table capacity upper_109 lower_109) b k ≤
      table capacity upper_110 lower_110 b k := by
  rw [← previous_upper_110, ← previous_lower_110]
  exact Section4Integration.LinearIndependentTransitions.Stage110.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_110 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 110) ≤
      (table capacity upper_110 lower_110 b k : ℝ)/scale := by
  have hd := inputs_actual 416 110 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_109 lower_109 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 232 upper_109 lower_109
      (by decide) (by decide) bounds_110_false bounds_110_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 110 (by decide) scale
    (by decide) (binData 416 110) hd (table capacity upper_109 lower_109)
    (stagePrimes (binData 416) 109) (positive_stage 109 (by decide)) hn gap_109 b k
  have hc : (tableStep capacity scale 110 (binData 416 110)
      (table capacity upper_109 lower_109) b k : ℝ) ≤
        (table capacity upper_110 lower_110 b k : ℝ) := by exact_mod_cast step_110 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_111 : Row := Section4Integration.LinearIndependentTransitions.Stage111.upper
def lower_111 : Row := Section4Integration.LinearIndependentTransitions.Stage111.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_111 : Section4Integration.LinearIndependentTransitions.Stage111.previous_upper = upper_110 := rfl
theorem previous_lower_111 : Section4Integration.LinearIndependentTransitions.Stage111.previous_lower = lower_110 := rfl

theorem bounds_111_false : boundsCheck capacity scale 234 upper_110 lower_110 false = true := by
  rw [← previous_upper_111, ← previous_lower_111]
  exact Section4Integration.LinearIndependentTransitions.Stage111.bounds_false

theorem bounds_111_true : boundsCheck capacity scale 234 upper_110 lower_110 true = true := by
  rw [← previous_upper_111, ← previous_lower_111]
  exact Section4Integration.LinearIndependentTransitions.Stage111.bounds_true

theorem step_111 : ∀ b k,
    tableStep capacity scale 111 (binData 416 111) (table capacity upper_110 lower_110) b k ≤
      table capacity upper_111 lower_111 b k := by
  rw [← previous_upper_111, ← previous_lower_111]
  exact Section4Integration.LinearIndependentTransitions.Stage111.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_111 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 111) ≤
      (table capacity upper_111 lower_111 b k : ℝ)/scale := by
  have hd := inputs_actual 416 111 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_110 lower_110 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 234 upper_110 lower_110
      (by decide) (by decide) bounds_111_false bounds_111_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 111 (by decide) scale
    (by decide) (binData 416 111) hd (table capacity upper_110 lower_110)
    (stagePrimes (binData 416) 110) (positive_stage 110 (by decide)) hn gap_110 b k
  have hc : (tableStep capacity scale 111 (binData 416 111)
      (table capacity upper_110 lower_110) b k : ℝ) ≤
        (table capacity upper_111 lower_111 b k : ℝ) := by exact_mod_cast step_111 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_112 : Row := Section4Integration.LinearIndependentTransitions.Stage112.upper
def lower_112 : Row := Section4Integration.LinearIndependentTransitions.Stage112.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_112 : Section4Integration.LinearIndependentTransitions.Stage112.previous_upper = upper_111 := rfl
theorem previous_lower_112 : Section4Integration.LinearIndependentTransitions.Stage112.previous_lower = lower_111 := rfl

theorem bounds_112_false : boundsCheck capacity scale 236 upper_111 lower_111 false = true := by
  rw [← previous_upper_112, ← previous_lower_112]
  exact Section4Integration.LinearIndependentTransitions.Stage112.bounds_false

theorem bounds_112_true : boundsCheck capacity scale 236 upper_111 lower_111 true = true := by
  rw [← previous_upper_112, ← previous_lower_112]
  exact Section4Integration.LinearIndependentTransitions.Stage112.bounds_true

theorem step_112 : ∀ b k,
    tableStep capacity scale 112 (binData 416 112) (table capacity upper_111 lower_111) b k ≤
      table capacity upper_112 lower_112 b k := by
  rw [← previous_upper_112, ← previous_lower_112]
  exact Section4Integration.LinearIndependentTransitions.Stage112.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_112 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 112) ≤
      (table capacity upper_112 lower_112 b k : ℝ)/scale := by
  have hd := inputs_actual 416 112 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_111 lower_111 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 236 upper_111 lower_111
      (by decide) (by decide) bounds_112_false bounds_112_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 112 (by decide) scale
    (by decide) (binData 416 112) hd (table capacity upper_111 lower_111)
    (stagePrimes (binData 416) 111) (positive_stage 111 (by decide)) hn gap_111 b k
  have hc : (tableStep capacity scale 112 (binData 416 112)
      (table capacity upper_111 lower_111) b k : ℝ) ≤
        (table capacity upper_112 lower_112 b k : ℝ) := by exact_mod_cast step_112 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_113 : Row := Section4Integration.LinearIndependentTransitions.Stage113.upper
def lower_113 : Row := Section4Integration.LinearIndependentTransitions.Stage113.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_113 : Section4Integration.LinearIndependentTransitions.Stage113.previous_upper = upper_112 := rfl
theorem previous_lower_113 : Section4Integration.LinearIndependentTransitions.Stage113.previous_lower = lower_112 := rfl

theorem bounds_113_false : boundsCheck capacity scale 238 upper_112 lower_112 false = true := by
  rw [← previous_upper_113, ← previous_lower_113]
  exact Section4Integration.LinearIndependentTransitions.Stage113.bounds_false

theorem bounds_113_true : boundsCheck capacity scale 238 upper_112 lower_112 true = true := by
  rw [← previous_upper_113, ← previous_lower_113]
  exact Section4Integration.LinearIndependentTransitions.Stage113.bounds_true

theorem step_113 : ∀ b k,
    tableStep capacity scale 113 (binData 416 113) (table capacity upper_112 lower_112) b k ≤
      table capacity upper_113 lower_113 b k := by
  rw [← previous_upper_113, ← previous_lower_113]
  exact Section4Integration.LinearIndependentTransitions.Stage113.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_113 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 113) ≤
      (table capacity upper_113 lower_113 b k : ℝ)/scale := by
  have hd := inputs_actual 416 113 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_112 lower_112 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 238 upper_112 lower_112
      (by decide) (by decide) bounds_113_false bounds_113_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 113 (by decide) scale
    (by decide) (binData 416 113) hd (table capacity upper_112 lower_112)
    (stagePrimes (binData 416) 112) (positive_stage 112 (by decide)) hn gap_112 b k
  have hc : (tableStep capacity scale 113 (binData 416 113)
      (table capacity upper_112 lower_112) b k : ℝ) ≤
        (table capacity upper_113 lower_113 b k : ℝ) := by exact_mod_cast step_113 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_114 : Row := Section4Integration.LinearIndependentTransitions.Stage114.upper
def lower_114 : Row := Section4Integration.LinearIndependentTransitions.Stage114.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_114 : Section4Integration.LinearIndependentTransitions.Stage114.previous_upper = upper_113 := rfl
theorem previous_lower_114 : Section4Integration.LinearIndependentTransitions.Stage114.previous_lower = lower_113 := rfl

theorem bounds_114_false : boundsCheck capacity scale 241 upper_113 lower_113 false = true := by
  rw [← previous_upper_114, ← previous_lower_114]
  exact Section4Integration.LinearIndependentTransitions.Stage114.bounds_false

theorem bounds_114_true : boundsCheck capacity scale 241 upper_113 lower_113 true = true := by
  rw [← previous_upper_114, ← previous_lower_114]
  exact Section4Integration.LinearIndependentTransitions.Stage114.bounds_true

theorem step_114 : ∀ b k,
    tableStep capacity scale 114 (binData 416 114) (table capacity upper_113 lower_113) b k ≤
      table capacity upper_114 lower_114 b k := by
  rw [← previous_upper_114, ← previous_lower_114]
  exact Section4Integration.LinearIndependentTransitions.Stage114.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_114 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 114) ≤
      (table capacity upper_114 lower_114 b k : ℝ)/scale := by
  have hd := inputs_actual 416 114 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_113 lower_113 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 241 upper_113 lower_113
      (by decide) (by decide) bounds_114_false bounds_114_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 114 (by decide) scale
    (by decide) (binData 416 114) hd (table capacity upper_113 lower_113)
    (stagePrimes (binData 416) 113) (positive_stage 113 (by decide)) hn gap_113 b k
  have hc : (tableStep capacity scale 114 (binData 416 114)
      (table capacity upper_113 lower_113) b k : ℝ) ≤
        (table capacity upper_114 lower_114 b k : ℝ) := by exact_mod_cast step_114 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_115 : Row := Section4Integration.LinearIndependentTransitions.Stage115.upper
def lower_115 : Row := Section4Integration.LinearIndependentTransitions.Stage115.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_115 : Section4Integration.LinearIndependentTransitions.Stage115.previous_upper = upper_114 := rfl
theorem previous_lower_115 : Section4Integration.LinearIndependentTransitions.Stage115.previous_lower = lower_114 := rfl

theorem bounds_115_false : boundsCheck capacity scale 243 upper_114 lower_114 false = true := by
  rw [← previous_upper_115, ← previous_lower_115]
  exact Section4Integration.LinearIndependentTransitions.Stage115.bounds_false

theorem bounds_115_true : boundsCheck capacity scale 243 upper_114 lower_114 true = true := by
  rw [← previous_upper_115, ← previous_lower_115]
  exact Section4Integration.LinearIndependentTransitions.Stage115.bounds_true

theorem step_115 : ∀ b k,
    tableStep capacity scale 115 (binData 416 115) (table capacity upper_114 lower_114) b k ≤
      table capacity upper_115 lower_115 b k := by
  rw [← previous_upper_115, ← previous_lower_115]
  exact Section4Integration.LinearIndependentTransitions.Stage115.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_115 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 115) ≤
      (table capacity upper_115 lower_115 b k : ℝ)/scale := by
  have hd := inputs_actual 416 115 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_114 lower_114 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 243 upper_114 lower_114
      (by decide) (by decide) bounds_115_false bounds_115_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 115 (by decide) scale
    (by decide) (binData 416 115) hd (table capacity upper_114 lower_114)
    (stagePrimes (binData 416) 114) (positive_stage 114 (by decide)) hn gap_114 b k
  have hc : (tableStep capacity scale 115 (binData 416 115)
      (table capacity upper_114 lower_114) b k : ℝ) ≤
        (table capacity upper_115 lower_115 b k : ℝ) := by exact_mod_cast step_115 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_116 : Row := Section4Integration.LinearIndependentTransitions.Stage116.upper
def lower_116 : Row := Section4Integration.LinearIndependentTransitions.Stage116.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_116 : Section4Integration.LinearIndependentTransitions.Stage116.previous_upper = upper_115 := rfl
theorem previous_lower_116 : Section4Integration.LinearIndependentTransitions.Stage116.previous_lower = lower_115 := rfl

theorem bounds_116_false : boundsCheck capacity scale 245 upper_115 lower_115 false = true := by
  rw [← previous_upper_116, ← previous_lower_116]
  exact Section4Integration.LinearIndependentTransitions.Stage116.bounds_false

theorem bounds_116_true : boundsCheck capacity scale 245 upper_115 lower_115 true = true := by
  rw [← previous_upper_116, ← previous_lower_116]
  exact Section4Integration.LinearIndependentTransitions.Stage116.bounds_true

theorem step_116 : ∀ b k,
    tableStep capacity scale 116 (binData 416 116) (table capacity upper_115 lower_115) b k ≤
      table capacity upper_116 lower_116 b k := by
  rw [← previous_upper_116, ← previous_lower_116]
  exact Section4Integration.LinearIndependentTransitions.Stage116.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_116 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 116) ≤
      (table capacity upper_116 lower_116 b k : ℝ)/scale := by
  have hd := inputs_actual 416 116 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_115 lower_115 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 245 upper_115 lower_115
      (by decide) (by decide) bounds_116_false bounds_116_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 116 (by decide) scale
    (by decide) (binData 416 116) hd (table capacity upper_115 lower_115)
    (stagePrimes (binData 416) 115) (positive_stage 115 (by decide)) hn gap_115 b k
  have hc : (tableStep capacity scale 116 (binData 416 116)
      (table capacity upper_115 lower_115) b k : ℝ) ≤
        (table capacity upper_116 lower_116 b k : ℝ) := by exact_mod_cast step_116 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_117 : Row := Section4Integration.LinearIndependentTransitions.Stage117.upper
def lower_117 : Row := Section4Integration.LinearIndependentTransitions.Stage117.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_117 : Section4Integration.LinearIndependentTransitions.Stage117.previous_upper = upper_116 := rfl
theorem previous_lower_117 : Section4Integration.LinearIndependentTransitions.Stage117.previous_lower = lower_116 := rfl

theorem bounds_117_false : boundsCheck capacity scale 247 upper_116 lower_116 false = true := by
  rw [← previous_upper_117, ← previous_lower_117]
  exact Section4Integration.LinearIndependentTransitions.Stage117.bounds_false

theorem bounds_117_true : boundsCheck capacity scale 247 upper_116 lower_116 true = true := by
  rw [← previous_upper_117, ← previous_lower_117]
  exact Section4Integration.LinearIndependentTransitions.Stage117.bounds_true

theorem step_117 : ∀ b k,
    tableStep capacity scale 117 (binData 416 117) (table capacity upper_116 lower_116) b k ≤
      table capacity upper_117 lower_117 b k := by
  rw [← previous_upper_117, ← previous_lower_117]
  exact Section4Integration.LinearIndependentTransitions.Stage117.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_117 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 117) ≤
      (table capacity upper_117 lower_117 b k : ℝ)/scale := by
  have hd := inputs_actual 416 117 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_116 lower_116 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 247 upper_116 lower_116
      (by decide) (by decide) bounds_117_false bounds_117_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 117 (by decide) scale
    (by decide) (binData 416 117) hd (table capacity upper_116 lower_116)
    (stagePrimes (binData 416) 116) (positive_stage 116 (by decide)) hn gap_116 b k
  have hc : (tableStep capacity scale 117 (binData 416 117)
      (table capacity upper_116 lower_116) b k : ℝ) ≤
        (table capacity upper_117 lower_117 b k : ℝ) := by exact_mod_cast step_117 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_118 : Row := Section4Integration.LinearIndependentTransitions.Stage118.upper
def lower_118 : Row := Section4Integration.LinearIndependentTransitions.Stage118.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_118 : Section4Integration.LinearIndependentTransitions.Stage118.previous_upper = upper_117 := rfl
theorem previous_lower_118 : Section4Integration.LinearIndependentTransitions.Stage118.previous_lower = lower_117 := rfl

theorem bounds_118_false : boundsCheck capacity scale 249 upper_117 lower_117 false = true := by
  rw [← previous_upper_118, ← previous_lower_118]
  exact Section4Integration.LinearIndependentTransitions.Stage118.bounds_false

theorem bounds_118_true : boundsCheck capacity scale 249 upper_117 lower_117 true = true := by
  rw [← previous_upper_118, ← previous_lower_118]
  exact Section4Integration.LinearIndependentTransitions.Stage118.bounds_true

theorem step_118 : ∀ b k,
    tableStep capacity scale 118 (binData 416 118) (table capacity upper_117 lower_117) b k ≤
      table capacity upper_118 lower_118 b k := by
  rw [← previous_upper_118, ← previous_lower_118]
  exact Section4Integration.LinearIndependentTransitions.Stage118.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_118 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 118) ≤
      (table capacity upper_118 lower_118 b k : ℝ)/scale := by
  have hd := inputs_actual 416 118 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_117 lower_117 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 249 upper_117 lower_117
      (by decide) (by decide) bounds_118_false bounds_118_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 118 (by decide) scale
    (by decide) (binData 416 118) hd (table capacity upper_117 lower_117)
    (stagePrimes (binData 416) 117) (positive_stage 117 (by decide)) hn gap_117 b k
  have hc : (tableStep capacity scale 118 (binData 416 118)
      (table capacity upper_117 lower_117) b k : ℝ) ≤
        (table capacity upper_118 lower_118 b k : ℝ) := by exact_mod_cast step_118 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_119 : Row := Section4Integration.LinearIndependentTransitions.Stage119.upper
def lower_119 : Row := Section4Integration.LinearIndependentTransitions.Stage119.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_119 : Section4Integration.LinearIndependentTransitions.Stage119.previous_upper = upper_118 := rfl
theorem previous_lower_119 : Section4Integration.LinearIndependentTransitions.Stage119.previous_lower = lower_118 := rfl

theorem bounds_119_false : boundsCheck capacity scale 251 upper_118 lower_118 false = true := by
  rw [← previous_upper_119, ← previous_lower_119]
  exact Section4Integration.LinearIndependentTransitions.Stage119.bounds_false

theorem bounds_119_true : boundsCheck capacity scale 251 upper_118 lower_118 true = true := by
  rw [← previous_upper_119, ← previous_lower_119]
  exact Section4Integration.LinearIndependentTransitions.Stage119.bounds_true

theorem step_119 : ∀ b k,
    tableStep capacity scale 119 (binData 416 119) (table capacity upper_118 lower_118) b k ≤
      table capacity upper_119 lower_119 b k := by
  rw [← previous_upper_119, ← previous_lower_119]
  exact Section4Integration.LinearIndependentTransitions.Stage119.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_119 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 119) ≤
      (table capacity upper_119 lower_119 b k : ℝ)/scale := by
  have hd := inputs_actual 416 119 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_118 lower_118 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 251 upper_118 lower_118
      (by decide) (by decide) bounds_119_false bounds_119_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 119 (by decide) scale
    (by decide) (binData 416 119) hd (table capacity upper_118 lower_118)
    (stagePrimes (binData 416) 118) (positive_stage 118 (by decide)) hn gap_118 b k
  have hc : (tableStep capacity scale 119 (binData 416 119)
      (table capacity upper_118 lower_118) b k : ℝ) ≤
        (table capacity upper_119 lower_119 b k : ℝ) := by exact_mod_cast step_119 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_120 : Row := Section4Integration.LinearIndependentTransitions.Stage120.upper
def lower_120 : Row := Section4Integration.LinearIndependentTransitions.Stage120.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_120 : Section4Integration.LinearIndependentTransitions.Stage120.previous_upper = upper_119 := rfl
theorem previous_lower_120 : Section4Integration.LinearIndependentTransitions.Stage120.previous_lower = lower_119 := rfl

theorem bounds_120_false : boundsCheck capacity scale 253 upper_119 lower_119 false = true := by
  rw [← previous_upper_120, ← previous_lower_120]
  exact Section4Integration.LinearIndependentTransitions.Stage120.bounds_false

theorem bounds_120_true : boundsCheck capacity scale 253 upper_119 lower_119 true = true := by
  rw [← previous_upper_120, ← previous_lower_120]
  exact Section4Integration.LinearIndependentTransitions.Stage120.bounds_true

theorem step_120 : ∀ b k,
    tableStep capacity scale 120 (binData 416 120) (table capacity upper_119 lower_119) b k ≤
      table capacity upper_120 lower_120 b k := by
  rw [← previous_upper_120, ← previous_lower_120]
  exact Section4Integration.LinearIndependentTransitions.Stage120.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_120 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 120) ≤
      (table capacity upper_120 lower_120 b k : ℝ)/scale := by
  have hd := inputs_actual 416 120 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_119 lower_119 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 253 upper_119 lower_119
      (by decide) (by decide) bounds_120_false bounds_120_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 120 (by decide) scale
    (by decide) (binData 416 120) hd (table capacity upper_119 lower_119)
    (stagePrimes (binData 416) 119) (positive_stage 119 (by decide)) hn gap_119 b k
  have hc : (tableStep capacity scale 120 (binData 416 120)
      (table capacity upper_119 lower_119) b k : ℝ) ≤
        (table capacity upper_120 lower_120 b k : ℝ) := by exact_mod_cast step_120 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_121 : Row := Section4Integration.LinearIndependentTransitions.Stage121.upper
def lower_121 : Row := Section4Integration.LinearIndependentTransitions.Stage121.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_121 : Section4Integration.LinearIndependentTransitions.Stage121.previous_upper = upper_120 := rfl
theorem previous_lower_121 : Section4Integration.LinearIndependentTransitions.Stage121.previous_lower = lower_120 := rfl

theorem bounds_121_false : boundsCheck capacity scale 255 upper_120 lower_120 false = true := by
  rw [← previous_upper_121, ← previous_lower_121]
  exact Section4Integration.LinearIndependentTransitions.Stage121.bounds_false

theorem bounds_121_true : boundsCheck capacity scale 255 upper_120 lower_120 true = true := by
  rw [← previous_upper_121, ← previous_lower_121]
  exact Section4Integration.LinearIndependentTransitions.Stage121.bounds_true

theorem step_121 : ∀ b k,
    tableStep capacity scale 121 (binData 416 121) (table capacity upper_120 lower_120) b k ≤
      table capacity upper_121 lower_121 b k := by
  rw [← previous_upper_121, ← previous_lower_121]
  exact Section4Integration.LinearIndependentTransitions.Stage121.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_121 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 121) ≤
      (table capacity upper_121 lower_121 b k : ℝ)/scale := by
  have hd := inputs_actual 416 121 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_120 lower_120 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 255 upper_120 lower_120
      (by decide) (by decide) bounds_121_false bounds_121_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 121 (by decide) scale
    (by decide) (binData 416 121) hd (table capacity upper_120 lower_120)
    (stagePrimes (binData 416) 120) (positive_stage 120 (by decide)) hn gap_120 b k
  have hc : (tableStep capacity scale 121 (binData 416 121)
      (table capacity upper_120 lower_120) b k : ℝ) ≤
        (table capacity upper_121 lower_121 b k : ℝ) := by exact_mod_cast step_121 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_122 : Row := Section4Integration.LinearIndependentTransitions.Stage122.upper
def lower_122 : Row := Section4Integration.LinearIndependentTransitions.Stage122.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_122 : Section4Integration.LinearIndependentTransitions.Stage122.previous_upper = upper_121 := rfl
theorem previous_lower_122 : Section4Integration.LinearIndependentTransitions.Stage122.previous_lower = lower_121 := rfl

theorem bounds_122_false : boundsCheck capacity scale 258 upper_121 lower_121 false = true := by
  rw [← previous_upper_122, ← previous_lower_122]
  exact Section4Integration.LinearIndependentTransitions.Stage122.bounds_false

theorem bounds_122_true : boundsCheck capacity scale 258 upper_121 lower_121 true = true := by
  rw [← previous_upper_122, ← previous_lower_122]
  exact Section4Integration.LinearIndependentTransitions.Stage122.bounds_true

theorem step_122 : ∀ b k,
    tableStep capacity scale 122 (binData 416 122) (table capacity upper_121 lower_121) b k ≤
      table capacity upper_122 lower_122 b k := by
  rw [← previous_upper_122, ← previous_lower_122]
  exact Section4Integration.LinearIndependentTransitions.Stage122.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_122 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 122) ≤
      (table capacity upper_122 lower_122 b k : ℝ)/scale := by
  have hd := inputs_actual 416 122 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_121 lower_121 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 258 upper_121 lower_121
      (by decide) (by decide) bounds_122_false bounds_122_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 122 (by decide) scale
    (by decide) (binData 416 122) hd (table capacity upper_121 lower_121)
    (stagePrimes (binData 416) 121) (positive_stage 121 (by decide)) hn gap_121 b k
  have hc : (tableStep capacity scale 122 (binData 416 122)
      (table capacity upper_121 lower_121) b k : ℝ) ≤
        (table capacity upper_122 lower_122 b k : ℝ) := by exact_mod_cast step_122 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_123 : Row := Section4Integration.LinearIndependentTransitions.Stage123.upper
def lower_123 : Row := Section4Integration.LinearIndependentTransitions.Stage123.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_123 : Section4Integration.LinearIndependentTransitions.Stage123.previous_upper = upper_122 := rfl
theorem previous_lower_123 : Section4Integration.LinearIndependentTransitions.Stage123.previous_lower = lower_122 := rfl

theorem bounds_123_false : boundsCheck capacity scale 260 upper_122 lower_122 false = true := by
  rw [← previous_upper_123, ← previous_lower_123]
  exact Section4Integration.LinearIndependentTransitions.Stage123.bounds_false

theorem bounds_123_true : boundsCheck capacity scale 260 upper_122 lower_122 true = true := by
  rw [← previous_upper_123, ← previous_lower_123]
  exact Section4Integration.LinearIndependentTransitions.Stage123.bounds_true

theorem step_123 : ∀ b k,
    tableStep capacity scale 123 (binData 416 123) (table capacity upper_122 lower_122) b k ≤
      table capacity upper_123 lower_123 b k := by
  rw [← previous_upper_123, ← previous_lower_123]
  exact Section4Integration.LinearIndependentTransitions.Stage123.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_123 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 123) ≤
      (table capacity upper_123 lower_123 b k : ℝ)/scale := by
  have hd := inputs_actual 416 123 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_122 lower_122 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 260 upper_122 lower_122
      (by decide) (by decide) bounds_123_false bounds_123_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 123 (by decide) scale
    (by decide) (binData 416 123) hd (table capacity upper_122 lower_122)
    (stagePrimes (binData 416) 122) (positive_stage 122 (by decide)) hn gap_122 b k
  have hc : (tableStep capacity scale 123 (binData 416 123)
      (table capacity upper_122 lower_122) b k : ℝ) ≤
        (table capacity upper_123 lower_123 b k : ℝ) := by exact_mod_cast step_123 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_124 : Row := Section4Integration.LinearIndependentTransitions.Stage124.upper
def lower_124 : Row := Section4Integration.LinearIndependentTransitions.Stage124.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_124 : Section4Integration.LinearIndependentTransitions.Stage124.previous_upper = upper_123 := rfl
theorem previous_lower_124 : Section4Integration.LinearIndependentTransitions.Stage124.previous_lower = lower_123 := rfl

theorem bounds_124_false : boundsCheck capacity scale 262 upper_123 lower_123 false = true := by
  rw [← previous_upper_124, ← previous_lower_124]
  exact Section4Integration.LinearIndependentTransitions.Stage124.bounds_false

theorem bounds_124_true : boundsCheck capacity scale 262 upper_123 lower_123 true = true := by
  rw [← previous_upper_124, ← previous_lower_124]
  exact Section4Integration.LinearIndependentTransitions.Stage124.bounds_true

theorem step_124 : ∀ b k,
    tableStep capacity scale 124 (binData 416 124) (table capacity upper_123 lower_123) b k ≤
      table capacity upper_124 lower_124 b k := by
  rw [← previous_upper_124, ← previous_lower_124]
  exact Section4Integration.LinearIndependentTransitions.Stage124.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_124 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 124) ≤
      (table capacity upper_124 lower_124 b k : ℝ)/scale := by
  have hd := inputs_actual 416 124 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_123 lower_123 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 262 upper_123 lower_123
      (by decide) (by decide) bounds_124_false bounds_124_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 124 (by decide) scale
    (by decide) (binData 416 124) hd (table capacity upper_123 lower_123)
    (stagePrimes (binData 416) 123) (positive_stage 123 (by decide)) hn gap_123 b k
  have hc : (tableStep capacity scale 124 (binData 416 124)
      (table capacity upper_123 lower_123) b k : ℝ) ≤
        (table capacity upper_124 lower_124 b k : ℝ) := by exact_mod_cast step_124 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_125 : Row := Section4Integration.LinearIndependentTransitions.Stage125.upper
def lower_125 : Row := Section4Integration.LinearIndependentTransitions.Stage125.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_125 : Section4Integration.LinearIndependentTransitions.Stage125.previous_upper = upper_124 := rfl
theorem previous_lower_125 : Section4Integration.LinearIndependentTransitions.Stage125.previous_lower = lower_124 := rfl

theorem bounds_125_false : boundsCheck capacity scale 264 upper_124 lower_124 false = true := by
  rw [← previous_upper_125, ← previous_lower_125]
  exact Section4Integration.LinearIndependentTransitions.Stage125.bounds_false

theorem bounds_125_true : boundsCheck capacity scale 264 upper_124 lower_124 true = true := by
  rw [← previous_upper_125, ← previous_lower_125]
  exact Section4Integration.LinearIndependentTransitions.Stage125.bounds_true

theorem step_125 : ∀ b k,
    tableStep capacity scale 125 (binData 416 125) (table capacity upper_124 lower_124) b k ≤
      table capacity upper_125 lower_125 b k := by
  rw [← previous_upper_125, ← previous_lower_125]
  exact Section4Integration.LinearIndependentTransitions.Stage125.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_125 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 125) ≤
      (table capacity upper_125 lower_125 b k : ℝ)/scale := by
  have hd := inputs_actual 416 125 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_124 lower_124 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 264 upper_124 lower_124
      (by decide) (by decide) bounds_125_false bounds_125_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 125 (by decide) scale
    (by decide) (binData 416 125) hd (table capacity upper_124 lower_124)
    (stagePrimes (binData 416) 124) (positive_stage 124 (by decide)) hn gap_124 b k
  have hc : (tableStep capacity scale 125 (binData 416 125)
      (table capacity upper_124 lower_124) b k : ℝ) ≤
        (table capacity upper_125 lower_125 b k : ℝ) := by exact_mod_cast step_125 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_126 : Row := Section4Integration.LinearIndependentTransitions.Stage126.upper
def lower_126 : Row := Section4Integration.LinearIndependentTransitions.Stage126.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_126 : Section4Integration.LinearIndependentTransitions.Stage126.previous_upper = upper_125 := rfl
theorem previous_lower_126 : Section4Integration.LinearIndependentTransitions.Stage126.previous_lower = lower_125 := rfl

theorem bounds_126_false : boundsCheck capacity scale 266 upper_125 lower_125 false = true := by
  rw [← previous_upper_126, ← previous_lower_126]
  exact Section4Integration.LinearIndependentTransitions.Stage126.bounds_false

theorem bounds_126_true : boundsCheck capacity scale 266 upper_125 lower_125 true = true := by
  rw [← previous_upper_126, ← previous_lower_126]
  exact Section4Integration.LinearIndependentTransitions.Stage126.bounds_true

theorem step_126 : ∀ b k,
    tableStep capacity scale 126 (binData 416 126) (table capacity upper_125 lower_125) b k ≤
      table capacity upper_126 lower_126 b k := by
  rw [← previous_upper_126, ← previous_lower_126]
  exact Section4Integration.LinearIndependentTransitions.Stage126.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_126 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 126) ≤
      (table capacity upper_126 lower_126 b k : ℝ)/scale := by
  have hd := inputs_actual 416 126 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_125 lower_125 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 266 upper_125 lower_125
      (by decide) (by decide) bounds_126_false bounds_126_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 126 (by decide) scale
    (by decide) (binData 416 126) hd (table capacity upper_125 lower_125)
    (stagePrimes (binData 416) 125) (positive_stage 125 (by decide)) hn gap_125 b k
  have hc : (tableStep capacity scale 126 (binData 416 126)
      (table capacity upper_125 lower_125) b k : ℝ) ≤
        (table capacity upper_126 lower_126 b k : ℝ) := by exact_mod_cast step_126 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_127 : Row := Section4Integration.LinearIndependentTransitions.Stage127.upper
def lower_127 : Row := Section4Integration.LinearIndependentTransitions.Stage127.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_127 : Section4Integration.LinearIndependentTransitions.Stage127.previous_upper = upper_126 := rfl
theorem previous_lower_127 : Section4Integration.LinearIndependentTransitions.Stage127.previous_lower = lower_126 := rfl

theorem bounds_127_false : boundsCheck capacity scale 268 upper_126 lower_126 false = true := by
  rw [← previous_upper_127, ← previous_lower_127]
  exact Section4Integration.LinearIndependentTransitions.Stage127.bounds_false

theorem bounds_127_true : boundsCheck capacity scale 268 upper_126 lower_126 true = true := by
  rw [← previous_upper_127, ← previous_lower_127]
  exact Section4Integration.LinearIndependentTransitions.Stage127.bounds_true

theorem step_127 : ∀ b k,
    tableStep capacity scale 127 (binData 416 127) (table capacity upper_126 lower_126) b k ≤
      table capacity upper_127 lower_127 b k := by
  rw [← previous_upper_127, ← previous_lower_127]
  exact Section4Integration.LinearIndependentTransitions.Stage127.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_127 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 127) ≤
      (table capacity upper_127 lower_127 b k : ℝ)/scale := by
  have hd := inputs_actual 416 127 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_126 lower_126 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 268 upper_126 lower_126
      (by decide) (by decide) bounds_127_false bounds_127_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 127 (by decide) scale
    (by decide) (binData 416 127) hd (table capacity upper_126 lower_126)
    (stagePrimes (binData 416) 126) (positive_stage 126 (by decide)) hn gap_126 b k
  have hc : (tableStep capacity scale 127 (binData 416 127)
      (table capacity upper_126 lower_126) b k : ℝ) ≤
        (table capacity upper_127 lower_127 b k : ℝ) := by exact_mod_cast step_127 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_128 : Row := Section4Integration.LinearIndependentTransitions.Stage128.upper
def lower_128 : Row := Section4Integration.LinearIndependentTransitions.Stage128.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_128 : Section4Integration.LinearIndependentTransitions.Stage128.previous_upper = upper_127 := rfl
theorem previous_lower_128 : Section4Integration.LinearIndependentTransitions.Stage128.previous_lower = lower_127 := rfl

theorem bounds_128_false : boundsCheck capacity scale 270 upper_127 lower_127 false = true := by
  rw [← previous_upper_128, ← previous_lower_128]
  exact Section4Integration.LinearIndependentTransitions.Stage128.bounds_false

theorem bounds_128_true : boundsCheck capacity scale 270 upper_127 lower_127 true = true := by
  rw [← previous_upper_128, ← previous_lower_128]
  exact Section4Integration.LinearIndependentTransitions.Stage128.bounds_true

theorem step_128 : ∀ b k,
    tableStep capacity scale 128 (binData 416 128) (table capacity upper_127 lower_127) b k ≤
      table capacity upper_128 lower_128 b k := by
  rw [← previous_upper_128, ← previous_lower_128]
  exact Section4Integration.LinearIndependentTransitions.Stage128.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_128 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 128) ≤
      (table capacity upper_128 lower_128 b k : ℝ)/scale := by
  have hd := inputs_actual 416 128 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_127 lower_127 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 270 upper_127 lower_127
      (by decide) (by decide) bounds_128_false bounds_128_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 128 (by decide) scale
    (by decide) (binData 416 128) hd (table capacity upper_127 lower_127)
    (stagePrimes (binData 416) 127) (positive_stage 127 (by decide)) hn gap_127 b k
  have hc : (tableStep capacity scale 128 (binData 416 128)
      (table capacity upper_127 lower_127) b k : ℝ) ≤
        (table capacity upper_128 lower_128 b k : ℝ) := by exact_mod_cast step_128 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

theorem row_128_false_2173 : table capacity upper_128 lower_128 false ⟨2173, by decide⟩ = 9605432 := by
  decide +kernel

theorem gap_128_false_2173 :
    normalizedGap (logCost 1) primeDensity false 2173 (stagePrimes (binData 416) 128) ≤
      (9605432 : ℝ) / 1000000000000 := by
  have h := gap_128 false ⟨2173, by decide⟩
  rw [row_128_false_2173] at h
  exact h

theorem row_128_true_2173 : table capacity upper_128 lower_128 true ⟨2173, by decide⟩ = 9605432 := by
  decide +kernel

theorem gap_128_true_2173 :
    normalizedGap (logCost 1) primeDensity true 2173 (stagePrimes (binData 416) 128) ≤
      (9605432 : ℝ) / 1000000000000 := by
  have h := gap_128 true ⟨2173, by decide⟩
  rw [row_128_true_2173] at h
  exact h

end
end Section4Integration.LinearProductionGap
