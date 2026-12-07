import Section4Integration.LinearProductionPrefix128
import Section4Integration.LinearIndependentTransition129
import Section4Integration.LinearIndependentTransition130
import Section4Integration.LinearIndependentTransition131
import Section4Integration.LinearIndependentTransition132
import Section4Integration.LinearIndependentTransition133
import Section4Integration.LinearIndependentTransition134
import Section4Integration.LinearIndependentTransition135
import Section4Integration.LinearIndependentTransition136
import Section4Integration.LinearIndependentTransition137
import Section4Integration.LinearIndependentTransition138
import Section4Integration.LinearIndependentTransition139
import Section4Integration.LinearIndependentTransition140
import Section4Integration.LinearIndependentTransition141
import Section4Integration.LinearIndependentTransition142
import Section4Integration.LinearIndependentTransition143
import Section4Integration.LinearIndependentTransition144
import Section4Integration.LinearIndependentTransition145
import Section4Integration.LinearIndependentTransition146
import Section4Integration.LinearIndependentTransition147
import Section4Integration.LinearIndependentTransition148
import Section4Integration.LinearIndependentTransition149
import Section4Integration.LinearIndependentTransition150
import Section4Integration.LinearIndependentTransition151
import Section4Integration.LinearIndependentTransition152
import Section4Integration.LinearIndependentTransition153
import Section4Integration.LinearIndependentTransition154
import Section4Integration.LinearIndependentTransition155
import Section4Integration.LinearIndependentTransition156
import Section4Integration.LinearIndependentTransition157
import Section4Integration.LinearIndependentTransition158
import Section4Integration.LinearIndependentTransition159
import Section4Integration.LinearIndependentTransition160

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

def upper_129 : Row := Section4Integration.LinearIndependentTransitions.Stage129.upper
def lower_129 : Row := Section4Integration.LinearIndependentTransitions.Stage129.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_129 : Section4Integration.LinearIndependentTransitions.Stage129.previous_upper = upper_128 := rfl
theorem previous_lower_129 : Section4Integration.LinearIndependentTransitions.Stage129.previous_lower = lower_128 := rfl

theorem bounds_129_false : boundsCheck capacity scale 272 upper_128 lower_128 false = true := by
  rw [← previous_upper_129, ← previous_lower_129]
  exact Section4Integration.LinearIndependentTransitions.Stage129.bounds_false

theorem bounds_129_true : boundsCheck capacity scale 272 upper_128 lower_128 true = true := by
  rw [← previous_upper_129, ← previous_lower_129]
  exact Section4Integration.LinearIndependentTransitions.Stage129.bounds_true

theorem step_129 : ∀ b k,
    tableStep capacity scale 129 (binData 416 129) (table capacity upper_128 lower_128) b k ≤
      table capacity upper_129 lower_129 b k := by
  rw [← previous_upper_129, ← previous_lower_129]
  exact Section4Integration.LinearIndependentTransitions.Stage129.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_129 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 129) ≤
      (table capacity upper_129 lower_129 b k : ℝ)/scale := by
  have hd := inputs_actual 416 129 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_128 lower_128 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 272 upper_128 lower_128
      (by decide) (by decide) bounds_129_false bounds_129_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 129 (by decide) scale
    (by decide) (binData 416 129) hd (table capacity upper_128 lower_128)
    (stagePrimes (binData 416) 128) (positive_stage 128 (by decide)) hn gap_128 b k
  have hc : (tableStep capacity scale 129 (binData 416 129)
      (table capacity upper_128 lower_128) b k : ℝ) ≤
        (table capacity upper_129 lower_129 b k : ℝ) := by exact_mod_cast step_129 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_130 : Row := Section4Integration.LinearIndependentTransitions.Stage130.upper
def lower_130 : Row := Section4Integration.LinearIndependentTransitions.Stage130.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_130 : Section4Integration.LinearIndependentTransitions.Stage130.previous_upper = upper_129 := rfl
theorem previous_lower_130 : Section4Integration.LinearIndependentTransitions.Stage130.previous_lower = lower_129 := rfl

theorem bounds_130_false : boundsCheck capacity scale 275 upper_129 lower_129 false = true := by
  rw [← previous_upper_130, ← previous_lower_130]
  exact Section4Integration.LinearIndependentTransitions.Stage130.bounds_false

theorem bounds_130_true : boundsCheck capacity scale 275 upper_129 lower_129 true = true := by
  rw [← previous_upper_130, ← previous_lower_130]
  exact Section4Integration.LinearIndependentTransitions.Stage130.bounds_true

theorem step_130 : ∀ b k,
    tableStep capacity scale 130 (binData 416 130) (table capacity upper_129 lower_129) b k ≤
      table capacity upper_130 lower_130 b k := by
  rw [← previous_upper_130, ← previous_lower_130]
  exact Section4Integration.LinearIndependentTransitions.Stage130.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_130 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 130) ≤
      (table capacity upper_130 lower_130 b k : ℝ)/scale := by
  have hd := inputs_actual 416 130 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_129 lower_129 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 275 upper_129 lower_129
      (by decide) (by decide) bounds_130_false bounds_130_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 130 (by decide) scale
    (by decide) (binData 416 130) hd (table capacity upper_129 lower_129)
    (stagePrimes (binData 416) 129) (positive_stage 129 (by decide)) hn gap_129 b k
  have hc : (tableStep capacity scale 130 (binData 416 130)
      (table capacity upper_129 lower_129) b k : ℝ) ≤
        (table capacity upper_130 lower_130 b k : ℝ) := by exact_mod_cast step_130 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_131 : Row := Section4Integration.LinearIndependentTransitions.Stage131.upper
def lower_131 : Row := Section4Integration.LinearIndependentTransitions.Stage131.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_131 : Section4Integration.LinearIndependentTransitions.Stage131.previous_upper = upper_130 := rfl
theorem previous_lower_131 : Section4Integration.LinearIndependentTransitions.Stage131.previous_lower = lower_130 := rfl

theorem bounds_131_false : boundsCheck capacity scale 277 upper_130 lower_130 false = true := by
  rw [← previous_upper_131, ← previous_lower_131]
  exact Section4Integration.LinearIndependentTransitions.Stage131.bounds_false

theorem bounds_131_true : boundsCheck capacity scale 277 upper_130 lower_130 true = true := by
  rw [← previous_upper_131, ← previous_lower_131]
  exact Section4Integration.LinearIndependentTransitions.Stage131.bounds_true

theorem step_131 : ∀ b k,
    tableStep capacity scale 131 (binData 416 131) (table capacity upper_130 lower_130) b k ≤
      table capacity upper_131 lower_131 b k := by
  rw [← previous_upper_131, ← previous_lower_131]
  exact Section4Integration.LinearIndependentTransitions.Stage131.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_131 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 131) ≤
      (table capacity upper_131 lower_131 b k : ℝ)/scale := by
  have hd := inputs_actual 416 131 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_130 lower_130 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 277 upper_130 lower_130
      (by decide) (by decide) bounds_131_false bounds_131_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 131 (by decide) scale
    (by decide) (binData 416 131) hd (table capacity upper_130 lower_130)
    (stagePrimes (binData 416) 130) (positive_stage 130 (by decide)) hn gap_130 b k
  have hc : (tableStep capacity scale 131 (binData 416 131)
      (table capacity upper_130 lower_130) b k : ℝ) ≤
        (table capacity upper_131 lower_131 b k : ℝ) := by exact_mod_cast step_131 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_132 : Row := Section4Integration.LinearIndependentTransitions.Stage132.upper
def lower_132 : Row := Section4Integration.LinearIndependentTransitions.Stage132.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_132 : Section4Integration.LinearIndependentTransitions.Stage132.previous_upper = upper_131 := rfl
theorem previous_lower_132 : Section4Integration.LinearIndependentTransitions.Stage132.previous_lower = lower_131 := rfl

theorem bounds_132_false : boundsCheck capacity scale 279 upper_131 lower_131 false = true := by
  rw [← previous_upper_132, ← previous_lower_132]
  exact Section4Integration.LinearIndependentTransitions.Stage132.bounds_false

theorem bounds_132_true : boundsCheck capacity scale 279 upper_131 lower_131 true = true := by
  rw [← previous_upper_132, ← previous_lower_132]
  exact Section4Integration.LinearIndependentTransitions.Stage132.bounds_true

theorem step_132 : ∀ b k,
    tableStep capacity scale 132 (binData 416 132) (table capacity upper_131 lower_131) b k ≤
      table capacity upper_132 lower_132 b k := by
  rw [← previous_upper_132, ← previous_lower_132]
  exact Section4Integration.LinearIndependentTransitions.Stage132.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_132 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 132) ≤
      (table capacity upper_132 lower_132 b k : ℝ)/scale := by
  have hd := inputs_actual 416 132 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_131 lower_131 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 279 upper_131 lower_131
      (by decide) (by decide) bounds_132_false bounds_132_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 132 (by decide) scale
    (by decide) (binData 416 132) hd (table capacity upper_131 lower_131)
    (stagePrimes (binData 416) 131) (positive_stage 131 (by decide)) hn gap_131 b k
  have hc : (tableStep capacity scale 132 (binData 416 132)
      (table capacity upper_131 lower_131) b k : ℝ) ≤
        (table capacity upper_132 lower_132 b k : ℝ) := by exact_mod_cast step_132 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_133 : Row := Section4Integration.LinearIndependentTransitions.Stage133.upper
def lower_133 : Row := Section4Integration.LinearIndependentTransitions.Stage133.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_133 : Section4Integration.LinearIndependentTransitions.Stage133.previous_upper = upper_132 := rfl
theorem previous_lower_133 : Section4Integration.LinearIndependentTransitions.Stage133.previous_lower = lower_132 := rfl

theorem bounds_133_false : boundsCheck capacity scale 281 upper_132 lower_132 false = true := by
  rw [← previous_upper_133, ← previous_lower_133]
  exact Section4Integration.LinearIndependentTransitions.Stage133.bounds_false

theorem bounds_133_true : boundsCheck capacity scale 281 upper_132 lower_132 true = true := by
  rw [← previous_upper_133, ← previous_lower_133]
  exact Section4Integration.LinearIndependentTransitions.Stage133.bounds_true

theorem step_133 : ∀ b k,
    tableStep capacity scale 133 (binData 416 133) (table capacity upper_132 lower_132) b k ≤
      table capacity upper_133 lower_133 b k := by
  rw [← previous_upper_133, ← previous_lower_133]
  exact Section4Integration.LinearIndependentTransitions.Stage133.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_133 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 133) ≤
      (table capacity upper_133 lower_133 b k : ℝ)/scale := by
  have hd := inputs_actual 416 133 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_132 lower_132 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 281 upper_132 lower_132
      (by decide) (by decide) bounds_133_false bounds_133_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 133 (by decide) scale
    (by decide) (binData 416 133) hd (table capacity upper_132 lower_132)
    (stagePrimes (binData 416) 132) (positive_stage 132 (by decide)) hn gap_132 b k
  have hc : (tableStep capacity scale 133 (binData 416 133)
      (table capacity upper_132 lower_132) b k : ℝ) ≤
        (table capacity upper_133 lower_133 b k : ℝ) := by exact_mod_cast step_133 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_134 : Row := Section4Integration.LinearIndependentTransitions.Stage134.upper
def lower_134 : Row := Section4Integration.LinearIndependentTransitions.Stage134.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_134 : Section4Integration.LinearIndependentTransitions.Stage134.previous_upper = upper_133 := rfl
theorem previous_lower_134 : Section4Integration.LinearIndependentTransitions.Stage134.previous_lower = lower_133 := rfl

theorem bounds_134_false : boundsCheck capacity scale 283 upper_133 lower_133 false = true := by
  rw [← previous_upper_134, ← previous_lower_134]
  exact Section4Integration.LinearIndependentTransitions.Stage134.bounds_false

theorem bounds_134_true : boundsCheck capacity scale 283 upper_133 lower_133 true = true := by
  rw [← previous_upper_134, ← previous_lower_134]
  exact Section4Integration.LinearIndependentTransitions.Stage134.bounds_true

theorem step_134 : ∀ b k,
    tableStep capacity scale 134 (binData 416 134) (table capacity upper_133 lower_133) b k ≤
      table capacity upper_134 lower_134 b k := by
  rw [← previous_upper_134, ← previous_lower_134]
  exact Section4Integration.LinearIndependentTransitions.Stage134.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_134 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 134) ≤
      (table capacity upper_134 lower_134 b k : ℝ)/scale := by
  have hd := inputs_actual 416 134 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_133 lower_133 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 283 upper_133 lower_133
      (by decide) (by decide) bounds_134_false bounds_134_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 134 (by decide) scale
    (by decide) (binData 416 134) hd (table capacity upper_133 lower_133)
    (stagePrimes (binData 416) 133) (positive_stage 133 (by decide)) hn gap_133 b k
  have hc : (tableStep capacity scale 134 (binData 416 134)
      (table capacity upper_133 lower_133) b k : ℝ) ≤
        (table capacity upper_134 lower_134 b k : ℝ) := by exact_mod_cast step_134 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_135 : Row := Section4Integration.LinearIndependentTransitions.Stage135.upper
def lower_135 : Row := Section4Integration.LinearIndependentTransitions.Stage135.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_135 : Section4Integration.LinearIndependentTransitions.Stage135.previous_upper = upper_134 := rfl
theorem previous_lower_135 : Section4Integration.LinearIndependentTransitions.Stage135.previous_lower = lower_134 := rfl

theorem bounds_135_false : boundsCheck capacity scale 285 upper_134 lower_134 false = true := by
  rw [← previous_upper_135, ← previous_lower_135]
  exact Section4Integration.LinearIndependentTransitions.Stage135.bounds_false

theorem bounds_135_true : boundsCheck capacity scale 285 upper_134 lower_134 true = true := by
  rw [← previous_upper_135, ← previous_lower_135]
  exact Section4Integration.LinearIndependentTransitions.Stage135.bounds_true

theorem step_135 : ∀ b k,
    tableStep capacity scale 135 (binData 416 135) (table capacity upper_134 lower_134) b k ≤
      table capacity upper_135 lower_135 b k := by
  rw [← previous_upper_135, ← previous_lower_135]
  exact Section4Integration.LinearIndependentTransitions.Stage135.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_135 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 135) ≤
      (table capacity upper_135 lower_135 b k : ℝ)/scale := by
  have hd := inputs_actual 416 135 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_134 lower_134 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 285 upper_134 lower_134
      (by decide) (by decide) bounds_135_false bounds_135_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 135 (by decide) scale
    (by decide) (binData 416 135) hd (table capacity upper_134 lower_134)
    (stagePrimes (binData 416) 134) (positive_stage 134 (by decide)) hn gap_134 b k
  have hc : (tableStep capacity scale 135 (binData 416 135)
      (table capacity upper_134 lower_134) b k : ℝ) ≤
        (table capacity upper_135 lower_135 b k : ℝ) := by exact_mod_cast step_135 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_136 : Row := Section4Integration.LinearIndependentTransitions.Stage136.upper
def lower_136 : Row := Section4Integration.LinearIndependentTransitions.Stage136.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_136 : Section4Integration.LinearIndependentTransitions.Stage136.previous_upper = upper_135 := rfl
theorem previous_lower_136 : Section4Integration.LinearIndependentTransitions.Stage136.previous_lower = lower_135 := rfl

theorem bounds_136_false : boundsCheck capacity scale 287 upper_135 lower_135 false = true := by
  rw [← previous_upper_136, ← previous_lower_136]
  exact Section4Integration.LinearIndependentTransitions.Stage136.bounds_false

theorem bounds_136_true : boundsCheck capacity scale 287 upper_135 lower_135 true = true := by
  rw [← previous_upper_136, ← previous_lower_136]
  exact Section4Integration.LinearIndependentTransitions.Stage136.bounds_true

theorem step_136 : ∀ b k,
    tableStep capacity scale 136 (binData 416 136) (table capacity upper_135 lower_135) b k ≤
      table capacity upper_136 lower_136 b k := by
  rw [← previous_upper_136, ← previous_lower_136]
  exact Section4Integration.LinearIndependentTransitions.Stage136.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_136 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 136) ≤
      (table capacity upper_136 lower_136 b k : ℝ)/scale := by
  have hd := inputs_actual 416 136 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_135 lower_135 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 287 upper_135 lower_135
      (by decide) (by decide) bounds_136_false bounds_136_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 136 (by decide) scale
    (by decide) (binData 416 136) hd (table capacity upper_135 lower_135)
    (stagePrimes (binData 416) 135) (positive_stage 135 (by decide)) hn gap_135 b k
  have hc : (tableStep capacity scale 136 (binData 416 136)
      (table capacity upper_135 lower_135) b k : ℝ) ≤
        (table capacity upper_136 lower_136 b k : ℝ) := by exact_mod_cast step_136 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_137 : Row := Section4Integration.LinearIndependentTransitions.Stage137.upper
def lower_137 : Row := Section4Integration.LinearIndependentTransitions.Stage137.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_137 : Section4Integration.LinearIndependentTransitions.Stage137.previous_upper = upper_136 := rfl
theorem previous_lower_137 : Section4Integration.LinearIndependentTransitions.Stage137.previous_lower = lower_136 := rfl

theorem bounds_137_false : boundsCheck capacity scale 289 upper_136 lower_136 false = true := by
  rw [← previous_upper_137, ← previous_lower_137]
  exact Section4Integration.LinearIndependentTransitions.Stage137.bounds_false

theorem bounds_137_true : boundsCheck capacity scale 289 upper_136 lower_136 true = true := by
  rw [← previous_upper_137, ← previous_lower_137]
  exact Section4Integration.LinearIndependentTransitions.Stage137.bounds_true

theorem step_137 : ∀ b k,
    tableStep capacity scale 137 (binData 416 137) (table capacity upper_136 lower_136) b k ≤
      table capacity upper_137 lower_137 b k := by
  rw [← previous_upper_137, ← previous_lower_137]
  exact Section4Integration.LinearIndependentTransitions.Stage137.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_137 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 137) ≤
      (table capacity upper_137 lower_137 b k : ℝ)/scale := by
  have hd := inputs_actual 416 137 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_136 lower_136 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 289 upper_136 lower_136
      (by decide) (by decide) bounds_137_false bounds_137_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 137 (by decide) scale
    (by decide) (binData 416 137) hd (table capacity upper_136 lower_136)
    (stagePrimes (binData 416) 136) (positive_stage 136 (by decide)) hn gap_136 b k
  have hc : (tableStep capacity scale 137 (binData 416 137)
      (table capacity upper_136 lower_136) b k : ℝ) ≤
        (table capacity upper_137 lower_137 b k : ℝ) := by exact_mod_cast step_137 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_138 : Row := Section4Integration.LinearIndependentTransitions.Stage138.upper
def lower_138 : Row := Section4Integration.LinearIndependentTransitions.Stage138.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_138 : Section4Integration.LinearIndependentTransitions.Stage138.previous_upper = upper_137 := rfl
theorem previous_lower_138 : Section4Integration.LinearIndependentTransitions.Stage138.previous_lower = lower_137 := rfl

theorem bounds_138_false : boundsCheck capacity scale 292 upper_137 lower_137 false = true := by
  rw [← previous_upper_138, ← previous_lower_138]
  exact Section4Integration.LinearIndependentTransitions.Stage138.bounds_false

theorem bounds_138_true : boundsCheck capacity scale 292 upper_137 lower_137 true = true := by
  rw [← previous_upper_138, ← previous_lower_138]
  exact Section4Integration.LinearIndependentTransitions.Stage138.bounds_true

theorem step_138 : ∀ b k,
    tableStep capacity scale 138 (binData 416 138) (table capacity upper_137 lower_137) b k ≤
      table capacity upper_138 lower_138 b k := by
  rw [← previous_upper_138, ← previous_lower_138]
  exact Section4Integration.LinearIndependentTransitions.Stage138.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_138 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 138) ≤
      (table capacity upper_138 lower_138 b k : ℝ)/scale := by
  have hd := inputs_actual 416 138 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_137 lower_137 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 292 upper_137 lower_137
      (by decide) (by decide) bounds_138_false bounds_138_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 138 (by decide) scale
    (by decide) (binData 416 138) hd (table capacity upper_137 lower_137)
    (stagePrimes (binData 416) 137) (positive_stage 137 (by decide)) hn gap_137 b k
  have hc : (tableStep capacity scale 138 (binData 416 138)
      (table capacity upper_137 lower_137) b k : ℝ) ≤
        (table capacity upper_138 lower_138 b k : ℝ) := by exact_mod_cast step_138 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_139 : Row := Section4Integration.LinearIndependentTransitions.Stage139.upper
def lower_139 : Row := Section4Integration.LinearIndependentTransitions.Stage139.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_139 : Section4Integration.LinearIndependentTransitions.Stage139.previous_upper = upper_138 := rfl
theorem previous_lower_139 : Section4Integration.LinearIndependentTransitions.Stage139.previous_lower = lower_138 := rfl

theorem bounds_139_false : boundsCheck capacity scale 294 upper_138 lower_138 false = true := by
  rw [← previous_upper_139, ← previous_lower_139]
  exact Section4Integration.LinearIndependentTransitions.Stage139.bounds_false

theorem bounds_139_true : boundsCheck capacity scale 294 upper_138 lower_138 true = true := by
  rw [← previous_upper_139, ← previous_lower_139]
  exact Section4Integration.LinearIndependentTransitions.Stage139.bounds_true

theorem step_139 : ∀ b k,
    tableStep capacity scale 139 (binData 416 139) (table capacity upper_138 lower_138) b k ≤
      table capacity upper_139 lower_139 b k := by
  rw [← previous_upper_139, ← previous_lower_139]
  exact Section4Integration.LinearIndependentTransitions.Stage139.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_139 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 139) ≤
      (table capacity upper_139 lower_139 b k : ℝ)/scale := by
  have hd := inputs_actual 416 139 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_138 lower_138 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 294 upper_138 lower_138
      (by decide) (by decide) bounds_139_false bounds_139_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 139 (by decide) scale
    (by decide) (binData 416 139) hd (table capacity upper_138 lower_138)
    (stagePrimes (binData 416) 138) (positive_stage 138 (by decide)) hn gap_138 b k
  have hc : (tableStep capacity scale 139 (binData 416 139)
      (table capacity upper_138 lower_138) b k : ℝ) ≤
        (table capacity upper_139 lower_139 b k : ℝ) := by exact_mod_cast step_139 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_140 : Row := Section4Integration.LinearIndependentTransitions.Stage140.upper
def lower_140 : Row := Section4Integration.LinearIndependentTransitions.Stage140.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_140 : Section4Integration.LinearIndependentTransitions.Stage140.previous_upper = upper_139 := rfl
theorem previous_lower_140 : Section4Integration.LinearIndependentTransitions.Stage140.previous_lower = lower_139 := rfl

theorem bounds_140_false : boundsCheck capacity scale 296 upper_139 lower_139 false = true := by
  rw [← previous_upper_140, ← previous_lower_140]
  exact Section4Integration.LinearIndependentTransitions.Stage140.bounds_false

theorem bounds_140_true : boundsCheck capacity scale 296 upper_139 lower_139 true = true := by
  rw [← previous_upper_140, ← previous_lower_140]
  exact Section4Integration.LinearIndependentTransitions.Stage140.bounds_true

theorem step_140 : ∀ b k,
    tableStep capacity scale 140 (binData 416 140) (table capacity upper_139 lower_139) b k ≤
      table capacity upper_140 lower_140 b k := by
  rw [← previous_upper_140, ← previous_lower_140]
  exact Section4Integration.LinearIndependentTransitions.Stage140.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_140 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 140) ≤
      (table capacity upper_140 lower_140 b k : ℝ)/scale := by
  have hd := inputs_actual 416 140 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_139 lower_139 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 296 upper_139 lower_139
      (by decide) (by decide) bounds_140_false bounds_140_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 140 (by decide) scale
    (by decide) (binData 416 140) hd (table capacity upper_139 lower_139)
    (stagePrimes (binData 416) 139) (positive_stage 139 (by decide)) hn gap_139 b k
  have hc : (tableStep capacity scale 140 (binData 416 140)
      (table capacity upper_139 lower_139) b k : ℝ) ≤
        (table capacity upper_140 lower_140 b k : ℝ) := by exact_mod_cast step_140 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_141 : Row := Section4Integration.LinearIndependentTransitions.Stage141.upper
def lower_141 : Row := Section4Integration.LinearIndependentTransitions.Stage141.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_141 : Section4Integration.LinearIndependentTransitions.Stage141.previous_upper = upper_140 := rfl
theorem previous_lower_141 : Section4Integration.LinearIndependentTransitions.Stage141.previous_lower = lower_140 := rfl

theorem bounds_141_false : boundsCheck capacity scale 298 upper_140 lower_140 false = true := by
  rw [← previous_upper_141, ← previous_lower_141]
  exact Section4Integration.LinearIndependentTransitions.Stage141.bounds_false

theorem bounds_141_true : boundsCheck capacity scale 298 upper_140 lower_140 true = true := by
  rw [← previous_upper_141, ← previous_lower_141]
  exact Section4Integration.LinearIndependentTransitions.Stage141.bounds_true

theorem step_141 : ∀ b k,
    tableStep capacity scale 141 (binData 416 141) (table capacity upper_140 lower_140) b k ≤
      table capacity upper_141 lower_141 b k := by
  rw [← previous_upper_141, ← previous_lower_141]
  exact Section4Integration.LinearIndependentTransitions.Stage141.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_141 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 141) ≤
      (table capacity upper_141 lower_141 b k : ℝ)/scale := by
  have hd := inputs_actual 416 141 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_140 lower_140 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 298 upper_140 lower_140
      (by decide) (by decide) bounds_141_false bounds_141_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 141 (by decide) scale
    (by decide) (binData 416 141) hd (table capacity upper_140 lower_140)
    (stagePrimes (binData 416) 140) (positive_stage 140 (by decide)) hn gap_140 b k
  have hc : (tableStep capacity scale 141 (binData 416 141)
      (table capacity upper_140 lower_140) b k : ℝ) ≤
        (table capacity upper_141 lower_141 b k : ℝ) := by exact_mod_cast step_141 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_142 : Row := Section4Integration.LinearIndependentTransitions.Stage142.upper
def lower_142 : Row := Section4Integration.LinearIndependentTransitions.Stage142.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_142 : Section4Integration.LinearIndependentTransitions.Stage142.previous_upper = upper_141 := rfl
theorem previous_lower_142 : Section4Integration.LinearIndependentTransitions.Stage142.previous_lower = lower_141 := rfl

theorem bounds_142_false : boundsCheck capacity scale 300 upper_141 lower_141 false = true := by
  rw [← previous_upper_142, ← previous_lower_142]
  exact Section4Integration.LinearIndependentTransitions.Stage142.bounds_false

theorem bounds_142_true : boundsCheck capacity scale 300 upper_141 lower_141 true = true := by
  rw [← previous_upper_142, ← previous_lower_142]
  exact Section4Integration.LinearIndependentTransitions.Stage142.bounds_true

theorem step_142 : ∀ b k,
    tableStep capacity scale 142 (binData 416 142) (table capacity upper_141 lower_141) b k ≤
      table capacity upper_142 lower_142 b k := by
  rw [← previous_upper_142, ← previous_lower_142]
  exact Section4Integration.LinearIndependentTransitions.Stage142.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_142 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 142) ≤
      (table capacity upper_142 lower_142 b k : ℝ)/scale := by
  have hd := inputs_actual 416 142 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_141 lower_141 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 300 upper_141 lower_141
      (by decide) (by decide) bounds_142_false bounds_142_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 142 (by decide) scale
    (by decide) (binData 416 142) hd (table capacity upper_141 lower_141)
    (stagePrimes (binData 416) 141) (positive_stage 141 (by decide)) hn gap_141 b k
  have hc : (tableStep capacity scale 142 (binData 416 142)
      (table capacity upper_141 lower_141) b k : ℝ) ≤
        (table capacity upper_142 lower_142 b k : ℝ) := by exact_mod_cast step_142 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_143 : Row := Section4Integration.LinearIndependentTransitions.Stage143.upper
def lower_143 : Row := Section4Integration.LinearIndependentTransitions.Stage143.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_143 : Section4Integration.LinearIndependentTransitions.Stage143.previous_upper = upper_142 := rfl
theorem previous_lower_143 : Section4Integration.LinearIndependentTransitions.Stage143.previous_lower = lower_142 := rfl

theorem bounds_143_false : boundsCheck capacity scale 302 upper_142 lower_142 false = true := by
  rw [← previous_upper_143, ← previous_lower_143]
  exact Section4Integration.LinearIndependentTransitions.Stage143.bounds_false

theorem bounds_143_true : boundsCheck capacity scale 302 upper_142 lower_142 true = true := by
  rw [← previous_upper_143, ← previous_lower_143]
  exact Section4Integration.LinearIndependentTransitions.Stage143.bounds_true

theorem step_143 : ∀ b k,
    tableStep capacity scale 143 (binData 416 143) (table capacity upper_142 lower_142) b k ≤
      table capacity upper_143 lower_143 b k := by
  rw [← previous_upper_143, ← previous_lower_143]
  exact Section4Integration.LinearIndependentTransitions.Stage143.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_143 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 143) ≤
      (table capacity upper_143 lower_143 b k : ℝ)/scale := by
  have hd := inputs_actual 416 143 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_142 lower_142 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 302 upper_142 lower_142
      (by decide) (by decide) bounds_143_false bounds_143_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 143 (by decide) scale
    (by decide) (binData 416 143) hd (table capacity upper_142 lower_142)
    (stagePrimes (binData 416) 142) (positive_stage 142 (by decide)) hn gap_142 b k
  have hc : (tableStep capacity scale 143 (binData 416 143)
      (table capacity upper_142 lower_142) b k : ℝ) ≤
        (table capacity upper_143 lower_143 b k : ℝ) := by exact_mod_cast step_143 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_144 : Row := Section4Integration.LinearIndependentTransitions.Stage144.upper
def lower_144 : Row := Section4Integration.LinearIndependentTransitions.Stage144.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_144 : Section4Integration.LinearIndependentTransitions.Stage144.previous_upper = upper_143 := rfl
theorem previous_lower_144 : Section4Integration.LinearIndependentTransitions.Stage144.previous_lower = lower_143 := rfl

theorem bounds_144_false : boundsCheck capacity scale 304 upper_143 lower_143 false = true := by
  rw [← previous_upper_144, ← previous_lower_144]
  exact Section4Integration.LinearIndependentTransitions.Stage144.bounds_false

theorem bounds_144_true : boundsCheck capacity scale 304 upper_143 lower_143 true = true := by
  rw [← previous_upper_144, ← previous_lower_144]
  exact Section4Integration.LinearIndependentTransitions.Stage144.bounds_true

theorem step_144 : ∀ b k,
    tableStep capacity scale 144 (binData 416 144) (table capacity upper_143 lower_143) b k ≤
      table capacity upper_144 lower_144 b k := by
  rw [← previous_upper_144, ← previous_lower_144]
  exact Section4Integration.LinearIndependentTransitions.Stage144.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_144 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 144) ≤
      (table capacity upper_144 lower_144 b k : ℝ)/scale := by
  have hd := inputs_actual 416 144 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_143 lower_143 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 304 upper_143 lower_143
      (by decide) (by decide) bounds_144_false bounds_144_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 144 (by decide) scale
    (by decide) (binData 416 144) hd (table capacity upper_143 lower_143)
    (stagePrimes (binData 416) 143) (positive_stage 143 (by decide)) hn gap_143 b k
  have hc : (tableStep capacity scale 144 (binData 416 144)
      (table capacity upper_143 lower_143) b k : ℝ) ≤
        (table capacity upper_144 lower_144 b k : ℝ) := by exact_mod_cast step_144 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_145 : Row := Section4Integration.LinearIndependentTransitions.Stage145.upper
def lower_145 : Row := Section4Integration.LinearIndependentTransitions.Stage145.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_145 : Section4Integration.LinearIndependentTransitions.Stage145.previous_upper = upper_144 := rfl
theorem previous_lower_145 : Section4Integration.LinearIndependentTransitions.Stage145.previous_lower = lower_144 := rfl

theorem bounds_145_false : boundsCheck capacity scale 306 upper_144 lower_144 false = true := by
  rw [← previous_upper_145, ← previous_lower_145]
  exact Section4Integration.LinearIndependentTransitions.Stage145.bounds_false

theorem bounds_145_true : boundsCheck capacity scale 306 upper_144 lower_144 true = true := by
  rw [← previous_upper_145, ← previous_lower_145]
  exact Section4Integration.LinearIndependentTransitions.Stage145.bounds_true

theorem step_145 : ∀ b k,
    tableStep capacity scale 145 (binData 416 145) (table capacity upper_144 lower_144) b k ≤
      table capacity upper_145 lower_145 b k := by
  rw [← previous_upper_145, ← previous_lower_145]
  exact Section4Integration.LinearIndependentTransitions.Stage145.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_145 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 145) ≤
      (table capacity upper_145 lower_145 b k : ℝ)/scale := by
  have hd := inputs_actual 416 145 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_144 lower_144 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 306 upper_144 lower_144
      (by decide) (by decide) bounds_145_false bounds_145_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 145 (by decide) scale
    (by decide) (binData 416 145) hd (table capacity upper_144 lower_144)
    (stagePrimes (binData 416) 144) (positive_stage 144 (by decide)) hn gap_144 b k
  have hc : (tableStep capacity scale 145 (binData 416 145)
      (table capacity upper_144 lower_144) b k : ℝ) ≤
        (table capacity upper_145 lower_145 b k : ℝ) := by exact_mod_cast step_145 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_146 : Row := Section4Integration.LinearIndependentTransitions.Stage146.upper
def lower_146 : Row := Section4Integration.LinearIndependentTransitions.Stage146.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_146 : Section4Integration.LinearIndependentTransitions.Stage146.previous_upper = upper_145 := rfl
theorem previous_lower_146 : Section4Integration.LinearIndependentTransitions.Stage146.previous_lower = lower_145 := rfl

theorem bounds_146_false : boundsCheck capacity scale 309 upper_145 lower_145 false = true := by
  rw [← previous_upper_146, ← previous_lower_146]
  exact Section4Integration.LinearIndependentTransitions.Stage146.bounds_false

theorem bounds_146_true : boundsCheck capacity scale 309 upper_145 lower_145 true = true := by
  rw [← previous_upper_146, ← previous_lower_146]
  exact Section4Integration.LinearIndependentTransitions.Stage146.bounds_true

theorem step_146 : ∀ b k,
    tableStep capacity scale 146 (binData 416 146) (table capacity upper_145 lower_145) b k ≤
      table capacity upper_146 lower_146 b k := by
  rw [← previous_upper_146, ← previous_lower_146]
  exact Section4Integration.LinearIndependentTransitions.Stage146.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_146 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 146) ≤
      (table capacity upper_146 lower_146 b k : ℝ)/scale := by
  have hd := inputs_actual 416 146 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_145 lower_145 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 309 upper_145 lower_145
      (by decide) (by decide) bounds_146_false bounds_146_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 146 (by decide) scale
    (by decide) (binData 416 146) hd (table capacity upper_145 lower_145)
    (stagePrimes (binData 416) 145) (positive_stage 145 (by decide)) hn gap_145 b k
  have hc : (tableStep capacity scale 146 (binData 416 146)
      (table capacity upper_145 lower_145) b k : ℝ) ≤
        (table capacity upper_146 lower_146 b k : ℝ) := by exact_mod_cast step_146 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_147 : Row := Section4Integration.LinearIndependentTransitions.Stage147.upper
def lower_147 : Row := Section4Integration.LinearIndependentTransitions.Stage147.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_147 : Section4Integration.LinearIndependentTransitions.Stage147.previous_upper = upper_146 := rfl
theorem previous_lower_147 : Section4Integration.LinearIndependentTransitions.Stage147.previous_lower = lower_146 := rfl

theorem bounds_147_false : boundsCheck capacity scale 311 upper_146 lower_146 false = true := by
  rw [← previous_upper_147, ← previous_lower_147]
  exact Section4Integration.LinearIndependentTransitions.Stage147.bounds_false

theorem bounds_147_true : boundsCheck capacity scale 311 upper_146 lower_146 true = true := by
  rw [← previous_upper_147, ← previous_lower_147]
  exact Section4Integration.LinearIndependentTransitions.Stage147.bounds_true

theorem step_147 : ∀ b k,
    tableStep capacity scale 147 (binData 416 147) (table capacity upper_146 lower_146) b k ≤
      table capacity upper_147 lower_147 b k := by
  rw [← previous_upper_147, ← previous_lower_147]
  exact Section4Integration.LinearIndependentTransitions.Stage147.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_147 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 147) ≤
      (table capacity upper_147 lower_147 b k : ℝ)/scale := by
  have hd := inputs_actual 416 147 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_146 lower_146 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 311 upper_146 lower_146
      (by decide) (by decide) bounds_147_false bounds_147_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 147 (by decide) scale
    (by decide) (binData 416 147) hd (table capacity upper_146 lower_146)
    (stagePrimes (binData 416) 146) (positive_stage 146 (by decide)) hn gap_146 b k
  have hc : (tableStep capacity scale 147 (binData 416 147)
      (table capacity upper_146 lower_146) b k : ℝ) ≤
        (table capacity upper_147 lower_147 b k : ℝ) := by exact_mod_cast step_147 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_148 : Row := Section4Integration.LinearIndependentTransitions.Stage148.upper
def lower_148 : Row := Section4Integration.LinearIndependentTransitions.Stage148.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_148 : Section4Integration.LinearIndependentTransitions.Stage148.previous_upper = upper_147 := rfl
theorem previous_lower_148 : Section4Integration.LinearIndependentTransitions.Stage148.previous_lower = lower_147 := rfl

theorem bounds_148_false : boundsCheck capacity scale 313 upper_147 lower_147 false = true := by
  rw [← previous_upper_148, ← previous_lower_148]
  exact Section4Integration.LinearIndependentTransitions.Stage148.bounds_false

theorem bounds_148_true : boundsCheck capacity scale 313 upper_147 lower_147 true = true := by
  rw [← previous_upper_148, ← previous_lower_148]
  exact Section4Integration.LinearIndependentTransitions.Stage148.bounds_true

theorem step_148 : ∀ b k,
    tableStep capacity scale 148 (binData 416 148) (table capacity upper_147 lower_147) b k ≤
      table capacity upper_148 lower_148 b k := by
  rw [← previous_upper_148, ← previous_lower_148]
  exact Section4Integration.LinearIndependentTransitions.Stage148.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_148 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 148) ≤
      (table capacity upper_148 lower_148 b k : ℝ)/scale := by
  have hd := inputs_actual 416 148 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_147 lower_147 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 313 upper_147 lower_147
      (by decide) (by decide) bounds_148_false bounds_148_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 148 (by decide) scale
    (by decide) (binData 416 148) hd (table capacity upper_147 lower_147)
    (stagePrimes (binData 416) 147) (positive_stage 147 (by decide)) hn gap_147 b k
  have hc : (tableStep capacity scale 148 (binData 416 148)
      (table capacity upper_147 lower_147) b k : ℝ) ≤
        (table capacity upper_148 lower_148 b k : ℝ) := by exact_mod_cast step_148 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_149 : Row := Section4Integration.LinearIndependentTransitions.Stage149.upper
def lower_149 : Row := Section4Integration.LinearIndependentTransitions.Stage149.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_149 : Section4Integration.LinearIndependentTransitions.Stage149.previous_upper = upper_148 := rfl
theorem previous_lower_149 : Section4Integration.LinearIndependentTransitions.Stage149.previous_lower = lower_148 := rfl

theorem bounds_149_false : boundsCheck capacity scale 315 upper_148 lower_148 false = true := by
  rw [← previous_upper_149, ← previous_lower_149]
  exact Section4Integration.LinearIndependentTransitions.Stage149.bounds_false

theorem bounds_149_true : boundsCheck capacity scale 315 upper_148 lower_148 true = true := by
  rw [← previous_upper_149, ← previous_lower_149]
  exact Section4Integration.LinearIndependentTransitions.Stage149.bounds_true

theorem step_149 : ∀ b k,
    tableStep capacity scale 149 (binData 416 149) (table capacity upper_148 lower_148) b k ≤
      table capacity upper_149 lower_149 b k := by
  rw [← previous_upper_149, ← previous_lower_149]
  exact Section4Integration.LinearIndependentTransitions.Stage149.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_149 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 149) ≤
      (table capacity upper_149 lower_149 b k : ℝ)/scale := by
  have hd := inputs_actual 416 149 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_148 lower_148 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 315 upper_148 lower_148
      (by decide) (by decide) bounds_149_false bounds_149_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 149 (by decide) scale
    (by decide) (binData 416 149) hd (table capacity upper_148 lower_148)
    (stagePrimes (binData 416) 148) (positive_stage 148 (by decide)) hn gap_148 b k
  have hc : (tableStep capacity scale 149 (binData 416 149)
      (table capacity upper_148 lower_148) b k : ℝ) ≤
        (table capacity upper_149 lower_149 b k : ℝ) := by exact_mod_cast step_149 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_150 : Row := Section4Integration.LinearIndependentTransitions.Stage150.upper
def lower_150 : Row := Section4Integration.LinearIndependentTransitions.Stage150.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_150 : Section4Integration.LinearIndependentTransitions.Stage150.previous_upper = upper_149 := rfl
theorem previous_lower_150 : Section4Integration.LinearIndependentTransitions.Stage150.previous_lower = lower_149 := rfl

theorem bounds_150_false : boundsCheck capacity scale 317 upper_149 lower_149 false = true := by
  rw [← previous_upper_150, ← previous_lower_150]
  exact Section4Integration.LinearIndependentTransitions.Stage150.bounds_false

theorem bounds_150_true : boundsCheck capacity scale 317 upper_149 lower_149 true = true := by
  rw [← previous_upper_150, ← previous_lower_150]
  exact Section4Integration.LinearIndependentTransitions.Stage150.bounds_true

theorem step_150 : ∀ b k,
    tableStep capacity scale 150 (binData 416 150) (table capacity upper_149 lower_149) b k ≤
      table capacity upper_150 lower_150 b k := by
  rw [← previous_upper_150, ← previous_lower_150]
  exact Section4Integration.LinearIndependentTransitions.Stage150.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_150 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 150) ≤
      (table capacity upper_150 lower_150 b k : ℝ)/scale := by
  have hd := inputs_actual 416 150 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_149 lower_149 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 317 upper_149 lower_149
      (by decide) (by decide) bounds_150_false bounds_150_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 150 (by decide) scale
    (by decide) (binData 416 150) hd (table capacity upper_149 lower_149)
    (stagePrimes (binData 416) 149) (positive_stage 149 (by decide)) hn gap_149 b k
  have hc : (tableStep capacity scale 150 (binData 416 150)
      (table capacity upper_149 lower_149) b k : ℝ) ≤
        (table capacity upper_150 lower_150 b k : ℝ) := by exact_mod_cast step_150 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_151 : Row := Section4Integration.LinearIndependentTransitions.Stage151.upper
def lower_151 : Row := Section4Integration.LinearIndependentTransitions.Stage151.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_151 : Section4Integration.LinearIndependentTransitions.Stage151.previous_upper = upper_150 := rfl
theorem previous_lower_151 : Section4Integration.LinearIndependentTransitions.Stage151.previous_lower = lower_150 := rfl

theorem bounds_151_false : boundsCheck capacity scale 319 upper_150 lower_150 false = true := by
  rw [← previous_upper_151, ← previous_lower_151]
  exact Section4Integration.LinearIndependentTransitions.Stage151.bounds_false

theorem bounds_151_true : boundsCheck capacity scale 319 upper_150 lower_150 true = true := by
  rw [← previous_upper_151, ← previous_lower_151]
  exact Section4Integration.LinearIndependentTransitions.Stage151.bounds_true

theorem step_151 : ∀ b k,
    tableStep capacity scale 151 (binData 416 151) (table capacity upper_150 lower_150) b k ≤
      table capacity upper_151 lower_151 b k := by
  rw [← previous_upper_151, ← previous_lower_151]
  exact Section4Integration.LinearIndependentTransitions.Stage151.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_151 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 151) ≤
      (table capacity upper_151 lower_151 b k : ℝ)/scale := by
  have hd := inputs_actual 416 151 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_150 lower_150 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 319 upper_150 lower_150
      (by decide) (by decide) bounds_151_false bounds_151_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 151 (by decide) scale
    (by decide) (binData 416 151) hd (table capacity upper_150 lower_150)
    (stagePrimes (binData 416) 150) (positive_stage 150 (by decide)) hn gap_150 b k
  have hc : (tableStep capacity scale 151 (binData 416 151)
      (table capacity upper_150 lower_150) b k : ℝ) ≤
        (table capacity upper_151 lower_151 b k : ℝ) := by exact_mod_cast step_151 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_152 : Row := Section4Integration.LinearIndependentTransitions.Stage152.upper
def lower_152 : Row := Section4Integration.LinearIndependentTransitions.Stage152.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_152 : Section4Integration.LinearIndependentTransitions.Stage152.previous_upper = upper_151 := rfl
theorem previous_lower_152 : Section4Integration.LinearIndependentTransitions.Stage152.previous_lower = lower_151 := rfl

theorem bounds_152_false : boundsCheck capacity scale 321 upper_151 lower_151 false = true := by
  rw [← previous_upper_152, ← previous_lower_152]
  exact Section4Integration.LinearIndependentTransitions.Stage152.bounds_false

theorem bounds_152_true : boundsCheck capacity scale 321 upper_151 lower_151 true = true := by
  rw [← previous_upper_152, ← previous_lower_152]
  exact Section4Integration.LinearIndependentTransitions.Stage152.bounds_true

theorem step_152 : ∀ b k,
    tableStep capacity scale 152 (binData 416 152) (table capacity upper_151 lower_151) b k ≤
      table capacity upper_152 lower_152 b k := by
  rw [← previous_upper_152, ← previous_lower_152]
  exact Section4Integration.LinearIndependentTransitions.Stage152.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_152 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 152) ≤
      (table capacity upper_152 lower_152 b k : ℝ)/scale := by
  have hd := inputs_actual 416 152 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_151 lower_151 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 321 upper_151 lower_151
      (by decide) (by decide) bounds_152_false bounds_152_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 152 (by decide) scale
    (by decide) (binData 416 152) hd (table capacity upper_151 lower_151)
    (stagePrimes (binData 416) 151) (positive_stage 151 (by decide)) hn gap_151 b k
  have hc : (tableStep capacity scale 152 (binData 416 152)
      (table capacity upper_151 lower_151) b k : ℝ) ≤
        (table capacity upper_152 lower_152 b k : ℝ) := by exact_mod_cast step_152 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_153 : Row := Section4Integration.LinearIndependentTransitions.Stage153.upper
def lower_153 : Row := Section4Integration.LinearIndependentTransitions.Stage153.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_153 : Section4Integration.LinearIndependentTransitions.Stage153.previous_upper = upper_152 := rfl
theorem previous_lower_153 : Section4Integration.LinearIndependentTransitions.Stage153.previous_lower = lower_152 := rfl

theorem bounds_153_false : boundsCheck capacity scale 323 upper_152 lower_152 false = true := by
  rw [← previous_upper_153, ← previous_lower_153]
  exact Section4Integration.LinearIndependentTransitions.Stage153.bounds_false

theorem bounds_153_true : boundsCheck capacity scale 323 upper_152 lower_152 true = true := by
  rw [← previous_upper_153, ← previous_lower_153]
  exact Section4Integration.LinearIndependentTransitions.Stage153.bounds_true

theorem step_153 : ∀ b k,
    tableStep capacity scale 153 (binData 416 153) (table capacity upper_152 lower_152) b k ≤
      table capacity upper_153 lower_153 b k := by
  rw [← previous_upper_153, ← previous_lower_153]
  exact Section4Integration.LinearIndependentTransitions.Stage153.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_153 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 153) ≤
      (table capacity upper_153 lower_153 b k : ℝ)/scale := by
  have hd := inputs_actual 416 153 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_152 lower_152 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 323 upper_152 lower_152
      (by decide) (by decide) bounds_153_false bounds_153_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 153 (by decide) scale
    (by decide) (binData 416 153) hd (table capacity upper_152 lower_152)
    (stagePrimes (binData 416) 152) (positive_stage 152 (by decide)) hn gap_152 b k
  have hc : (tableStep capacity scale 153 (binData 416 153)
      (table capacity upper_152 lower_152) b k : ℝ) ≤
        (table capacity upper_153 lower_153 b k : ℝ) := by exact_mod_cast step_153 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_154 : Row := Section4Integration.LinearIndependentTransitions.Stage154.upper
def lower_154 : Row := Section4Integration.LinearIndependentTransitions.Stage154.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_154 : Section4Integration.LinearIndependentTransitions.Stage154.previous_upper = upper_153 := rfl
theorem previous_lower_154 : Section4Integration.LinearIndependentTransitions.Stage154.previous_lower = lower_153 := rfl

theorem bounds_154_false : boundsCheck capacity scale 326 upper_153 lower_153 false = true := by
  rw [← previous_upper_154, ← previous_lower_154]
  exact Section4Integration.LinearIndependentTransitions.Stage154.bounds_false

theorem bounds_154_true : boundsCheck capacity scale 326 upper_153 lower_153 true = true := by
  rw [← previous_upper_154, ← previous_lower_154]
  exact Section4Integration.LinearIndependentTransitions.Stage154.bounds_true

theorem step_154 : ∀ b k,
    tableStep capacity scale 154 (binData 416 154) (table capacity upper_153 lower_153) b k ≤
      table capacity upper_154 lower_154 b k := by
  rw [← previous_upper_154, ← previous_lower_154]
  exact Section4Integration.LinearIndependentTransitions.Stage154.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_154 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 154) ≤
      (table capacity upper_154 lower_154 b k : ℝ)/scale := by
  have hd := inputs_actual 416 154 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_153 lower_153 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 326 upper_153 lower_153
      (by decide) (by decide) bounds_154_false bounds_154_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 154 (by decide) scale
    (by decide) (binData 416 154) hd (table capacity upper_153 lower_153)
    (stagePrimes (binData 416) 153) (positive_stage 153 (by decide)) hn gap_153 b k
  have hc : (tableStep capacity scale 154 (binData 416 154)
      (table capacity upper_153 lower_153) b k : ℝ) ≤
        (table capacity upper_154 lower_154 b k : ℝ) := by exact_mod_cast step_154 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_155 : Row := Section4Integration.LinearIndependentTransitions.Stage155.upper
def lower_155 : Row := Section4Integration.LinearIndependentTransitions.Stage155.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_155 : Section4Integration.LinearIndependentTransitions.Stage155.previous_upper = upper_154 := rfl
theorem previous_lower_155 : Section4Integration.LinearIndependentTransitions.Stage155.previous_lower = lower_154 := rfl

theorem bounds_155_false : boundsCheck capacity scale 328 upper_154 lower_154 false = true := by
  rw [← previous_upper_155, ← previous_lower_155]
  exact Section4Integration.LinearIndependentTransitions.Stage155.bounds_false

theorem bounds_155_true : boundsCheck capacity scale 328 upper_154 lower_154 true = true := by
  rw [← previous_upper_155, ← previous_lower_155]
  exact Section4Integration.LinearIndependentTransitions.Stage155.bounds_true

theorem step_155 : ∀ b k,
    tableStep capacity scale 155 (binData 416 155) (table capacity upper_154 lower_154) b k ≤
      table capacity upper_155 lower_155 b k := by
  rw [← previous_upper_155, ← previous_lower_155]
  exact Section4Integration.LinearIndependentTransitions.Stage155.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_155 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 155) ≤
      (table capacity upper_155 lower_155 b k : ℝ)/scale := by
  have hd := inputs_actual 416 155 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_154 lower_154 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 328 upper_154 lower_154
      (by decide) (by decide) bounds_155_false bounds_155_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 155 (by decide) scale
    (by decide) (binData 416 155) hd (table capacity upper_154 lower_154)
    (stagePrimes (binData 416) 154) (positive_stage 154 (by decide)) hn gap_154 b k
  have hc : (tableStep capacity scale 155 (binData 416 155)
      (table capacity upper_154 lower_154) b k : ℝ) ≤
        (table capacity upper_155 lower_155 b k : ℝ) := by exact_mod_cast step_155 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_156 : Row := Section4Integration.LinearIndependentTransitions.Stage156.upper
def lower_156 : Row := Section4Integration.LinearIndependentTransitions.Stage156.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_156 : Section4Integration.LinearIndependentTransitions.Stage156.previous_upper = upper_155 := rfl
theorem previous_lower_156 : Section4Integration.LinearIndependentTransitions.Stage156.previous_lower = lower_155 := rfl

theorem bounds_156_false : boundsCheck capacity scale 330 upper_155 lower_155 false = true := by
  rw [← previous_upper_156, ← previous_lower_156]
  exact Section4Integration.LinearIndependentTransitions.Stage156.bounds_false

theorem bounds_156_true : boundsCheck capacity scale 330 upper_155 lower_155 true = true := by
  rw [← previous_upper_156, ← previous_lower_156]
  exact Section4Integration.LinearIndependentTransitions.Stage156.bounds_true

theorem step_156 : ∀ b k,
    tableStep capacity scale 156 (binData 416 156) (table capacity upper_155 lower_155) b k ≤
      table capacity upper_156 lower_156 b k := by
  rw [← previous_upper_156, ← previous_lower_156]
  exact Section4Integration.LinearIndependentTransitions.Stage156.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_156 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 156) ≤
      (table capacity upper_156 lower_156 b k : ℝ)/scale := by
  have hd := inputs_actual 416 156 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_155 lower_155 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 330 upper_155 lower_155
      (by decide) (by decide) bounds_156_false bounds_156_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 156 (by decide) scale
    (by decide) (binData 416 156) hd (table capacity upper_155 lower_155)
    (stagePrimes (binData 416) 155) (positive_stage 155 (by decide)) hn gap_155 b k
  have hc : (tableStep capacity scale 156 (binData 416 156)
      (table capacity upper_155 lower_155) b k : ℝ) ≤
        (table capacity upper_156 lower_156 b k : ℝ) := by exact_mod_cast step_156 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_157 : Row := Section4Integration.LinearIndependentTransitions.Stage157.upper
def lower_157 : Row := Section4Integration.LinearIndependentTransitions.Stage157.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_157 : Section4Integration.LinearIndependentTransitions.Stage157.previous_upper = upper_156 := rfl
theorem previous_lower_157 : Section4Integration.LinearIndependentTransitions.Stage157.previous_lower = lower_156 := rfl

theorem bounds_157_false : boundsCheck capacity scale 332 upper_156 lower_156 false = true := by
  rw [← previous_upper_157, ← previous_lower_157]
  exact Section4Integration.LinearIndependentTransitions.Stage157.bounds_false

theorem bounds_157_true : boundsCheck capacity scale 332 upper_156 lower_156 true = true := by
  rw [← previous_upper_157, ← previous_lower_157]
  exact Section4Integration.LinearIndependentTransitions.Stage157.bounds_true

theorem step_157 : ∀ b k,
    tableStep capacity scale 157 (binData 416 157) (table capacity upper_156 lower_156) b k ≤
      table capacity upper_157 lower_157 b k := by
  rw [← previous_upper_157, ← previous_lower_157]
  exact Section4Integration.LinearIndependentTransitions.Stage157.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_157 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 157) ≤
      (table capacity upper_157 lower_157 b k : ℝ)/scale := by
  have hd := inputs_actual 416 157 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_156 lower_156 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 332 upper_156 lower_156
      (by decide) (by decide) bounds_157_false bounds_157_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 157 (by decide) scale
    (by decide) (binData 416 157) hd (table capacity upper_156 lower_156)
    (stagePrimes (binData 416) 156) (positive_stage 156 (by decide)) hn gap_156 b k
  have hc : (tableStep capacity scale 157 (binData 416 157)
      (table capacity upper_156 lower_156) b k : ℝ) ≤
        (table capacity upper_157 lower_157 b k : ℝ) := by exact_mod_cast step_157 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_158 : Row := Section4Integration.LinearIndependentTransitions.Stage158.upper
def lower_158 : Row := Section4Integration.LinearIndependentTransitions.Stage158.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_158 : Section4Integration.LinearIndependentTransitions.Stage158.previous_upper = upper_157 := rfl
theorem previous_lower_158 : Section4Integration.LinearIndependentTransitions.Stage158.previous_lower = lower_157 := rfl

theorem bounds_158_false : boundsCheck capacity scale 334 upper_157 lower_157 false = true := by
  rw [← previous_upper_158, ← previous_lower_158]
  exact Section4Integration.LinearIndependentTransitions.Stage158.bounds_false

theorem bounds_158_true : boundsCheck capacity scale 334 upper_157 lower_157 true = true := by
  rw [← previous_upper_158, ← previous_lower_158]
  exact Section4Integration.LinearIndependentTransitions.Stage158.bounds_true

theorem step_158 : ∀ b k,
    tableStep capacity scale 158 (binData 416 158) (table capacity upper_157 lower_157) b k ≤
      table capacity upper_158 lower_158 b k := by
  rw [← previous_upper_158, ← previous_lower_158]
  exact Section4Integration.LinearIndependentTransitions.Stage158.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_158 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 158) ≤
      (table capacity upper_158 lower_158 b k : ℝ)/scale := by
  have hd := inputs_actual 416 158 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_157 lower_157 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 334 upper_157 lower_157
      (by decide) (by decide) bounds_158_false bounds_158_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 158 (by decide) scale
    (by decide) (binData 416 158) hd (table capacity upper_157 lower_157)
    (stagePrimes (binData 416) 157) (positive_stage 157 (by decide)) hn gap_157 b k
  have hc : (tableStep capacity scale 158 (binData 416 158)
      (table capacity upper_157 lower_157) b k : ℝ) ≤
        (table capacity upper_158 lower_158 b k : ℝ) := by exact_mod_cast step_158 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_159 : Row := Section4Integration.LinearIndependentTransitions.Stage159.upper
def lower_159 : Row := Section4Integration.LinearIndependentTransitions.Stage159.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_159 : Section4Integration.LinearIndependentTransitions.Stage159.previous_upper = upper_158 := rfl
theorem previous_lower_159 : Section4Integration.LinearIndependentTransitions.Stage159.previous_lower = lower_158 := rfl

theorem bounds_159_false : boundsCheck capacity scale 336 upper_158 lower_158 false = true := by
  rw [← previous_upper_159, ← previous_lower_159]
  exact Section4Integration.LinearIndependentTransitions.Stage159.bounds_false

theorem bounds_159_true : boundsCheck capacity scale 336 upper_158 lower_158 true = true := by
  rw [← previous_upper_159, ← previous_lower_159]
  exact Section4Integration.LinearIndependentTransitions.Stage159.bounds_true

theorem step_159 : ∀ b k,
    tableStep capacity scale 159 (binData 416 159) (table capacity upper_158 lower_158) b k ≤
      table capacity upper_159 lower_159 b k := by
  rw [← previous_upper_159, ← previous_lower_159]
  exact Section4Integration.LinearIndependentTransitions.Stage159.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_159 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 159) ≤
      (table capacity upper_159 lower_159 b k : ℝ)/scale := by
  have hd := inputs_actual 416 159 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_158 lower_158 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 336 upper_158 lower_158
      (by decide) (by decide) bounds_159_false bounds_159_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 159 (by decide) scale
    (by decide) (binData 416 159) hd (table capacity upper_158 lower_158)
    (stagePrimes (binData 416) 158) (positive_stage 158 (by decide)) hn gap_158 b k
  have hc : (tableStep capacity scale 159 (binData 416 159)
      (table capacity upper_158 lower_158) b k : ℝ) ≤
        (table capacity upper_159 lower_159 b k : ℝ) := by exact_mod_cast step_159 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_160 : Row := Section4Integration.LinearIndependentTransitions.Stage160.upper
def lower_160 : Row := Section4Integration.LinearIndependentTransitions.Stage160.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_160 : Section4Integration.LinearIndependentTransitions.Stage160.previous_upper = upper_159 := rfl
theorem previous_lower_160 : Section4Integration.LinearIndependentTransitions.Stage160.previous_lower = lower_159 := rfl

theorem bounds_160_false : boundsCheck capacity scale 338 upper_159 lower_159 false = true := by
  rw [← previous_upper_160, ← previous_lower_160]
  exact Section4Integration.LinearIndependentTransitions.Stage160.bounds_false

theorem bounds_160_true : boundsCheck capacity scale 338 upper_159 lower_159 true = true := by
  rw [← previous_upper_160, ← previous_lower_160]
  exact Section4Integration.LinearIndependentTransitions.Stage160.bounds_true

theorem step_160 : ∀ b k,
    tableStep capacity scale 160 (binData 416 160) (table capacity upper_159 lower_159) b k ≤
      table capacity upper_160 lower_160 b k := by
  rw [← previous_upper_160, ← previous_lower_160]
  exact Section4Integration.LinearIndependentTransitions.Stage160.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_160 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 160) ≤
      (table capacity upper_160 lower_160 b k : ℝ)/scale := by
  have hd := inputs_actual 416 160 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_159 lower_159 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 338 upper_159 lower_159
      (by decide) (by decide) bounds_160_false bounds_160_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 160 (by decide) scale
    (by decide) (binData 416 160) hd (table capacity upper_159 lower_159)
    (stagePrimes (binData 416) 159) (positive_stage 159 (by decide)) hn gap_159 b k
  have hc : (tableStep capacity scale 160 (binData 416 160)
      (table capacity upper_159 lower_159) b k : ℝ) ≤
        (table capacity upper_160 lower_160 b k : ℝ) := by exact_mod_cast step_160 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

theorem row_160_false_2173 : table capacity upper_160 lower_160 false ⟨2173, by decide⟩ = 14933671 := by
  decide +kernel

theorem gap_160_false_2173 :
    normalizedGap (logCost 1) primeDensity false 2173 (stagePrimes (binData 416) 160) ≤
      (14933671 : ℝ) / 1000000000000 := by
  have h := gap_160 false ⟨2173, by decide⟩
  rw [row_160_false_2173] at h
  exact h

theorem row_160_true_2173 : table capacity upper_160 lower_160 true ⟨2173, by decide⟩ = 14933671 := by
  decide +kernel

theorem gap_160_true_2173 :
    normalizedGap (logCost 1) primeDensity true 2173 (stagePrimes (binData 416) 160) ≤
      (14933671 : ℝ) / 1000000000000 := by
  have h := gap_160 true ⟨2173, by decide⟩
  rw [row_160_true_2173] at h
  exact h

end
end Section4Integration.LinearProductionGap
