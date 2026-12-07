import Section4Integration.LinearProductionPrefix160
import Section4Integration.LinearIndependentBlock161To164
import Section4Integration.LinearIndependentBlock165To168
import Section4Integration.LinearIndependentBlock169To172
import Section4Integration.LinearIndependentBlock173To176
import Section4Integration.LinearIndependentBlock177To180
import Section4Integration.LinearIndependentBlock181To184
import Section4Integration.LinearIndependentBlock185To188
import Section4Integration.LinearIndependentBlock189To192
import Section4Integration.LinearIndependentBlock193To196
import Section4Integration.LinearIndependentBlock197To200
import Section4Integration.LinearIndependentBlock201To204
import Section4Integration.LinearIndependentBlock205To208
import Section4Integration.LinearIndependentBlock209To212
import Section4Integration.LinearIndependentBlock213To216
import Section4Integration.LinearIndependentBlock217To220
import Section4Integration.LinearIndependentBlock221To224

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

def upper_161 : Row := Section4Integration.LinearIndependentTransitions.Stage161.upper
def lower_161 : Row := Section4Integration.LinearIndependentTransitions.Stage161.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_161 : Section4Integration.LinearIndependentTransitions.Stage161.previous_upper = upper_160 := rfl
theorem previous_lower_161 : Section4Integration.LinearIndependentTransitions.Stage161.previous_lower = lower_160 := rfl

theorem bounds_161_false : boundsCheck capacity scale 340 upper_160 lower_160 false = true := by
  rw [← previous_upper_161, ← previous_lower_161]
  exact Section4Integration.LinearIndependentTransitions.Stage161.bounds_false

theorem bounds_161_true : boundsCheck capacity scale 340 upper_160 lower_160 true = true := by
  rw [← previous_upper_161, ← previous_lower_161]
  exact Section4Integration.LinearIndependentTransitions.Stage161.bounds_true

theorem step_161 : ∀ b k,
    tableStep capacity scale 161 (binData 416 161) (table capacity upper_160 lower_160) b k ≤
      table capacity upper_161 lower_161 b k := by
  rw [← previous_upper_161, ← previous_lower_161]
  exact Section4Integration.LinearIndependentTransitions.Stage161.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_161 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 161) ≤
      (table capacity upper_161 lower_161 b k : ℝ)/scale := by
  have hd := inputs_actual 416 161 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_160 lower_160 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 340 upper_160 lower_160
      (by decide) (by decide) bounds_161_false bounds_161_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 161 (by decide) scale
    (by decide) (binData 416 161) hd (table capacity upper_160 lower_160)
    (stagePrimes (binData 416) 160) (positive_stage 160 (by decide)) hn gap_160 b k
  have hc : (tableStep capacity scale 161 (binData 416 161)
      (table capacity upper_160 lower_160) b k : ℝ) ≤
        (table capacity upper_161 lower_161 b k : ℝ) := by exact_mod_cast step_161 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_162 : Row := Section4Integration.LinearIndependentTransitions.Stage162.upper
def lower_162 : Row := Section4Integration.LinearIndependentTransitions.Stage162.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_162 : Section4Integration.LinearIndependentTransitions.Stage162.previous_upper = upper_161 := rfl
theorem previous_lower_162 : Section4Integration.LinearIndependentTransitions.Stage162.previous_lower = lower_161 := rfl

theorem bounds_162_false : boundsCheck capacity scale 343 upper_161 lower_161 false = true := by
  rw [← previous_upper_162, ← previous_lower_162]
  exact Section4Integration.LinearIndependentTransitions.Stage162.bounds_false

theorem bounds_162_true : boundsCheck capacity scale 343 upper_161 lower_161 true = true := by
  rw [← previous_upper_162, ← previous_lower_162]
  exact Section4Integration.LinearIndependentTransitions.Stage162.bounds_true

theorem step_162 : ∀ b k,
    tableStep capacity scale 162 (binData 416 162) (table capacity upper_161 lower_161) b k ≤
      table capacity upper_162 lower_162 b k := by
  rw [← previous_upper_162, ← previous_lower_162]
  exact Section4Integration.LinearIndependentTransitions.Stage162.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_162 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 162) ≤
      (table capacity upper_162 lower_162 b k : ℝ)/scale := by
  have hd := inputs_actual 416 162 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_161 lower_161 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 343 upper_161 lower_161
      (by decide) (by decide) bounds_162_false bounds_162_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 162 (by decide) scale
    (by decide) (binData 416 162) hd (table capacity upper_161 lower_161)
    (stagePrimes (binData 416) 161) (positive_stage 161 (by decide)) hn gap_161 b k
  have hc : (tableStep capacity scale 162 (binData 416 162)
      (table capacity upper_161 lower_161) b k : ℝ) ≤
        (table capacity upper_162 lower_162 b k : ℝ) := by exact_mod_cast step_162 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_163 : Row := Section4Integration.LinearIndependentTransitions.Stage163.upper
def lower_163 : Row := Section4Integration.LinearIndependentTransitions.Stage163.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_163 : Section4Integration.LinearIndependentTransitions.Stage163.previous_upper = upper_162 := rfl
theorem previous_lower_163 : Section4Integration.LinearIndependentTransitions.Stage163.previous_lower = lower_162 := rfl

theorem bounds_163_false : boundsCheck capacity scale 345 upper_162 lower_162 false = true := by
  rw [← previous_upper_163, ← previous_lower_163]
  exact Section4Integration.LinearIndependentTransitions.Stage163.bounds_false

theorem bounds_163_true : boundsCheck capacity scale 345 upper_162 lower_162 true = true := by
  rw [← previous_upper_163, ← previous_lower_163]
  exact Section4Integration.LinearIndependentTransitions.Stage163.bounds_true

theorem step_163 : ∀ b k,
    tableStep capacity scale 163 (binData 416 163) (table capacity upper_162 lower_162) b k ≤
      table capacity upper_163 lower_163 b k := by
  rw [← previous_upper_163, ← previous_lower_163]
  exact Section4Integration.LinearIndependentTransitions.Stage163.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_163 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 163) ≤
      (table capacity upper_163 lower_163 b k : ℝ)/scale := by
  have hd := inputs_actual 416 163 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_162 lower_162 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 345 upper_162 lower_162
      (by decide) (by decide) bounds_163_false bounds_163_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 163 (by decide) scale
    (by decide) (binData 416 163) hd (table capacity upper_162 lower_162)
    (stagePrimes (binData 416) 162) (positive_stage 162 (by decide)) hn gap_162 b k
  have hc : (tableStep capacity scale 163 (binData 416 163)
      (table capacity upper_162 lower_162) b k : ℝ) ≤
        (table capacity upper_163 lower_163 b k : ℝ) := by exact_mod_cast step_163 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_164 : Row := Section4Integration.LinearIndependentTransitions.Stage164.upper
def lower_164 : Row := Section4Integration.LinearIndependentTransitions.Stage164.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_164 : Section4Integration.LinearIndependentTransitions.Stage164.previous_upper = upper_163 := rfl
theorem previous_lower_164 : Section4Integration.LinearIndependentTransitions.Stage164.previous_lower = lower_163 := rfl

theorem bounds_164_false : boundsCheck capacity scale 347 upper_163 lower_163 false = true := by
  rw [← previous_upper_164, ← previous_lower_164]
  exact Section4Integration.LinearIndependentTransitions.Stage164.bounds_false

theorem bounds_164_true : boundsCheck capacity scale 347 upper_163 lower_163 true = true := by
  rw [← previous_upper_164, ← previous_lower_164]
  exact Section4Integration.LinearIndependentTransitions.Stage164.bounds_true

theorem step_164 : ∀ b k,
    tableStep capacity scale 164 (binData 416 164) (table capacity upper_163 lower_163) b k ≤
      table capacity upper_164 lower_164 b k := by
  rw [← previous_upper_164, ← previous_lower_164]
  exact Section4Integration.LinearIndependentTransitions.Stage164.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_164 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 164) ≤
      (table capacity upper_164 lower_164 b k : ℝ)/scale := by
  have hd := inputs_actual 416 164 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_163 lower_163 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 347 upper_163 lower_163
      (by decide) (by decide) bounds_164_false bounds_164_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 164 (by decide) scale
    (by decide) (binData 416 164) hd (table capacity upper_163 lower_163)
    (stagePrimes (binData 416) 163) (positive_stage 163 (by decide)) hn gap_163 b k
  have hc : (tableStep capacity scale 164 (binData 416 164)
      (table capacity upper_163 lower_163) b k : ℝ) ≤
        (table capacity upper_164 lower_164 b k : ℝ) := by exact_mod_cast step_164 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_165 : Row := Section4Integration.LinearIndependentTransitions.Stage165.upper
def lower_165 : Row := Section4Integration.LinearIndependentTransitions.Stage165.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_165 : Section4Integration.LinearIndependentTransitions.Stage165.previous_upper = upper_164 := rfl
theorem previous_lower_165 : Section4Integration.LinearIndependentTransitions.Stage165.previous_lower = lower_164 := rfl

theorem bounds_165_false : boundsCheck capacity scale 349 upper_164 lower_164 false = true := by
  rw [← previous_upper_165, ← previous_lower_165]
  exact Section4Integration.LinearIndependentTransitions.Stage165.bounds_false

theorem bounds_165_true : boundsCheck capacity scale 349 upper_164 lower_164 true = true := by
  rw [← previous_upper_165, ← previous_lower_165]
  exact Section4Integration.LinearIndependentTransitions.Stage165.bounds_true

theorem step_165 : ∀ b k,
    tableStep capacity scale 165 (binData 416 165) (table capacity upper_164 lower_164) b k ≤
      table capacity upper_165 lower_165 b k := by
  rw [← previous_upper_165, ← previous_lower_165]
  exact Section4Integration.LinearIndependentTransitions.Stage165.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_165 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 165) ≤
      (table capacity upper_165 lower_165 b k : ℝ)/scale := by
  have hd := inputs_actual 416 165 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_164 lower_164 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 349 upper_164 lower_164
      (by decide) (by decide) bounds_165_false bounds_165_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 165 (by decide) scale
    (by decide) (binData 416 165) hd (table capacity upper_164 lower_164)
    (stagePrimes (binData 416) 164) (positive_stage 164 (by decide)) hn gap_164 b k
  have hc : (tableStep capacity scale 165 (binData 416 165)
      (table capacity upper_164 lower_164) b k : ℝ) ≤
        (table capacity upper_165 lower_165 b k : ℝ) := by exact_mod_cast step_165 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_166 : Row := Section4Integration.LinearIndependentTransitions.Stage166.upper
def lower_166 : Row := Section4Integration.LinearIndependentTransitions.Stage166.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_166 : Section4Integration.LinearIndependentTransitions.Stage166.previous_upper = upper_165 := rfl
theorem previous_lower_166 : Section4Integration.LinearIndependentTransitions.Stage166.previous_lower = lower_165 := rfl

theorem bounds_166_false : boundsCheck capacity scale 351 upper_165 lower_165 false = true := by
  rw [← previous_upper_166, ← previous_lower_166]
  exact Section4Integration.LinearIndependentTransitions.Stage166.bounds_false

theorem bounds_166_true : boundsCheck capacity scale 351 upper_165 lower_165 true = true := by
  rw [← previous_upper_166, ← previous_lower_166]
  exact Section4Integration.LinearIndependentTransitions.Stage166.bounds_true

theorem step_166 : ∀ b k,
    tableStep capacity scale 166 (binData 416 166) (table capacity upper_165 lower_165) b k ≤
      table capacity upper_166 lower_166 b k := by
  rw [← previous_upper_166, ← previous_lower_166]
  exact Section4Integration.LinearIndependentTransitions.Stage166.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_166 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 166) ≤
      (table capacity upper_166 lower_166 b k : ℝ)/scale := by
  have hd := inputs_actual 416 166 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_165 lower_165 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 351 upper_165 lower_165
      (by decide) (by decide) bounds_166_false bounds_166_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 166 (by decide) scale
    (by decide) (binData 416 166) hd (table capacity upper_165 lower_165)
    (stagePrimes (binData 416) 165) (positive_stage 165 (by decide)) hn gap_165 b k
  have hc : (tableStep capacity scale 166 (binData 416 166)
      (table capacity upper_165 lower_165) b k : ℝ) ≤
        (table capacity upper_166 lower_166 b k : ℝ) := by exact_mod_cast step_166 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_167 : Row := Section4Integration.LinearIndependentTransitions.Stage167.upper
def lower_167 : Row := Section4Integration.LinearIndependentTransitions.Stage167.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_167 : Section4Integration.LinearIndependentTransitions.Stage167.previous_upper = upper_166 := rfl
theorem previous_lower_167 : Section4Integration.LinearIndependentTransitions.Stage167.previous_lower = lower_166 := rfl

theorem bounds_167_false : boundsCheck capacity scale 353 upper_166 lower_166 false = true := by
  rw [← previous_upper_167, ← previous_lower_167]
  exact Section4Integration.LinearIndependentTransitions.Stage167.bounds_false

theorem bounds_167_true : boundsCheck capacity scale 353 upper_166 lower_166 true = true := by
  rw [← previous_upper_167, ← previous_lower_167]
  exact Section4Integration.LinearIndependentTransitions.Stage167.bounds_true

theorem step_167 : ∀ b k,
    tableStep capacity scale 167 (binData 416 167) (table capacity upper_166 lower_166) b k ≤
      table capacity upper_167 lower_167 b k := by
  rw [← previous_upper_167, ← previous_lower_167]
  exact Section4Integration.LinearIndependentTransitions.Stage167.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_167 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 167) ≤
      (table capacity upper_167 lower_167 b k : ℝ)/scale := by
  have hd := inputs_actual 416 167 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_166 lower_166 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 353 upper_166 lower_166
      (by decide) (by decide) bounds_167_false bounds_167_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 167 (by decide) scale
    (by decide) (binData 416 167) hd (table capacity upper_166 lower_166)
    (stagePrimes (binData 416) 166) (positive_stage 166 (by decide)) hn gap_166 b k
  have hc : (tableStep capacity scale 167 (binData 416 167)
      (table capacity upper_166 lower_166) b k : ℝ) ≤
        (table capacity upper_167 lower_167 b k : ℝ) := by exact_mod_cast step_167 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_168 : Row := Section4Integration.LinearIndependentTransitions.Stage168.upper
def lower_168 : Row := Section4Integration.LinearIndependentTransitions.Stage168.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_168 : Section4Integration.LinearIndependentTransitions.Stage168.previous_upper = upper_167 := rfl
theorem previous_lower_168 : Section4Integration.LinearIndependentTransitions.Stage168.previous_lower = lower_167 := rfl

theorem bounds_168_false : boundsCheck capacity scale 355 upper_167 lower_167 false = true := by
  rw [← previous_upper_168, ← previous_lower_168]
  exact Section4Integration.LinearIndependentTransitions.Stage168.bounds_false

theorem bounds_168_true : boundsCheck capacity scale 355 upper_167 lower_167 true = true := by
  rw [← previous_upper_168, ← previous_lower_168]
  exact Section4Integration.LinearIndependentTransitions.Stage168.bounds_true

theorem step_168 : ∀ b k,
    tableStep capacity scale 168 (binData 416 168) (table capacity upper_167 lower_167) b k ≤
      table capacity upper_168 lower_168 b k := by
  rw [← previous_upper_168, ← previous_lower_168]
  exact Section4Integration.LinearIndependentTransitions.Stage168.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_168 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 168) ≤
      (table capacity upper_168 lower_168 b k : ℝ)/scale := by
  have hd := inputs_actual 416 168 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_167 lower_167 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 355 upper_167 lower_167
      (by decide) (by decide) bounds_168_false bounds_168_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 168 (by decide) scale
    (by decide) (binData 416 168) hd (table capacity upper_167 lower_167)
    (stagePrimes (binData 416) 167) (positive_stage 167 (by decide)) hn gap_167 b k
  have hc : (tableStep capacity scale 168 (binData 416 168)
      (table capacity upper_167 lower_167) b k : ℝ) ≤
        (table capacity upper_168 lower_168 b k : ℝ) := by exact_mod_cast step_168 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_169 : Row := Section4Integration.LinearIndependentTransitions.Stage169.upper
def lower_169 : Row := Section4Integration.LinearIndependentTransitions.Stage169.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_169 : Section4Integration.LinearIndependentTransitions.Stage169.previous_upper = upper_168 := rfl
theorem previous_lower_169 : Section4Integration.LinearIndependentTransitions.Stage169.previous_lower = lower_168 := rfl

theorem bounds_169_false : boundsCheck capacity scale 357 upper_168 lower_168 false = true := by
  rw [← previous_upper_169, ← previous_lower_169]
  exact Section4Integration.LinearIndependentTransitions.Stage169.bounds_false

theorem bounds_169_true : boundsCheck capacity scale 357 upper_168 lower_168 true = true := by
  rw [← previous_upper_169, ← previous_lower_169]
  exact Section4Integration.LinearIndependentTransitions.Stage169.bounds_true

theorem step_169 : ∀ b k,
    tableStep capacity scale 169 (binData 416 169) (table capacity upper_168 lower_168) b k ≤
      table capacity upper_169 lower_169 b k := by
  rw [← previous_upper_169, ← previous_lower_169]
  exact Section4Integration.LinearIndependentTransitions.Stage169.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_169 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 169) ≤
      (table capacity upper_169 lower_169 b k : ℝ)/scale := by
  have hd := inputs_actual 416 169 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_168 lower_168 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 357 upper_168 lower_168
      (by decide) (by decide) bounds_169_false bounds_169_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 169 (by decide) scale
    (by decide) (binData 416 169) hd (table capacity upper_168 lower_168)
    (stagePrimes (binData 416) 168) (positive_stage 168 (by decide)) hn gap_168 b k
  have hc : (tableStep capacity scale 169 (binData 416 169)
      (table capacity upper_168 lower_168) b k : ℝ) ≤
        (table capacity upper_169 lower_169 b k : ℝ) := by exact_mod_cast step_169 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_170 : Row := Section4Integration.LinearIndependentTransitions.Stage170.upper
def lower_170 : Row := Section4Integration.LinearIndependentTransitions.Stage170.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_170 : Section4Integration.LinearIndependentTransitions.Stage170.previous_upper = upper_169 := rfl
theorem previous_lower_170 : Section4Integration.LinearIndependentTransitions.Stage170.previous_lower = lower_169 := rfl

theorem bounds_170_false : boundsCheck capacity scale 360 upper_169 lower_169 false = true := by
  rw [← previous_upper_170, ← previous_lower_170]
  exact Section4Integration.LinearIndependentTransitions.Stage170.bounds_false

theorem bounds_170_true : boundsCheck capacity scale 360 upper_169 lower_169 true = true := by
  rw [← previous_upper_170, ← previous_lower_170]
  exact Section4Integration.LinearIndependentTransitions.Stage170.bounds_true

theorem step_170 : ∀ b k,
    tableStep capacity scale 170 (binData 416 170) (table capacity upper_169 lower_169) b k ≤
      table capacity upper_170 lower_170 b k := by
  rw [← previous_upper_170, ← previous_lower_170]
  exact Section4Integration.LinearIndependentTransitions.Stage170.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_170 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 170) ≤
      (table capacity upper_170 lower_170 b k : ℝ)/scale := by
  have hd := inputs_actual 416 170 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_169 lower_169 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 360 upper_169 lower_169
      (by decide) (by decide) bounds_170_false bounds_170_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 170 (by decide) scale
    (by decide) (binData 416 170) hd (table capacity upper_169 lower_169)
    (stagePrimes (binData 416) 169) (positive_stage 169 (by decide)) hn gap_169 b k
  have hc : (tableStep capacity scale 170 (binData 416 170)
      (table capacity upper_169 lower_169) b k : ℝ) ≤
        (table capacity upper_170 lower_170 b k : ℝ) := by exact_mod_cast step_170 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_171 : Row := Section4Integration.LinearIndependentTransitions.Stage171.upper
def lower_171 : Row := Section4Integration.LinearIndependentTransitions.Stage171.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_171 : Section4Integration.LinearIndependentTransitions.Stage171.previous_upper = upper_170 := rfl
theorem previous_lower_171 : Section4Integration.LinearIndependentTransitions.Stage171.previous_lower = lower_170 := rfl

theorem bounds_171_false : boundsCheck capacity scale 362 upper_170 lower_170 false = true := by
  rw [← previous_upper_171, ← previous_lower_171]
  exact Section4Integration.LinearIndependentTransitions.Stage171.bounds_false

theorem bounds_171_true : boundsCheck capacity scale 362 upper_170 lower_170 true = true := by
  rw [← previous_upper_171, ← previous_lower_171]
  exact Section4Integration.LinearIndependentTransitions.Stage171.bounds_true

theorem step_171 : ∀ b k,
    tableStep capacity scale 171 (binData 416 171) (table capacity upper_170 lower_170) b k ≤
      table capacity upper_171 lower_171 b k := by
  rw [← previous_upper_171, ← previous_lower_171]
  exact Section4Integration.LinearIndependentTransitions.Stage171.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_171 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 171) ≤
      (table capacity upper_171 lower_171 b k : ℝ)/scale := by
  have hd := inputs_actual 416 171 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_170 lower_170 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 362 upper_170 lower_170
      (by decide) (by decide) bounds_171_false bounds_171_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 171 (by decide) scale
    (by decide) (binData 416 171) hd (table capacity upper_170 lower_170)
    (stagePrimes (binData 416) 170) (positive_stage 170 (by decide)) hn gap_170 b k
  have hc : (tableStep capacity scale 171 (binData 416 171)
      (table capacity upper_170 lower_170) b k : ℝ) ≤
        (table capacity upper_171 lower_171 b k : ℝ) := by exact_mod_cast step_171 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_172 : Row := Section4Integration.LinearIndependentTransitions.Stage172.upper
def lower_172 : Row := Section4Integration.LinearIndependentTransitions.Stage172.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_172 : Section4Integration.LinearIndependentTransitions.Stage172.previous_upper = upper_171 := rfl
theorem previous_lower_172 : Section4Integration.LinearIndependentTransitions.Stage172.previous_lower = lower_171 := rfl

theorem bounds_172_false : boundsCheck capacity scale 364 upper_171 lower_171 false = true := by
  rw [← previous_upper_172, ← previous_lower_172]
  exact Section4Integration.LinearIndependentTransitions.Stage172.bounds_false

theorem bounds_172_true : boundsCheck capacity scale 364 upper_171 lower_171 true = true := by
  rw [← previous_upper_172, ← previous_lower_172]
  exact Section4Integration.LinearIndependentTransitions.Stage172.bounds_true

theorem step_172 : ∀ b k,
    tableStep capacity scale 172 (binData 416 172) (table capacity upper_171 lower_171) b k ≤
      table capacity upper_172 lower_172 b k := by
  rw [← previous_upper_172, ← previous_lower_172]
  exact Section4Integration.LinearIndependentTransitions.Stage172.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_172 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 172) ≤
      (table capacity upper_172 lower_172 b k : ℝ)/scale := by
  have hd := inputs_actual 416 172 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_171 lower_171 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 364 upper_171 lower_171
      (by decide) (by decide) bounds_172_false bounds_172_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 172 (by decide) scale
    (by decide) (binData 416 172) hd (table capacity upper_171 lower_171)
    (stagePrimes (binData 416) 171) (positive_stage 171 (by decide)) hn gap_171 b k
  have hc : (tableStep capacity scale 172 (binData 416 172)
      (table capacity upper_171 lower_171) b k : ℝ) ≤
        (table capacity upper_172 lower_172 b k : ℝ) := by exact_mod_cast step_172 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_173 : Row := Section4Integration.LinearIndependentTransitions.Stage173.upper
def lower_173 : Row := Section4Integration.LinearIndependentTransitions.Stage173.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_173 : Section4Integration.LinearIndependentTransitions.Stage173.previous_upper = upper_172 := rfl
theorem previous_lower_173 : Section4Integration.LinearIndependentTransitions.Stage173.previous_lower = lower_172 := rfl

theorem bounds_173_false : boundsCheck capacity scale 366 upper_172 lower_172 false = true := by
  rw [← previous_upper_173, ← previous_lower_173]
  exact Section4Integration.LinearIndependentTransitions.Stage173.bounds_false

theorem bounds_173_true : boundsCheck capacity scale 366 upper_172 lower_172 true = true := by
  rw [← previous_upper_173, ← previous_lower_173]
  exact Section4Integration.LinearIndependentTransitions.Stage173.bounds_true

theorem step_173 : ∀ b k,
    tableStep capacity scale 173 (binData 416 173) (table capacity upper_172 lower_172) b k ≤
      table capacity upper_173 lower_173 b k := by
  rw [← previous_upper_173, ← previous_lower_173]
  exact Section4Integration.LinearIndependentTransitions.Stage173.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_173 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 173) ≤
      (table capacity upper_173 lower_173 b k : ℝ)/scale := by
  have hd := inputs_actual 416 173 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_172 lower_172 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 366 upper_172 lower_172
      (by decide) (by decide) bounds_173_false bounds_173_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 173 (by decide) scale
    (by decide) (binData 416 173) hd (table capacity upper_172 lower_172)
    (stagePrimes (binData 416) 172) (positive_stage 172 (by decide)) hn gap_172 b k
  have hc : (tableStep capacity scale 173 (binData 416 173)
      (table capacity upper_172 lower_172) b k : ℝ) ≤
        (table capacity upper_173 lower_173 b k : ℝ) := by exact_mod_cast step_173 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_174 : Row := Section4Integration.LinearIndependentTransitions.Stage174.upper
def lower_174 : Row := Section4Integration.LinearIndependentTransitions.Stage174.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_174 : Section4Integration.LinearIndependentTransitions.Stage174.previous_upper = upper_173 := rfl
theorem previous_lower_174 : Section4Integration.LinearIndependentTransitions.Stage174.previous_lower = lower_173 := rfl

theorem bounds_174_false : boundsCheck capacity scale 368 upper_173 lower_173 false = true := by
  rw [← previous_upper_174, ← previous_lower_174]
  exact Section4Integration.LinearIndependentTransitions.Stage174.bounds_false

theorem bounds_174_true : boundsCheck capacity scale 368 upper_173 lower_173 true = true := by
  rw [← previous_upper_174, ← previous_lower_174]
  exact Section4Integration.LinearIndependentTransitions.Stage174.bounds_true

theorem step_174 : ∀ b k,
    tableStep capacity scale 174 (binData 416 174) (table capacity upper_173 lower_173) b k ≤
      table capacity upper_174 lower_174 b k := by
  rw [← previous_upper_174, ← previous_lower_174]
  exact Section4Integration.LinearIndependentTransitions.Stage174.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_174 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 174) ≤
      (table capacity upper_174 lower_174 b k : ℝ)/scale := by
  have hd := inputs_actual 416 174 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_173 lower_173 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 368 upper_173 lower_173
      (by decide) (by decide) bounds_174_false bounds_174_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 174 (by decide) scale
    (by decide) (binData 416 174) hd (table capacity upper_173 lower_173)
    (stagePrimes (binData 416) 173) (positive_stage 173 (by decide)) hn gap_173 b k
  have hc : (tableStep capacity scale 174 (binData 416 174)
      (table capacity upper_173 lower_173) b k : ℝ) ≤
        (table capacity upper_174 lower_174 b k : ℝ) := by exact_mod_cast step_174 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_175 : Row := Section4Integration.LinearIndependentTransitions.Stage175.upper
def lower_175 : Row := Section4Integration.LinearIndependentTransitions.Stage175.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_175 : Section4Integration.LinearIndependentTransitions.Stage175.previous_upper = upper_174 := rfl
theorem previous_lower_175 : Section4Integration.LinearIndependentTransitions.Stage175.previous_lower = lower_174 := rfl

theorem bounds_175_false : boundsCheck capacity scale 370 upper_174 lower_174 false = true := by
  rw [← previous_upper_175, ← previous_lower_175]
  exact Section4Integration.LinearIndependentTransitions.Stage175.bounds_false

theorem bounds_175_true : boundsCheck capacity scale 370 upper_174 lower_174 true = true := by
  rw [← previous_upper_175, ← previous_lower_175]
  exact Section4Integration.LinearIndependentTransitions.Stage175.bounds_true

theorem step_175 : ∀ b k,
    tableStep capacity scale 175 (binData 416 175) (table capacity upper_174 lower_174) b k ≤
      table capacity upper_175 lower_175 b k := by
  rw [← previous_upper_175, ← previous_lower_175]
  exact Section4Integration.LinearIndependentTransitions.Stage175.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_175 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 175) ≤
      (table capacity upper_175 lower_175 b k : ℝ)/scale := by
  have hd := inputs_actual 416 175 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_174 lower_174 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 370 upper_174 lower_174
      (by decide) (by decide) bounds_175_false bounds_175_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 175 (by decide) scale
    (by decide) (binData 416 175) hd (table capacity upper_174 lower_174)
    (stagePrimes (binData 416) 174) (positive_stage 174 (by decide)) hn gap_174 b k
  have hc : (tableStep capacity scale 175 (binData 416 175)
      (table capacity upper_174 lower_174) b k : ℝ) ≤
        (table capacity upper_175 lower_175 b k : ℝ) := by exact_mod_cast step_175 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_176 : Row := Section4Integration.LinearIndependentTransitions.Stage176.upper
def lower_176 : Row := Section4Integration.LinearIndependentTransitions.Stage176.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_176 : Section4Integration.LinearIndependentTransitions.Stage176.previous_upper = upper_175 := rfl
theorem previous_lower_176 : Section4Integration.LinearIndependentTransitions.Stage176.previous_lower = lower_175 := rfl

theorem bounds_176_false : boundsCheck capacity scale 372 upper_175 lower_175 false = true := by
  rw [← previous_upper_176, ← previous_lower_176]
  exact Section4Integration.LinearIndependentTransitions.Stage176.bounds_false

theorem bounds_176_true : boundsCheck capacity scale 372 upper_175 lower_175 true = true := by
  rw [← previous_upper_176, ← previous_lower_176]
  exact Section4Integration.LinearIndependentTransitions.Stage176.bounds_true

theorem step_176 : ∀ b k,
    tableStep capacity scale 176 (binData 416 176) (table capacity upper_175 lower_175) b k ≤
      table capacity upper_176 lower_176 b k := by
  rw [← previous_upper_176, ← previous_lower_176]
  exact Section4Integration.LinearIndependentTransitions.Stage176.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_176 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 176) ≤
      (table capacity upper_176 lower_176 b k : ℝ)/scale := by
  have hd := inputs_actual 416 176 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_175 lower_175 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 372 upper_175 lower_175
      (by decide) (by decide) bounds_176_false bounds_176_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 176 (by decide) scale
    (by decide) (binData 416 176) hd (table capacity upper_175 lower_175)
    (stagePrimes (binData 416) 175) (positive_stage 175 (by decide)) hn gap_175 b k
  have hc : (tableStep capacity scale 176 (binData 416 176)
      (table capacity upper_175 lower_175) b k : ℝ) ≤
        (table capacity upper_176 lower_176 b k : ℝ) := by exact_mod_cast step_176 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_177 : Row := Section4Integration.LinearIndependentTransitions.Stage177.upper
def lower_177 : Row := Section4Integration.LinearIndependentTransitions.Stage177.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_177 : Section4Integration.LinearIndependentTransitions.Stage177.previous_upper = upper_176 := rfl
theorem previous_lower_177 : Section4Integration.LinearIndependentTransitions.Stage177.previous_lower = lower_176 := rfl

theorem bounds_177_false : boundsCheck capacity scale 374 upper_176 lower_176 false = true := by
  rw [← previous_upper_177, ← previous_lower_177]
  exact Section4Integration.LinearIndependentTransitions.Stage177.bounds_false

theorem bounds_177_true : boundsCheck capacity scale 374 upper_176 lower_176 true = true := by
  rw [← previous_upper_177, ← previous_lower_177]
  exact Section4Integration.LinearIndependentTransitions.Stage177.bounds_true

theorem step_177 : ∀ b k,
    tableStep capacity scale 177 (binData 416 177) (table capacity upper_176 lower_176) b k ≤
      table capacity upper_177 lower_177 b k := by
  rw [← previous_upper_177, ← previous_lower_177]
  exact Section4Integration.LinearIndependentTransitions.Stage177.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_177 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 177) ≤
      (table capacity upper_177 lower_177 b k : ℝ)/scale := by
  have hd := inputs_actual 416 177 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_176 lower_176 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 374 upper_176 lower_176
      (by decide) (by decide) bounds_177_false bounds_177_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 177 (by decide) scale
    (by decide) (binData 416 177) hd (table capacity upper_176 lower_176)
    (stagePrimes (binData 416) 176) (positive_stage 176 (by decide)) hn gap_176 b k
  have hc : (tableStep capacity scale 177 (binData 416 177)
      (table capacity upper_176 lower_176) b k : ℝ) ≤
        (table capacity upper_177 lower_177 b k : ℝ) := by exact_mod_cast step_177 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_178 : Row := Section4Integration.LinearIndependentTransitions.Stage178.upper
def lower_178 : Row := Section4Integration.LinearIndependentTransitions.Stage178.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_178 : Section4Integration.LinearIndependentTransitions.Stage178.previous_upper = upper_177 := rfl
theorem previous_lower_178 : Section4Integration.LinearIndependentTransitions.Stage178.previous_lower = lower_177 := rfl

theorem bounds_178_false : boundsCheck capacity scale 377 upper_177 lower_177 false = true := by
  rw [← previous_upper_178, ← previous_lower_178]
  exact Section4Integration.LinearIndependentTransitions.Stage178.bounds_false

theorem bounds_178_true : boundsCheck capacity scale 377 upper_177 lower_177 true = true := by
  rw [← previous_upper_178, ← previous_lower_178]
  exact Section4Integration.LinearIndependentTransitions.Stage178.bounds_true

theorem step_178 : ∀ b k,
    tableStep capacity scale 178 (binData 416 178) (table capacity upper_177 lower_177) b k ≤
      table capacity upper_178 lower_178 b k := by
  rw [← previous_upper_178, ← previous_lower_178]
  exact Section4Integration.LinearIndependentTransitions.Stage178.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_178 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 178) ≤
      (table capacity upper_178 lower_178 b k : ℝ)/scale := by
  have hd := inputs_actual 416 178 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_177 lower_177 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 377 upper_177 lower_177
      (by decide) (by decide) bounds_178_false bounds_178_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 178 (by decide) scale
    (by decide) (binData 416 178) hd (table capacity upper_177 lower_177)
    (stagePrimes (binData 416) 177) (positive_stage 177 (by decide)) hn gap_177 b k
  have hc : (tableStep capacity scale 178 (binData 416 178)
      (table capacity upper_177 lower_177) b k : ℝ) ≤
        (table capacity upper_178 lower_178 b k : ℝ) := by exact_mod_cast step_178 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_179 : Row := Section4Integration.LinearIndependentTransitions.Stage179.upper
def lower_179 : Row := Section4Integration.LinearIndependentTransitions.Stage179.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_179 : Section4Integration.LinearIndependentTransitions.Stage179.previous_upper = upper_178 := rfl
theorem previous_lower_179 : Section4Integration.LinearIndependentTransitions.Stage179.previous_lower = lower_178 := rfl

theorem bounds_179_false : boundsCheck capacity scale 379 upper_178 lower_178 false = true := by
  rw [← previous_upper_179, ← previous_lower_179]
  exact Section4Integration.LinearIndependentTransitions.Stage179.bounds_false

theorem bounds_179_true : boundsCheck capacity scale 379 upper_178 lower_178 true = true := by
  rw [← previous_upper_179, ← previous_lower_179]
  exact Section4Integration.LinearIndependentTransitions.Stage179.bounds_true

theorem step_179 : ∀ b k,
    tableStep capacity scale 179 (binData 416 179) (table capacity upper_178 lower_178) b k ≤
      table capacity upper_179 lower_179 b k := by
  rw [← previous_upper_179, ← previous_lower_179]
  exact Section4Integration.LinearIndependentTransitions.Stage179.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_179 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 179) ≤
      (table capacity upper_179 lower_179 b k : ℝ)/scale := by
  have hd := inputs_actual 416 179 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_178 lower_178 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 379 upper_178 lower_178
      (by decide) (by decide) bounds_179_false bounds_179_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 179 (by decide) scale
    (by decide) (binData 416 179) hd (table capacity upper_178 lower_178)
    (stagePrimes (binData 416) 178) (positive_stage 178 (by decide)) hn gap_178 b k
  have hc : (tableStep capacity scale 179 (binData 416 179)
      (table capacity upper_178 lower_178) b k : ℝ) ≤
        (table capacity upper_179 lower_179 b k : ℝ) := by exact_mod_cast step_179 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_180 : Row := Section4Integration.LinearIndependentTransitions.Stage180.upper
def lower_180 : Row := Section4Integration.LinearIndependentTransitions.Stage180.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_180 : Section4Integration.LinearIndependentTransitions.Stage180.previous_upper = upper_179 := rfl
theorem previous_lower_180 : Section4Integration.LinearIndependentTransitions.Stage180.previous_lower = lower_179 := rfl

theorem bounds_180_false : boundsCheck capacity scale 381 upper_179 lower_179 false = true := by
  rw [← previous_upper_180, ← previous_lower_180]
  exact Section4Integration.LinearIndependentTransitions.Stage180.bounds_false

theorem bounds_180_true : boundsCheck capacity scale 381 upper_179 lower_179 true = true := by
  rw [← previous_upper_180, ← previous_lower_180]
  exact Section4Integration.LinearIndependentTransitions.Stage180.bounds_true

theorem step_180 : ∀ b k,
    tableStep capacity scale 180 (binData 416 180) (table capacity upper_179 lower_179) b k ≤
      table capacity upper_180 lower_180 b k := by
  rw [← previous_upper_180, ← previous_lower_180]
  exact Section4Integration.LinearIndependentTransitions.Stage180.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_180 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 180) ≤
      (table capacity upper_180 lower_180 b k : ℝ)/scale := by
  have hd := inputs_actual 416 180 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_179 lower_179 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 381 upper_179 lower_179
      (by decide) (by decide) bounds_180_false bounds_180_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 180 (by decide) scale
    (by decide) (binData 416 180) hd (table capacity upper_179 lower_179)
    (stagePrimes (binData 416) 179) (positive_stage 179 (by decide)) hn gap_179 b k
  have hc : (tableStep capacity scale 180 (binData 416 180)
      (table capacity upper_179 lower_179) b k : ℝ) ≤
        (table capacity upper_180 lower_180 b k : ℝ) := by exact_mod_cast step_180 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_181 : Row := Section4Integration.LinearIndependentTransitions.Stage181.upper
def lower_181 : Row := Section4Integration.LinearIndependentTransitions.Stage181.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_181 : Section4Integration.LinearIndependentTransitions.Stage181.previous_upper = upper_180 := rfl
theorem previous_lower_181 : Section4Integration.LinearIndependentTransitions.Stage181.previous_lower = lower_180 := rfl

theorem bounds_181_false : boundsCheck capacity scale 383 upper_180 lower_180 false = true := by
  rw [← previous_upper_181, ← previous_lower_181]
  exact Section4Integration.LinearIndependentTransitions.Stage181.bounds_false

theorem bounds_181_true : boundsCheck capacity scale 383 upper_180 lower_180 true = true := by
  rw [← previous_upper_181, ← previous_lower_181]
  exact Section4Integration.LinearIndependentTransitions.Stage181.bounds_true

theorem step_181 : ∀ b k,
    tableStep capacity scale 181 (binData 416 181) (table capacity upper_180 lower_180) b k ≤
      table capacity upper_181 lower_181 b k := by
  rw [← previous_upper_181, ← previous_lower_181]
  exact Section4Integration.LinearIndependentTransitions.Stage181.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_181 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 181) ≤
      (table capacity upper_181 lower_181 b k : ℝ)/scale := by
  have hd := inputs_actual 416 181 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_180 lower_180 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 383 upper_180 lower_180
      (by decide) (by decide) bounds_181_false bounds_181_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 181 (by decide) scale
    (by decide) (binData 416 181) hd (table capacity upper_180 lower_180)
    (stagePrimes (binData 416) 180) (positive_stage 180 (by decide)) hn gap_180 b k
  have hc : (tableStep capacity scale 181 (binData 416 181)
      (table capacity upper_180 lower_180) b k : ℝ) ≤
        (table capacity upper_181 lower_181 b k : ℝ) := by exact_mod_cast step_181 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_182 : Row := Section4Integration.LinearIndependentTransitions.Stage182.upper
def lower_182 : Row := Section4Integration.LinearIndependentTransitions.Stage182.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_182 : Section4Integration.LinearIndependentTransitions.Stage182.previous_upper = upper_181 := rfl
theorem previous_lower_182 : Section4Integration.LinearIndependentTransitions.Stage182.previous_lower = lower_181 := rfl

theorem bounds_182_false : boundsCheck capacity scale 385 upper_181 lower_181 false = true := by
  rw [← previous_upper_182, ← previous_lower_182]
  exact Section4Integration.LinearIndependentTransitions.Stage182.bounds_false

theorem bounds_182_true : boundsCheck capacity scale 385 upper_181 lower_181 true = true := by
  rw [← previous_upper_182, ← previous_lower_182]
  exact Section4Integration.LinearIndependentTransitions.Stage182.bounds_true

theorem step_182 : ∀ b k,
    tableStep capacity scale 182 (binData 416 182) (table capacity upper_181 lower_181) b k ≤
      table capacity upper_182 lower_182 b k := by
  rw [← previous_upper_182, ← previous_lower_182]
  exact Section4Integration.LinearIndependentTransitions.Stage182.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_182 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 182) ≤
      (table capacity upper_182 lower_182 b k : ℝ)/scale := by
  have hd := inputs_actual 416 182 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_181 lower_181 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 385 upper_181 lower_181
      (by decide) (by decide) bounds_182_false bounds_182_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 182 (by decide) scale
    (by decide) (binData 416 182) hd (table capacity upper_181 lower_181)
    (stagePrimes (binData 416) 181) (positive_stage 181 (by decide)) hn gap_181 b k
  have hc : (tableStep capacity scale 182 (binData 416 182)
      (table capacity upper_181 lower_181) b k : ℝ) ≤
        (table capacity upper_182 lower_182 b k : ℝ) := by exact_mod_cast step_182 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_183 : Row := Section4Integration.LinearIndependentTransitions.Stage183.upper
def lower_183 : Row := Section4Integration.LinearIndependentTransitions.Stage183.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_183 : Section4Integration.LinearIndependentTransitions.Stage183.previous_upper = upper_182 := rfl
theorem previous_lower_183 : Section4Integration.LinearIndependentTransitions.Stage183.previous_lower = lower_182 := rfl

theorem bounds_183_false : boundsCheck capacity scale 387 upper_182 lower_182 false = true := by
  rw [← previous_upper_183, ← previous_lower_183]
  exact Section4Integration.LinearIndependentTransitions.Stage183.bounds_false

theorem bounds_183_true : boundsCheck capacity scale 387 upper_182 lower_182 true = true := by
  rw [← previous_upper_183, ← previous_lower_183]
  exact Section4Integration.LinearIndependentTransitions.Stage183.bounds_true

theorem step_183 : ∀ b k,
    tableStep capacity scale 183 (binData 416 183) (table capacity upper_182 lower_182) b k ≤
      table capacity upper_183 lower_183 b k := by
  rw [← previous_upper_183, ← previous_lower_183]
  exact Section4Integration.LinearIndependentTransitions.Stage183.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_183 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 183) ≤
      (table capacity upper_183 lower_183 b k : ℝ)/scale := by
  have hd := inputs_actual 416 183 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_182 lower_182 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 387 upper_182 lower_182
      (by decide) (by decide) bounds_183_false bounds_183_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 183 (by decide) scale
    (by decide) (binData 416 183) hd (table capacity upper_182 lower_182)
    (stagePrimes (binData 416) 182) (positive_stage 182 (by decide)) hn gap_182 b k
  have hc : (tableStep capacity scale 183 (binData 416 183)
      (table capacity upper_182 lower_182) b k : ℝ) ≤
        (table capacity upper_183 lower_183 b k : ℝ) := by exact_mod_cast step_183 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_184 : Row := Section4Integration.LinearIndependentTransitions.Stage184.upper
def lower_184 : Row := Section4Integration.LinearIndependentTransitions.Stage184.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_184 : Section4Integration.LinearIndependentTransitions.Stage184.previous_upper = upper_183 := rfl
theorem previous_lower_184 : Section4Integration.LinearIndependentTransitions.Stage184.previous_lower = lower_183 := rfl

theorem bounds_184_false : boundsCheck capacity scale 389 upper_183 lower_183 false = true := by
  rw [← previous_upper_184, ← previous_lower_184]
  exact Section4Integration.LinearIndependentTransitions.Stage184.bounds_false

theorem bounds_184_true : boundsCheck capacity scale 389 upper_183 lower_183 true = true := by
  rw [← previous_upper_184, ← previous_lower_184]
  exact Section4Integration.LinearIndependentTransitions.Stage184.bounds_true

theorem step_184 : ∀ b k,
    tableStep capacity scale 184 (binData 416 184) (table capacity upper_183 lower_183) b k ≤
      table capacity upper_184 lower_184 b k := by
  rw [← previous_upper_184, ← previous_lower_184]
  exact Section4Integration.LinearIndependentTransitions.Stage184.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_184 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 184) ≤
      (table capacity upper_184 lower_184 b k : ℝ)/scale := by
  have hd := inputs_actual 416 184 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_183 lower_183 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 389 upper_183 lower_183
      (by decide) (by decide) bounds_184_false bounds_184_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 184 (by decide) scale
    (by decide) (binData 416 184) hd (table capacity upper_183 lower_183)
    (stagePrimes (binData 416) 183) (positive_stage 183 (by decide)) hn gap_183 b k
  have hc : (tableStep capacity scale 184 (binData 416 184)
      (table capacity upper_183 lower_183) b k : ℝ) ≤
        (table capacity upper_184 lower_184 b k : ℝ) := by exact_mod_cast step_184 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_185 : Row := Section4Integration.LinearIndependentTransitions.Stage185.upper
def lower_185 : Row := Section4Integration.LinearIndependentTransitions.Stage185.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_185 : Section4Integration.LinearIndependentTransitions.Stage185.previous_upper = upper_184 := rfl
theorem previous_lower_185 : Section4Integration.LinearIndependentTransitions.Stage185.previous_lower = lower_184 := rfl

theorem bounds_185_false : boundsCheck capacity scale 391 upper_184 lower_184 false = true := by
  rw [← previous_upper_185, ← previous_lower_185]
  exact Section4Integration.LinearIndependentTransitions.Stage185.bounds_false

theorem bounds_185_true : boundsCheck capacity scale 391 upper_184 lower_184 true = true := by
  rw [← previous_upper_185, ← previous_lower_185]
  exact Section4Integration.LinearIndependentTransitions.Stage185.bounds_true

theorem step_185 : ∀ b k,
    tableStep capacity scale 185 (binData 416 185) (table capacity upper_184 lower_184) b k ≤
      table capacity upper_185 lower_185 b k := by
  rw [← previous_upper_185, ← previous_lower_185]
  exact Section4Integration.LinearIndependentTransitions.Stage185.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_185 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 185) ≤
      (table capacity upper_185 lower_185 b k : ℝ)/scale := by
  have hd := inputs_actual 416 185 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_184 lower_184 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 391 upper_184 lower_184
      (by decide) (by decide) bounds_185_false bounds_185_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 185 (by decide) scale
    (by decide) (binData 416 185) hd (table capacity upper_184 lower_184)
    (stagePrimes (binData 416) 184) (positive_stage 184 (by decide)) hn gap_184 b k
  have hc : (tableStep capacity scale 185 (binData 416 185)
      (table capacity upper_184 lower_184) b k : ℝ) ≤
        (table capacity upper_185 lower_185 b k : ℝ) := by exact_mod_cast step_185 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_186 : Row := Section4Integration.LinearIndependentTransitions.Stage186.upper
def lower_186 : Row := Section4Integration.LinearIndependentTransitions.Stage186.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_186 : Section4Integration.LinearIndependentTransitions.Stage186.previous_upper = upper_185 := rfl
theorem previous_lower_186 : Section4Integration.LinearIndependentTransitions.Stage186.previous_lower = lower_185 := rfl

theorem bounds_186_false : boundsCheck capacity scale 394 upper_185 lower_185 false = true := by
  rw [← previous_upper_186, ← previous_lower_186]
  exact Section4Integration.LinearIndependentTransitions.Stage186.bounds_false

theorem bounds_186_true : boundsCheck capacity scale 394 upper_185 lower_185 true = true := by
  rw [← previous_upper_186, ← previous_lower_186]
  exact Section4Integration.LinearIndependentTransitions.Stage186.bounds_true

theorem step_186 : ∀ b k,
    tableStep capacity scale 186 (binData 416 186) (table capacity upper_185 lower_185) b k ≤
      table capacity upper_186 lower_186 b k := by
  rw [← previous_upper_186, ← previous_lower_186]
  exact Section4Integration.LinearIndependentTransitions.Stage186.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_186 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 186) ≤
      (table capacity upper_186 lower_186 b k : ℝ)/scale := by
  have hd := inputs_actual 416 186 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_185 lower_185 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 394 upper_185 lower_185
      (by decide) (by decide) bounds_186_false bounds_186_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 186 (by decide) scale
    (by decide) (binData 416 186) hd (table capacity upper_185 lower_185)
    (stagePrimes (binData 416) 185) (positive_stage 185 (by decide)) hn gap_185 b k
  have hc : (tableStep capacity scale 186 (binData 416 186)
      (table capacity upper_185 lower_185) b k : ℝ) ≤
        (table capacity upper_186 lower_186 b k : ℝ) := by exact_mod_cast step_186 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_187 : Row := Section4Integration.LinearIndependentTransitions.Stage187.upper
def lower_187 : Row := Section4Integration.LinearIndependentTransitions.Stage187.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_187 : Section4Integration.LinearIndependentTransitions.Stage187.previous_upper = upper_186 := rfl
theorem previous_lower_187 : Section4Integration.LinearIndependentTransitions.Stage187.previous_lower = lower_186 := rfl

theorem bounds_187_false : boundsCheck capacity scale 396 upper_186 lower_186 false = true := by
  rw [← previous_upper_187, ← previous_lower_187]
  exact Section4Integration.LinearIndependentTransitions.Stage187.bounds_false

theorem bounds_187_true : boundsCheck capacity scale 396 upper_186 lower_186 true = true := by
  rw [← previous_upper_187, ← previous_lower_187]
  exact Section4Integration.LinearIndependentTransitions.Stage187.bounds_true

theorem step_187 : ∀ b k,
    tableStep capacity scale 187 (binData 416 187) (table capacity upper_186 lower_186) b k ≤
      table capacity upper_187 lower_187 b k := by
  rw [← previous_upper_187, ← previous_lower_187]
  exact Section4Integration.LinearIndependentTransitions.Stage187.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_187 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 187) ≤
      (table capacity upper_187 lower_187 b k : ℝ)/scale := by
  have hd := inputs_actual 416 187 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_186 lower_186 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 396 upper_186 lower_186
      (by decide) (by decide) bounds_187_false bounds_187_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 187 (by decide) scale
    (by decide) (binData 416 187) hd (table capacity upper_186 lower_186)
    (stagePrimes (binData 416) 186) (positive_stage 186 (by decide)) hn gap_186 b k
  have hc : (tableStep capacity scale 187 (binData 416 187)
      (table capacity upper_186 lower_186) b k : ℝ) ≤
        (table capacity upper_187 lower_187 b k : ℝ) := by exact_mod_cast step_187 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_188 : Row := Section4Integration.LinearIndependentTransitions.Stage188.upper
def lower_188 : Row := Section4Integration.LinearIndependentTransitions.Stage188.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_188 : Section4Integration.LinearIndependentTransitions.Stage188.previous_upper = upper_187 := rfl
theorem previous_lower_188 : Section4Integration.LinearIndependentTransitions.Stage188.previous_lower = lower_187 := rfl

theorem bounds_188_false : boundsCheck capacity scale 398 upper_187 lower_187 false = true := by
  rw [← previous_upper_188, ← previous_lower_188]
  exact Section4Integration.LinearIndependentTransitions.Stage188.bounds_false

theorem bounds_188_true : boundsCheck capacity scale 398 upper_187 lower_187 true = true := by
  rw [← previous_upper_188, ← previous_lower_188]
  exact Section4Integration.LinearIndependentTransitions.Stage188.bounds_true

theorem step_188 : ∀ b k,
    tableStep capacity scale 188 (binData 416 188) (table capacity upper_187 lower_187) b k ≤
      table capacity upper_188 lower_188 b k := by
  rw [← previous_upper_188, ← previous_lower_188]
  exact Section4Integration.LinearIndependentTransitions.Stage188.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_188 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 188) ≤
      (table capacity upper_188 lower_188 b k : ℝ)/scale := by
  have hd := inputs_actual 416 188 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_187 lower_187 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 398 upper_187 lower_187
      (by decide) (by decide) bounds_188_false bounds_188_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 188 (by decide) scale
    (by decide) (binData 416 188) hd (table capacity upper_187 lower_187)
    (stagePrimes (binData 416) 187) (positive_stage 187 (by decide)) hn gap_187 b k
  have hc : (tableStep capacity scale 188 (binData 416 188)
      (table capacity upper_187 lower_187) b k : ℝ) ≤
        (table capacity upper_188 lower_188 b k : ℝ) := by exact_mod_cast step_188 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_189 : Row := Section4Integration.LinearIndependentTransitions.Stage189.upper
def lower_189 : Row := Section4Integration.LinearIndependentTransitions.Stage189.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_189 : Section4Integration.LinearIndependentTransitions.Stage189.previous_upper = upper_188 := rfl
theorem previous_lower_189 : Section4Integration.LinearIndependentTransitions.Stage189.previous_lower = lower_188 := rfl

theorem bounds_189_false : boundsCheck capacity scale 400 upper_188 lower_188 false = true := by
  rw [← previous_upper_189, ← previous_lower_189]
  exact Section4Integration.LinearIndependentTransitions.Stage189.bounds_false

theorem bounds_189_true : boundsCheck capacity scale 400 upper_188 lower_188 true = true := by
  rw [← previous_upper_189, ← previous_lower_189]
  exact Section4Integration.LinearIndependentTransitions.Stage189.bounds_true

theorem step_189 : ∀ b k,
    tableStep capacity scale 189 (binData 416 189) (table capacity upper_188 lower_188) b k ≤
      table capacity upper_189 lower_189 b k := by
  rw [← previous_upper_189, ← previous_lower_189]
  exact Section4Integration.LinearIndependentTransitions.Stage189.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_189 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 189) ≤
      (table capacity upper_189 lower_189 b k : ℝ)/scale := by
  have hd := inputs_actual 416 189 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_188 lower_188 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 400 upper_188 lower_188
      (by decide) (by decide) bounds_189_false bounds_189_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 189 (by decide) scale
    (by decide) (binData 416 189) hd (table capacity upper_188 lower_188)
    (stagePrimes (binData 416) 188) (positive_stage 188 (by decide)) hn gap_188 b k
  have hc : (tableStep capacity scale 189 (binData 416 189)
      (table capacity upper_188 lower_188) b k : ℝ) ≤
        (table capacity upper_189 lower_189 b k : ℝ) := by exact_mod_cast step_189 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_190 : Row := Section4Integration.LinearIndependentTransitions.Stage190.upper
def lower_190 : Row := Section4Integration.LinearIndependentTransitions.Stage190.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_190 : Section4Integration.LinearIndependentTransitions.Stage190.previous_upper = upper_189 := rfl
theorem previous_lower_190 : Section4Integration.LinearIndependentTransitions.Stage190.previous_lower = lower_189 := rfl

theorem bounds_190_false : boundsCheck capacity scale 402 upper_189 lower_189 false = true := by
  rw [← previous_upper_190, ← previous_lower_190]
  exact Section4Integration.LinearIndependentTransitions.Stage190.bounds_false

theorem bounds_190_true : boundsCheck capacity scale 402 upper_189 lower_189 true = true := by
  rw [← previous_upper_190, ← previous_lower_190]
  exact Section4Integration.LinearIndependentTransitions.Stage190.bounds_true

theorem step_190 : ∀ b k,
    tableStep capacity scale 190 (binData 416 190) (table capacity upper_189 lower_189) b k ≤
      table capacity upper_190 lower_190 b k := by
  rw [← previous_upper_190, ← previous_lower_190]
  exact Section4Integration.LinearIndependentTransitions.Stage190.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_190 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 190) ≤
      (table capacity upper_190 lower_190 b k : ℝ)/scale := by
  have hd := inputs_actual 416 190 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_189 lower_189 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 402 upper_189 lower_189
      (by decide) (by decide) bounds_190_false bounds_190_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 190 (by decide) scale
    (by decide) (binData 416 190) hd (table capacity upper_189 lower_189)
    (stagePrimes (binData 416) 189) (positive_stage 189 (by decide)) hn gap_189 b k
  have hc : (tableStep capacity scale 190 (binData 416 190)
      (table capacity upper_189 lower_189) b k : ℝ) ≤
        (table capacity upper_190 lower_190 b k : ℝ) := by exact_mod_cast step_190 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_191 : Row := Section4Integration.LinearIndependentTransitions.Stage191.upper
def lower_191 : Row := Section4Integration.LinearIndependentTransitions.Stage191.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_191 : Section4Integration.LinearIndependentTransitions.Stage191.previous_upper = upper_190 := rfl
theorem previous_lower_191 : Section4Integration.LinearIndependentTransitions.Stage191.previous_lower = lower_190 := rfl

theorem bounds_191_false : boundsCheck capacity scale 404 upper_190 lower_190 false = true := by
  rw [← previous_upper_191, ← previous_lower_191]
  exact Section4Integration.LinearIndependentTransitions.Stage191.bounds_false

theorem bounds_191_true : boundsCheck capacity scale 404 upper_190 lower_190 true = true := by
  rw [← previous_upper_191, ← previous_lower_191]
  exact Section4Integration.LinearIndependentTransitions.Stage191.bounds_true

theorem step_191 : ∀ b k,
    tableStep capacity scale 191 (binData 416 191) (table capacity upper_190 lower_190) b k ≤
      table capacity upper_191 lower_191 b k := by
  rw [← previous_upper_191, ← previous_lower_191]
  exact Section4Integration.LinearIndependentTransitions.Stage191.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_191 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 191) ≤
      (table capacity upper_191 lower_191 b k : ℝ)/scale := by
  have hd := inputs_actual 416 191 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_190 lower_190 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 404 upper_190 lower_190
      (by decide) (by decide) bounds_191_false bounds_191_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 191 (by decide) scale
    (by decide) (binData 416 191) hd (table capacity upper_190 lower_190)
    (stagePrimes (binData 416) 190) (positive_stage 190 (by decide)) hn gap_190 b k
  have hc : (tableStep capacity scale 191 (binData 416 191)
      (table capacity upper_190 lower_190) b k : ℝ) ≤
        (table capacity upper_191 lower_191 b k : ℝ) := by exact_mod_cast step_191 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_192 : Row := Section4Integration.LinearIndependentTransitions.Stage192.upper
def lower_192 : Row := Section4Integration.LinearIndependentTransitions.Stage192.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_192 : Section4Integration.LinearIndependentTransitions.Stage192.previous_upper = upper_191 := rfl
theorem previous_lower_192 : Section4Integration.LinearIndependentTransitions.Stage192.previous_lower = lower_191 := rfl

theorem bounds_192_false : boundsCheck capacity scale 406 upper_191 lower_191 false = true := by
  rw [← previous_upper_192, ← previous_lower_192]
  exact Section4Integration.LinearIndependentTransitions.Stage192.bounds_false

theorem bounds_192_true : boundsCheck capacity scale 406 upper_191 lower_191 true = true := by
  rw [← previous_upper_192, ← previous_lower_192]
  exact Section4Integration.LinearIndependentTransitions.Stage192.bounds_true

theorem step_192 : ∀ b k,
    tableStep capacity scale 192 (binData 416 192) (table capacity upper_191 lower_191) b k ≤
      table capacity upper_192 lower_192 b k := by
  rw [← previous_upper_192, ← previous_lower_192]
  exact Section4Integration.LinearIndependentTransitions.Stage192.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_192 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 192) ≤
      (table capacity upper_192 lower_192 b k : ℝ)/scale := by
  have hd := inputs_actual 416 192 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_191 lower_191 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 406 upper_191 lower_191
      (by decide) (by decide) bounds_192_false bounds_192_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 192 (by decide) scale
    (by decide) (binData 416 192) hd (table capacity upper_191 lower_191)
    (stagePrimes (binData 416) 191) (positive_stage 191 (by decide)) hn gap_191 b k
  have hc : (tableStep capacity scale 192 (binData 416 192)
      (table capacity upper_191 lower_191) b k : ℝ) ≤
        (table capacity upper_192 lower_192 b k : ℝ) := by exact_mod_cast step_192 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_193 : Row := Section4Integration.LinearIndependentTransitions.Stage193.upper
def lower_193 : Row := Section4Integration.LinearIndependentTransitions.Stage193.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_193 : Section4Integration.LinearIndependentTransitions.Stage193.previous_upper = upper_192 := rfl
theorem previous_lower_193 : Section4Integration.LinearIndependentTransitions.Stage193.previous_lower = lower_192 := rfl

theorem bounds_193_false : boundsCheck capacity scale 408 upper_192 lower_192 false = true := by
  rw [← previous_upper_193, ← previous_lower_193]
  exact Section4Integration.LinearIndependentTransitions.Stage193.bounds_false

theorem bounds_193_true : boundsCheck capacity scale 408 upper_192 lower_192 true = true := by
  rw [← previous_upper_193, ← previous_lower_193]
  exact Section4Integration.LinearIndependentTransitions.Stage193.bounds_true

theorem step_193 : ∀ b k,
    tableStep capacity scale 193 (binData 416 193) (table capacity upper_192 lower_192) b k ≤
      table capacity upper_193 lower_193 b k := by
  rw [← previous_upper_193, ← previous_lower_193]
  exact Section4Integration.LinearIndependentTransitions.Stage193.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_193 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 193) ≤
      (table capacity upper_193 lower_193 b k : ℝ)/scale := by
  have hd := inputs_actual 416 193 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_192 lower_192 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 408 upper_192 lower_192
      (by decide) (by decide) bounds_193_false bounds_193_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 193 (by decide) scale
    (by decide) (binData 416 193) hd (table capacity upper_192 lower_192)
    (stagePrimes (binData 416) 192) (positive_stage 192 (by decide)) hn gap_192 b k
  have hc : (tableStep capacity scale 193 (binData 416 193)
      (table capacity upper_192 lower_192) b k : ℝ) ≤
        (table capacity upper_193 lower_193 b k : ℝ) := by exact_mod_cast step_193 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_194 : Row := Section4Integration.LinearIndependentTransitions.Stage194.upper
def lower_194 : Row := Section4Integration.LinearIndependentTransitions.Stage194.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_194 : Section4Integration.LinearIndependentTransitions.Stage194.previous_upper = upper_193 := rfl
theorem previous_lower_194 : Section4Integration.LinearIndependentTransitions.Stage194.previous_lower = lower_193 := rfl

theorem bounds_194_false : boundsCheck capacity scale 411 upper_193 lower_193 false = true := by
  rw [← previous_upper_194, ← previous_lower_194]
  exact Section4Integration.LinearIndependentTransitions.Stage194.bounds_false

theorem bounds_194_true : boundsCheck capacity scale 411 upper_193 lower_193 true = true := by
  rw [← previous_upper_194, ← previous_lower_194]
  exact Section4Integration.LinearIndependentTransitions.Stage194.bounds_true

theorem step_194 : ∀ b k,
    tableStep capacity scale 194 (binData 416 194) (table capacity upper_193 lower_193) b k ≤
      table capacity upper_194 lower_194 b k := by
  rw [← previous_upper_194, ← previous_lower_194]
  exact Section4Integration.LinearIndependentTransitions.Stage194.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_194 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 194) ≤
      (table capacity upper_194 lower_194 b k : ℝ)/scale := by
  have hd := inputs_actual 416 194 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_193 lower_193 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 411 upper_193 lower_193
      (by decide) (by decide) bounds_194_false bounds_194_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 194 (by decide) scale
    (by decide) (binData 416 194) hd (table capacity upper_193 lower_193)
    (stagePrimes (binData 416) 193) (positive_stage 193 (by decide)) hn gap_193 b k
  have hc : (tableStep capacity scale 194 (binData 416 194)
      (table capacity upper_193 lower_193) b k : ℝ) ≤
        (table capacity upper_194 lower_194 b k : ℝ) := by exact_mod_cast step_194 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_195 : Row := Section4Integration.LinearIndependentTransitions.Stage195.upper
def lower_195 : Row := Section4Integration.LinearIndependentTransitions.Stage195.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_195 : Section4Integration.LinearIndependentTransitions.Stage195.previous_upper = upper_194 := rfl
theorem previous_lower_195 : Section4Integration.LinearIndependentTransitions.Stage195.previous_lower = lower_194 := rfl

theorem bounds_195_false : boundsCheck capacity scale 413 upper_194 lower_194 false = true := by
  rw [← previous_upper_195, ← previous_lower_195]
  exact Section4Integration.LinearIndependentTransitions.Stage195.bounds_false

theorem bounds_195_true : boundsCheck capacity scale 413 upper_194 lower_194 true = true := by
  rw [← previous_upper_195, ← previous_lower_195]
  exact Section4Integration.LinearIndependentTransitions.Stage195.bounds_true

theorem step_195 : ∀ b k,
    tableStep capacity scale 195 (binData 416 195) (table capacity upper_194 lower_194) b k ≤
      table capacity upper_195 lower_195 b k := by
  rw [← previous_upper_195, ← previous_lower_195]
  exact Section4Integration.LinearIndependentTransitions.Stage195.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_195 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 195) ≤
      (table capacity upper_195 lower_195 b k : ℝ)/scale := by
  have hd := inputs_actual 416 195 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_194 lower_194 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 413 upper_194 lower_194
      (by decide) (by decide) bounds_195_false bounds_195_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 195 (by decide) scale
    (by decide) (binData 416 195) hd (table capacity upper_194 lower_194)
    (stagePrimes (binData 416) 194) (positive_stage 194 (by decide)) hn gap_194 b k
  have hc : (tableStep capacity scale 195 (binData 416 195)
      (table capacity upper_194 lower_194) b k : ℝ) ≤
        (table capacity upper_195 lower_195 b k : ℝ) := by exact_mod_cast step_195 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_196 : Row := Section4Integration.LinearIndependentTransitions.Stage196.upper
def lower_196 : Row := Section4Integration.LinearIndependentTransitions.Stage196.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_196 : Section4Integration.LinearIndependentTransitions.Stage196.previous_upper = upper_195 := rfl
theorem previous_lower_196 : Section4Integration.LinearIndependentTransitions.Stage196.previous_lower = lower_195 := rfl

theorem bounds_196_false : boundsCheck capacity scale 415 upper_195 lower_195 false = true := by
  rw [← previous_upper_196, ← previous_lower_196]
  exact Section4Integration.LinearIndependentTransitions.Stage196.bounds_false

theorem bounds_196_true : boundsCheck capacity scale 415 upper_195 lower_195 true = true := by
  rw [← previous_upper_196, ← previous_lower_196]
  exact Section4Integration.LinearIndependentTransitions.Stage196.bounds_true

theorem step_196 : ∀ b k,
    tableStep capacity scale 196 (binData 416 196) (table capacity upper_195 lower_195) b k ≤
      table capacity upper_196 lower_196 b k := by
  rw [← previous_upper_196, ← previous_lower_196]
  exact Section4Integration.LinearIndependentTransitions.Stage196.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_196 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 196) ≤
      (table capacity upper_196 lower_196 b k : ℝ)/scale := by
  have hd := inputs_actual 416 196 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_195 lower_195 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 415 upper_195 lower_195
      (by decide) (by decide) bounds_196_false bounds_196_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 196 (by decide) scale
    (by decide) (binData 416 196) hd (table capacity upper_195 lower_195)
    (stagePrimes (binData 416) 195) (positive_stage 195 (by decide)) hn gap_195 b k
  have hc : (tableStep capacity scale 196 (binData 416 196)
      (table capacity upper_195 lower_195) b k : ℝ) ≤
        (table capacity upper_196 lower_196 b k : ℝ) := by exact_mod_cast step_196 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_197 : Row := Section4Integration.LinearIndependentTransitions.Stage197.upper
def lower_197 : Row := Section4Integration.LinearIndependentTransitions.Stage197.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_197 : Section4Integration.LinearIndependentTransitions.Stage197.previous_upper = upper_196 := rfl
theorem previous_lower_197 : Section4Integration.LinearIndependentTransitions.Stage197.previous_lower = lower_196 := rfl

theorem bounds_197_false : boundsCheck capacity scale 417 upper_196 lower_196 false = true := by
  rw [← previous_upper_197, ← previous_lower_197]
  exact Section4Integration.LinearIndependentTransitions.Stage197.bounds_false

theorem bounds_197_true : boundsCheck capacity scale 417 upper_196 lower_196 true = true := by
  rw [← previous_upper_197, ← previous_lower_197]
  exact Section4Integration.LinearIndependentTransitions.Stage197.bounds_true

theorem step_197 : ∀ b k,
    tableStep capacity scale 197 (binData 416 197) (table capacity upper_196 lower_196) b k ≤
      table capacity upper_197 lower_197 b k := by
  rw [← previous_upper_197, ← previous_lower_197]
  exact Section4Integration.LinearIndependentTransitions.Stage197.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_197 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 197) ≤
      (table capacity upper_197 lower_197 b k : ℝ)/scale := by
  have hd := inputs_actual 416 197 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_196 lower_196 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 417 upper_196 lower_196
      (by decide) (by decide) bounds_197_false bounds_197_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 197 (by decide) scale
    (by decide) (binData 416 197) hd (table capacity upper_196 lower_196)
    (stagePrimes (binData 416) 196) (positive_stage 196 (by decide)) hn gap_196 b k
  have hc : (tableStep capacity scale 197 (binData 416 197)
      (table capacity upper_196 lower_196) b k : ℝ) ≤
        (table capacity upper_197 lower_197 b k : ℝ) := by exact_mod_cast step_197 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_198 : Row := Section4Integration.LinearIndependentTransitions.Stage198.upper
def lower_198 : Row := Section4Integration.LinearIndependentTransitions.Stage198.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_198 : Section4Integration.LinearIndependentTransitions.Stage198.previous_upper = upper_197 := rfl
theorem previous_lower_198 : Section4Integration.LinearIndependentTransitions.Stage198.previous_lower = lower_197 := rfl

theorem bounds_198_false : boundsCheck capacity scale 419 upper_197 lower_197 false = true := by
  rw [← previous_upper_198, ← previous_lower_198]
  exact Section4Integration.LinearIndependentTransitions.Stage198.bounds_false

theorem bounds_198_true : boundsCheck capacity scale 419 upper_197 lower_197 true = true := by
  rw [← previous_upper_198, ← previous_lower_198]
  exact Section4Integration.LinearIndependentTransitions.Stage198.bounds_true

theorem step_198 : ∀ b k,
    tableStep capacity scale 198 (binData 416 198) (table capacity upper_197 lower_197) b k ≤
      table capacity upper_198 lower_198 b k := by
  rw [← previous_upper_198, ← previous_lower_198]
  exact Section4Integration.LinearIndependentTransitions.Stage198.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_198 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 198) ≤
      (table capacity upper_198 lower_198 b k : ℝ)/scale := by
  have hd := inputs_actual 416 198 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_197 lower_197 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 419 upper_197 lower_197
      (by decide) (by decide) bounds_198_false bounds_198_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 198 (by decide) scale
    (by decide) (binData 416 198) hd (table capacity upper_197 lower_197)
    (stagePrimes (binData 416) 197) (positive_stage 197 (by decide)) hn gap_197 b k
  have hc : (tableStep capacity scale 198 (binData 416 198)
      (table capacity upper_197 lower_197) b k : ℝ) ≤
        (table capacity upper_198 lower_198 b k : ℝ) := by exact_mod_cast step_198 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_199 : Row := Section4Integration.LinearIndependentTransitions.Stage199.upper
def lower_199 : Row := Section4Integration.LinearIndependentTransitions.Stage199.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_199 : Section4Integration.LinearIndependentTransitions.Stage199.previous_upper = upper_198 := rfl
theorem previous_lower_199 : Section4Integration.LinearIndependentTransitions.Stage199.previous_lower = lower_198 := rfl

theorem bounds_199_false : boundsCheck capacity scale 421 upper_198 lower_198 false = true := by
  rw [← previous_upper_199, ← previous_lower_199]
  exact Section4Integration.LinearIndependentTransitions.Stage199.bounds_false

theorem bounds_199_true : boundsCheck capacity scale 421 upper_198 lower_198 true = true := by
  rw [← previous_upper_199, ← previous_lower_199]
  exact Section4Integration.LinearIndependentTransitions.Stage199.bounds_true

theorem step_199 : ∀ b k,
    tableStep capacity scale 199 (binData 416 199) (table capacity upper_198 lower_198) b k ≤
      table capacity upper_199 lower_199 b k := by
  rw [← previous_upper_199, ← previous_lower_199]
  exact Section4Integration.LinearIndependentTransitions.Stage199.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_199 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 199) ≤
      (table capacity upper_199 lower_199 b k : ℝ)/scale := by
  have hd := inputs_actual 416 199 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_198 lower_198 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 421 upper_198 lower_198
      (by decide) (by decide) bounds_199_false bounds_199_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 199 (by decide) scale
    (by decide) (binData 416 199) hd (table capacity upper_198 lower_198)
    (stagePrimes (binData 416) 198) (positive_stage 198 (by decide)) hn gap_198 b k
  have hc : (tableStep capacity scale 199 (binData 416 199)
      (table capacity upper_198 lower_198) b k : ℝ) ≤
        (table capacity upper_199 lower_199 b k : ℝ) := by exact_mod_cast step_199 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_200 : Row := Section4Integration.LinearIndependentTransitions.Stage200.upper
def lower_200 : Row := Section4Integration.LinearIndependentTransitions.Stage200.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_200 : Section4Integration.LinearIndependentTransitions.Stage200.previous_upper = upper_199 := rfl
theorem previous_lower_200 : Section4Integration.LinearIndependentTransitions.Stage200.previous_lower = lower_199 := rfl

theorem bounds_200_false : boundsCheck capacity scale 423 upper_199 lower_199 false = true := by
  rw [← previous_upper_200, ← previous_lower_200]
  exact Section4Integration.LinearIndependentTransitions.Stage200.bounds_false

theorem bounds_200_true : boundsCheck capacity scale 423 upper_199 lower_199 true = true := by
  rw [← previous_upper_200, ← previous_lower_200]
  exact Section4Integration.LinearIndependentTransitions.Stage200.bounds_true

theorem step_200 : ∀ b k,
    tableStep capacity scale 200 (binData 416 200) (table capacity upper_199 lower_199) b k ≤
      table capacity upper_200 lower_200 b k := by
  rw [← previous_upper_200, ← previous_lower_200]
  exact Section4Integration.LinearIndependentTransitions.Stage200.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_200 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 200) ≤
      (table capacity upper_200 lower_200 b k : ℝ)/scale := by
  have hd := inputs_actual 416 200 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_199 lower_199 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 423 upper_199 lower_199
      (by decide) (by decide) bounds_200_false bounds_200_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 200 (by decide) scale
    (by decide) (binData 416 200) hd (table capacity upper_199 lower_199)
    (stagePrimes (binData 416) 199) (positive_stage 199 (by decide)) hn gap_199 b k
  have hc : (tableStep capacity scale 200 (binData 416 200)
      (table capacity upper_199 lower_199) b k : ℝ) ≤
        (table capacity upper_200 lower_200 b k : ℝ) := by exact_mod_cast step_200 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_201 : Row := Section4Integration.LinearIndependentTransitions.Stage201.upper
def lower_201 : Row := Section4Integration.LinearIndependentTransitions.Stage201.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_201 : Section4Integration.LinearIndependentTransitions.Stage201.previous_upper = upper_200 := rfl
theorem previous_lower_201 : Section4Integration.LinearIndependentTransitions.Stage201.previous_lower = lower_200 := rfl

theorem bounds_201_false : boundsCheck capacity scale 425 upper_200 lower_200 false = true := by
  rw [← previous_upper_201, ← previous_lower_201]
  exact Section4Integration.LinearIndependentTransitions.Stage201.bounds_false

theorem bounds_201_true : boundsCheck capacity scale 425 upper_200 lower_200 true = true := by
  rw [← previous_upper_201, ← previous_lower_201]
  exact Section4Integration.LinearIndependentTransitions.Stage201.bounds_true

theorem step_201 : ∀ b k,
    tableStep capacity scale 201 (binData 416 201) (table capacity upper_200 lower_200) b k ≤
      table capacity upper_201 lower_201 b k := by
  rw [← previous_upper_201, ← previous_lower_201]
  exact Section4Integration.LinearIndependentTransitions.Stage201.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_201 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 201) ≤
      (table capacity upper_201 lower_201 b k : ℝ)/scale := by
  have hd := inputs_actual 416 201 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_200 lower_200 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 425 upper_200 lower_200
      (by decide) (by decide) bounds_201_false bounds_201_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 201 (by decide) scale
    (by decide) (binData 416 201) hd (table capacity upper_200 lower_200)
    (stagePrimes (binData 416) 200) (positive_stage 200 (by decide)) hn gap_200 b k
  have hc : (tableStep capacity scale 201 (binData 416 201)
      (table capacity upper_200 lower_200) b k : ℝ) ≤
        (table capacity upper_201 lower_201 b k : ℝ) := by exact_mod_cast step_201 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_202 : Row := Section4Integration.LinearIndependentTransitions.Stage202.upper
def lower_202 : Row := Section4Integration.LinearIndependentTransitions.Stage202.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_202 : Section4Integration.LinearIndependentTransitions.Stage202.previous_upper = upper_201 := rfl
theorem previous_lower_202 : Section4Integration.LinearIndependentTransitions.Stage202.previous_lower = lower_201 := rfl

theorem bounds_202_false : boundsCheck capacity scale 428 upper_201 lower_201 false = true := by
  rw [← previous_upper_202, ← previous_lower_202]
  exact Section4Integration.LinearIndependentTransitions.Stage202.bounds_false

theorem bounds_202_true : boundsCheck capacity scale 428 upper_201 lower_201 true = true := by
  rw [← previous_upper_202, ← previous_lower_202]
  exact Section4Integration.LinearIndependentTransitions.Stage202.bounds_true

theorem step_202 : ∀ b k,
    tableStep capacity scale 202 (binData 416 202) (table capacity upper_201 lower_201) b k ≤
      table capacity upper_202 lower_202 b k := by
  rw [← previous_upper_202, ← previous_lower_202]
  exact Section4Integration.LinearIndependentTransitions.Stage202.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_202 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 202) ≤
      (table capacity upper_202 lower_202 b k : ℝ)/scale := by
  have hd := inputs_actual 416 202 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_201 lower_201 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 428 upper_201 lower_201
      (by decide) (by decide) bounds_202_false bounds_202_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 202 (by decide) scale
    (by decide) (binData 416 202) hd (table capacity upper_201 lower_201)
    (stagePrimes (binData 416) 201) (positive_stage 201 (by decide)) hn gap_201 b k
  have hc : (tableStep capacity scale 202 (binData 416 202)
      (table capacity upper_201 lower_201) b k : ℝ) ≤
        (table capacity upper_202 lower_202 b k : ℝ) := by exact_mod_cast step_202 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_203 : Row := Section4Integration.LinearIndependentTransitions.Stage203.upper
def lower_203 : Row := Section4Integration.LinearIndependentTransitions.Stage203.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_203 : Section4Integration.LinearIndependentTransitions.Stage203.previous_upper = upper_202 := rfl
theorem previous_lower_203 : Section4Integration.LinearIndependentTransitions.Stage203.previous_lower = lower_202 := rfl

theorem bounds_203_false : boundsCheck capacity scale 430 upper_202 lower_202 false = true := by
  rw [← previous_upper_203, ← previous_lower_203]
  exact Section4Integration.LinearIndependentTransitions.Stage203.bounds_false

theorem bounds_203_true : boundsCheck capacity scale 430 upper_202 lower_202 true = true := by
  rw [← previous_upper_203, ← previous_lower_203]
  exact Section4Integration.LinearIndependentTransitions.Stage203.bounds_true

theorem step_203 : ∀ b k,
    tableStep capacity scale 203 (binData 416 203) (table capacity upper_202 lower_202) b k ≤
      table capacity upper_203 lower_203 b k := by
  rw [← previous_upper_203, ← previous_lower_203]
  exact Section4Integration.LinearIndependentTransitions.Stage203.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_203 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 203) ≤
      (table capacity upper_203 lower_203 b k : ℝ)/scale := by
  have hd := inputs_actual 416 203 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_202 lower_202 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 430 upper_202 lower_202
      (by decide) (by decide) bounds_203_false bounds_203_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 203 (by decide) scale
    (by decide) (binData 416 203) hd (table capacity upper_202 lower_202)
    (stagePrimes (binData 416) 202) (positive_stage 202 (by decide)) hn gap_202 b k
  have hc : (tableStep capacity scale 203 (binData 416 203)
      (table capacity upper_202 lower_202) b k : ℝ) ≤
        (table capacity upper_203 lower_203 b k : ℝ) := by exact_mod_cast step_203 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_204 : Row := Section4Integration.LinearIndependentTransitions.Stage204.upper
def lower_204 : Row := Section4Integration.LinearIndependentTransitions.Stage204.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_204 : Section4Integration.LinearIndependentTransitions.Stage204.previous_upper = upper_203 := rfl
theorem previous_lower_204 : Section4Integration.LinearIndependentTransitions.Stage204.previous_lower = lower_203 := rfl

theorem bounds_204_false : boundsCheck capacity scale 432 upper_203 lower_203 false = true := by
  rw [← previous_upper_204, ← previous_lower_204]
  exact Section4Integration.LinearIndependentTransitions.Stage204.bounds_false

theorem bounds_204_true : boundsCheck capacity scale 432 upper_203 lower_203 true = true := by
  rw [← previous_upper_204, ← previous_lower_204]
  exact Section4Integration.LinearIndependentTransitions.Stage204.bounds_true

theorem step_204 : ∀ b k,
    tableStep capacity scale 204 (binData 416 204) (table capacity upper_203 lower_203) b k ≤
      table capacity upper_204 lower_204 b k := by
  rw [← previous_upper_204, ← previous_lower_204]
  exact Section4Integration.LinearIndependentTransitions.Stage204.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_204 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 204) ≤
      (table capacity upper_204 lower_204 b k : ℝ)/scale := by
  have hd := inputs_actual 416 204 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_203 lower_203 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 432 upper_203 lower_203
      (by decide) (by decide) bounds_204_false bounds_204_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 204 (by decide) scale
    (by decide) (binData 416 204) hd (table capacity upper_203 lower_203)
    (stagePrimes (binData 416) 203) (positive_stage 203 (by decide)) hn gap_203 b k
  have hc : (tableStep capacity scale 204 (binData 416 204)
      (table capacity upper_203 lower_203) b k : ℝ) ≤
        (table capacity upper_204 lower_204 b k : ℝ) := by exact_mod_cast step_204 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_205 : Row := Section4Integration.LinearIndependentTransitions.Stage205.upper
def lower_205 : Row := Section4Integration.LinearIndependentTransitions.Stage205.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_205 : Section4Integration.LinearIndependentTransitions.Stage205.previous_upper = upper_204 := rfl
theorem previous_lower_205 : Section4Integration.LinearIndependentTransitions.Stage205.previous_lower = lower_204 := rfl

theorem bounds_205_false : boundsCheck capacity scale 434 upper_204 lower_204 false = true := by
  rw [← previous_upper_205, ← previous_lower_205]
  exact Section4Integration.LinearIndependentTransitions.Stage205.bounds_false

theorem bounds_205_true : boundsCheck capacity scale 434 upper_204 lower_204 true = true := by
  rw [← previous_upper_205, ← previous_lower_205]
  exact Section4Integration.LinearIndependentTransitions.Stage205.bounds_true

theorem step_205 : ∀ b k,
    tableStep capacity scale 205 (binData 416 205) (table capacity upper_204 lower_204) b k ≤
      table capacity upper_205 lower_205 b k := by
  rw [← previous_upper_205, ← previous_lower_205]
  exact Section4Integration.LinearIndependentTransitions.Stage205.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_205 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 205) ≤
      (table capacity upper_205 lower_205 b k : ℝ)/scale := by
  have hd := inputs_actual 416 205 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_204 lower_204 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 434 upper_204 lower_204
      (by decide) (by decide) bounds_205_false bounds_205_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 205 (by decide) scale
    (by decide) (binData 416 205) hd (table capacity upper_204 lower_204)
    (stagePrimes (binData 416) 204) (positive_stage 204 (by decide)) hn gap_204 b k
  have hc : (tableStep capacity scale 205 (binData 416 205)
      (table capacity upper_204 lower_204) b k : ℝ) ≤
        (table capacity upper_205 lower_205 b k : ℝ) := by exact_mod_cast step_205 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_206 : Row := Section4Integration.LinearIndependentTransitions.Stage206.upper
def lower_206 : Row := Section4Integration.LinearIndependentTransitions.Stage206.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_206 : Section4Integration.LinearIndependentTransitions.Stage206.previous_upper = upper_205 := rfl
theorem previous_lower_206 : Section4Integration.LinearIndependentTransitions.Stage206.previous_lower = lower_205 := rfl

theorem bounds_206_false : boundsCheck capacity scale 436 upper_205 lower_205 false = true := by
  rw [← previous_upper_206, ← previous_lower_206]
  exact Section4Integration.LinearIndependentTransitions.Stage206.bounds_false

theorem bounds_206_true : boundsCheck capacity scale 436 upper_205 lower_205 true = true := by
  rw [← previous_upper_206, ← previous_lower_206]
  exact Section4Integration.LinearIndependentTransitions.Stage206.bounds_true

theorem step_206 : ∀ b k,
    tableStep capacity scale 206 (binData 416 206) (table capacity upper_205 lower_205) b k ≤
      table capacity upper_206 lower_206 b k := by
  rw [← previous_upper_206, ← previous_lower_206]
  exact Section4Integration.LinearIndependentTransitions.Stage206.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_206 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 206) ≤
      (table capacity upper_206 lower_206 b k : ℝ)/scale := by
  have hd := inputs_actual 416 206 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_205 lower_205 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 436 upper_205 lower_205
      (by decide) (by decide) bounds_206_false bounds_206_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 206 (by decide) scale
    (by decide) (binData 416 206) hd (table capacity upper_205 lower_205)
    (stagePrimes (binData 416) 205) (positive_stage 205 (by decide)) hn gap_205 b k
  have hc : (tableStep capacity scale 206 (binData 416 206)
      (table capacity upper_205 lower_205) b k : ℝ) ≤
        (table capacity upper_206 lower_206 b k : ℝ) := by exact_mod_cast step_206 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_207 : Row := Section4Integration.LinearIndependentTransitions.Stage207.upper
def lower_207 : Row := Section4Integration.LinearIndependentTransitions.Stage207.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_207 : Section4Integration.LinearIndependentTransitions.Stage207.previous_upper = upper_206 := rfl
theorem previous_lower_207 : Section4Integration.LinearIndependentTransitions.Stage207.previous_lower = lower_206 := rfl

theorem bounds_207_false : boundsCheck capacity scale 438 upper_206 lower_206 false = true := by
  rw [← previous_upper_207, ← previous_lower_207]
  exact Section4Integration.LinearIndependentTransitions.Stage207.bounds_false

theorem bounds_207_true : boundsCheck capacity scale 438 upper_206 lower_206 true = true := by
  rw [← previous_upper_207, ← previous_lower_207]
  exact Section4Integration.LinearIndependentTransitions.Stage207.bounds_true

theorem step_207 : ∀ b k,
    tableStep capacity scale 207 (binData 416 207) (table capacity upper_206 lower_206) b k ≤
      table capacity upper_207 lower_207 b k := by
  rw [← previous_upper_207, ← previous_lower_207]
  exact Section4Integration.LinearIndependentTransitions.Stage207.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_207 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 207) ≤
      (table capacity upper_207 lower_207 b k : ℝ)/scale := by
  have hd := inputs_actual 416 207 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_206 lower_206 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 438 upper_206 lower_206
      (by decide) (by decide) bounds_207_false bounds_207_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 207 (by decide) scale
    (by decide) (binData 416 207) hd (table capacity upper_206 lower_206)
    (stagePrimes (binData 416) 206) (positive_stage 206 (by decide)) hn gap_206 b k
  have hc : (tableStep capacity scale 207 (binData 416 207)
      (table capacity upper_206 lower_206) b k : ℝ) ≤
        (table capacity upper_207 lower_207 b k : ℝ) := by exact_mod_cast step_207 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_208 : Row := Section4Integration.LinearIndependentTransitions.Stage208.upper
def lower_208 : Row := Section4Integration.LinearIndependentTransitions.Stage208.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_208 : Section4Integration.LinearIndependentTransitions.Stage208.previous_upper = upper_207 := rfl
theorem previous_lower_208 : Section4Integration.LinearIndependentTransitions.Stage208.previous_lower = lower_207 := rfl

theorem bounds_208_false : boundsCheck capacity scale 440 upper_207 lower_207 false = true := by
  rw [← previous_upper_208, ← previous_lower_208]
  exact Section4Integration.LinearIndependentTransitions.Stage208.bounds_false

theorem bounds_208_true : boundsCheck capacity scale 440 upper_207 lower_207 true = true := by
  rw [← previous_upper_208, ← previous_lower_208]
  exact Section4Integration.LinearIndependentTransitions.Stage208.bounds_true

theorem step_208 : ∀ b k,
    tableStep capacity scale 208 (binData 416 208) (table capacity upper_207 lower_207) b k ≤
      table capacity upper_208 lower_208 b k := by
  rw [← previous_upper_208, ← previous_lower_208]
  exact Section4Integration.LinearIndependentTransitions.Stage208.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_208 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 208) ≤
      (table capacity upper_208 lower_208 b k : ℝ)/scale := by
  have hd := inputs_actual 416 208 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_207 lower_207 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 440 upper_207 lower_207
      (by decide) (by decide) bounds_208_false bounds_208_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 208 (by decide) scale
    (by decide) (binData 416 208) hd (table capacity upper_207 lower_207)
    (stagePrimes (binData 416) 207) (positive_stage 207 (by decide)) hn gap_207 b k
  have hc : (tableStep capacity scale 208 (binData 416 208)
      (table capacity upper_207 lower_207) b k : ℝ) ≤
        (table capacity upper_208 lower_208 b k : ℝ) := by exact_mod_cast step_208 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_209 : Row := Section4Integration.LinearIndependentTransitions.Stage209.upper
def lower_209 : Row := Section4Integration.LinearIndependentTransitions.Stage209.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_209 : Section4Integration.LinearIndependentTransitions.Stage209.previous_upper = upper_208 := rfl
theorem previous_lower_209 : Section4Integration.LinearIndependentTransitions.Stage209.previous_lower = lower_208 := rfl

theorem bounds_209_false : boundsCheck capacity scale 442 upper_208 lower_208 false = true := by
  rw [← previous_upper_209, ← previous_lower_209]
  exact Section4Integration.LinearIndependentTransitions.Stage209.bounds_false

theorem bounds_209_true : boundsCheck capacity scale 442 upper_208 lower_208 true = true := by
  rw [← previous_upper_209, ← previous_lower_209]
  exact Section4Integration.LinearIndependentTransitions.Stage209.bounds_true

theorem step_209 : ∀ b k,
    tableStep capacity scale 209 (binData 416 209) (table capacity upper_208 lower_208) b k ≤
      table capacity upper_209 lower_209 b k := by
  rw [← previous_upper_209, ← previous_lower_209]
  exact Section4Integration.LinearIndependentTransitions.Stage209.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_209 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 209) ≤
      (table capacity upper_209 lower_209 b k : ℝ)/scale := by
  have hd := inputs_actual 416 209 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_208 lower_208 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 442 upper_208 lower_208
      (by decide) (by decide) bounds_209_false bounds_209_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 209 (by decide) scale
    (by decide) (binData 416 209) hd (table capacity upper_208 lower_208)
    (stagePrimes (binData 416) 208) (positive_stage 208 (by decide)) hn gap_208 b k
  have hc : (tableStep capacity scale 209 (binData 416 209)
      (table capacity upper_208 lower_208) b k : ℝ) ≤
        (table capacity upper_209 lower_209 b k : ℝ) := by exact_mod_cast step_209 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_210 : Row := Section4Integration.LinearIndependentTransitions.Stage210.upper
def lower_210 : Row := Section4Integration.LinearIndependentTransitions.Stage210.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_210 : Section4Integration.LinearIndependentTransitions.Stage210.previous_upper = upper_209 := rfl
theorem previous_lower_210 : Section4Integration.LinearIndependentTransitions.Stage210.previous_lower = lower_209 := rfl

theorem bounds_210_false : boundsCheck capacity scale 445 upper_209 lower_209 false = true := by
  rw [← previous_upper_210, ← previous_lower_210]
  exact Section4Integration.LinearIndependentTransitions.Stage210.bounds_false

theorem bounds_210_true : boundsCheck capacity scale 445 upper_209 lower_209 true = true := by
  rw [← previous_upper_210, ← previous_lower_210]
  exact Section4Integration.LinearIndependentTransitions.Stage210.bounds_true

theorem step_210 : ∀ b k,
    tableStep capacity scale 210 (binData 416 210) (table capacity upper_209 lower_209) b k ≤
      table capacity upper_210 lower_210 b k := by
  rw [← previous_upper_210, ← previous_lower_210]
  exact Section4Integration.LinearIndependentTransitions.Stage210.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_210 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 210) ≤
      (table capacity upper_210 lower_210 b k : ℝ)/scale := by
  have hd := inputs_actual 416 210 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_209 lower_209 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 445 upper_209 lower_209
      (by decide) (by decide) bounds_210_false bounds_210_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 210 (by decide) scale
    (by decide) (binData 416 210) hd (table capacity upper_209 lower_209)
    (stagePrimes (binData 416) 209) (positive_stage 209 (by decide)) hn gap_209 b k
  have hc : (tableStep capacity scale 210 (binData 416 210)
      (table capacity upper_209 lower_209) b k : ℝ) ≤
        (table capacity upper_210 lower_210 b k : ℝ) := by exact_mod_cast step_210 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_211 : Row := Section4Integration.LinearIndependentTransitions.Stage211.upper
def lower_211 : Row := Section4Integration.LinearIndependentTransitions.Stage211.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_211 : Section4Integration.LinearIndependentTransitions.Stage211.previous_upper = upper_210 := rfl
theorem previous_lower_211 : Section4Integration.LinearIndependentTransitions.Stage211.previous_lower = lower_210 := rfl

theorem bounds_211_false : boundsCheck capacity scale 447 upper_210 lower_210 false = true := by
  rw [← previous_upper_211, ← previous_lower_211]
  exact Section4Integration.LinearIndependentTransitions.Stage211.bounds_false

theorem bounds_211_true : boundsCheck capacity scale 447 upper_210 lower_210 true = true := by
  rw [← previous_upper_211, ← previous_lower_211]
  exact Section4Integration.LinearIndependentTransitions.Stage211.bounds_true

theorem step_211 : ∀ b k,
    tableStep capacity scale 211 (binData 416 211) (table capacity upper_210 lower_210) b k ≤
      table capacity upper_211 lower_211 b k := by
  rw [← previous_upper_211, ← previous_lower_211]
  exact Section4Integration.LinearIndependentTransitions.Stage211.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_211 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 211) ≤
      (table capacity upper_211 lower_211 b k : ℝ)/scale := by
  have hd := inputs_actual 416 211 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_210 lower_210 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 447 upper_210 lower_210
      (by decide) (by decide) bounds_211_false bounds_211_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 211 (by decide) scale
    (by decide) (binData 416 211) hd (table capacity upper_210 lower_210)
    (stagePrimes (binData 416) 210) (positive_stage 210 (by decide)) hn gap_210 b k
  have hc : (tableStep capacity scale 211 (binData 416 211)
      (table capacity upper_210 lower_210) b k : ℝ) ≤
        (table capacity upper_211 lower_211 b k : ℝ) := by exact_mod_cast step_211 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_212 : Row := Section4Integration.LinearIndependentTransitions.Stage212.upper
def lower_212 : Row := Section4Integration.LinearIndependentTransitions.Stage212.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_212 : Section4Integration.LinearIndependentTransitions.Stage212.previous_upper = upper_211 := rfl
theorem previous_lower_212 : Section4Integration.LinearIndependentTransitions.Stage212.previous_lower = lower_211 := rfl

theorem bounds_212_false : boundsCheck capacity scale 449 upper_211 lower_211 false = true := by
  rw [← previous_upper_212, ← previous_lower_212]
  exact Section4Integration.LinearIndependentTransitions.Stage212.bounds_false

theorem bounds_212_true : boundsCheck capacity scale 449 upper_211 lower_211 true = true := by
  rw [← previous_upper_212, ← previous_lower_212]
  exact Section4Integration.LinearIndependentTransitions.Stage212.bounds_true

theorem step_212 : ∀ b k,
    tableStep capacity scale 212 (binData 416 212) (table capacity upper_211 lower_211) b k ≤
      table capacity upper_212 lower_212 b k := by
  rw [← previous_upper_212, ← previous_lower_212]
  exact Section4Integration.LinearIndependentTransitions.Stage212.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_212 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 212) ≤
      (table capacity upper_212 lower_212 b k : ℝ)/scale := by
  have hd := inputs_actual 416 212 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_211 lower_211 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 449 upper_211 lower_211
      (by decide) (by decide) bounds_212_false bounds_212_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 212 (by decide) scale
    (by decide) (binData 416 212) hd (table capacity upper_211 lower_211)
    (stagePrimes (binData 416) 211) (positive_stage 211 (by decide)) hn gap_211 b k
  have hc : (tableStep capacity scale 212 (binData 416 212)
      (table capacity upper_211 lower_211) b k : ℝ) ≤
        (table capacity upper_212 lower_212 b k : ℝ) := by exact_mod_cast step_212 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_213 : Row := Section4Integration.LinearIndependentTransitions.Stage213.upper
def lower_213 : Row := Section4Integration.LinearIndependentTransitions.Stage213.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_213 : Section4Integration.LinearIndependentTransitions.Stage213.previous_upper = upper_212 := rfl
theorem previous_lower_213 : Section4Integration.LinearIndependentTransitions.Stage213.previous_lower = lower_212 := rfl

theorem bounds_213_false : boundsCheck capacity scale 451 upper_212 lower_212 false = true := by
  rw [← previous_upper_213, ← previous_lower_213]
  exact Section4Integration.LinearIndependentTransitions.Stage213.bounds_false

theorem bounds_213_true : boundsCheck capacity scale 451 upper_212 lower_212 true = true := by
  rw [← previous_upper_213, ← previous_lower_213]
  exact Section4Integration.LinearIndependentTransitions.Stage213.bounds_true

theorem step_213 : ∀ b k,
    tableStep capacity scale 213 (binData 416 213) (table capacity upper_212 lower_212) b k ≤
      table capacity upper_213 lower_213 b k := by
  rw [← previous_upper_213, ← previous_lower_213]
  exact Section4Integration.LinearIndependentTransitions.Stage213.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_213 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 213) ≤
      (table capacity upper_213 lower_213 b k : ℝ)/scale := by
  have hd := inputs_actual 416 213 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_212 lower_212 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 451 upper_212 lower_212
      (by decide) (by decide) bounds_213_false bounds_213_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 213 (by decide) scale
    (by decide) (binData 416 213) hd (table capacity upper_212 lower_212)
    (stagePrimes (binData 416) 212) (positive_stage 212 (by decide)) hn gap_212 b k
  have hc : (tableStep capacity scale 213 (binData 416 213)
      (table capacity upper_212 lower_212) b k : ℝ) ≤
        (table capacity upper_213 lower_213 b k : ℝ) := by exact_mod_cast step_213 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_214 : Row := Section4Integration.LinearIndependentTransitions.Stage214.upper
def lower_214 : Row := Section4Integration.LinearIndependentTransitions.Stage214.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_214 : Section4Integration.LinearIndependentTransitions.Stage214.previous_upper = upper_213 := rfl
theorem previous_lower_214 : Section4Integration.LinearIndependentTransitions.Stage214.previous_lower = lower_213 := rfl

theorem bounds_214_false : boundsCheck capacity scale 453 upper_213 lower_213 false = true := by
  rw [← previous_upper_214, ← previous_lower_214]
  exact Section4Integration.LinearIndependentTransitions.Stage214.bounds_false

theorem bounds_214_true : boundsCheck capacity scale 453 upper_213 lower_213 true = true := by
  rw [← previous_upper_214, ← previous_lower_214]
  exact Section4Integration.LinearIndependentTransitions.Stage214.bounds_true

theorem step_214 : ∀ b k,
    tableStep capacity scale 214 (binData 416 214) (table capacity upper_213 lower_213) b k ≤
      table capacity upper_214 lower_214 b k := by
  rw [← previous_upper_214, ← previous_lower_214]
  exact Section4Integration.LinearIndependentTransitions.Stage214.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_214 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 214) ≤
      (table capacity upper_214 lower_214 b k : ℝ)/scale := by
  have hd := inputs_actual 416 214 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_213 lower_213 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 453 upper_213 lower_213
      (by decide) (by decide) bounds_214_false bounds_214_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 214 (by decide) scale
    (by decide) (binData 416 214) hd (table capacity upper_213 lower_213)
    (stagePrimes (binData 416) 213) (positive_stage 213 (by decide)) hn gap_213 b k
  have hc : (tableStep capacity scale 214 (binData 416 214)
      (table capacity upper_213 lower_213) b k : ℝ) ≤
        (table capacity upper_214 lower_214 b k : ℝ) := by exact_mod_cast step_214 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_215 : Row := Section4Integration.LinearIndependentTransitions.Stage215.upper
def lower_215 : Row := Section4Integration.LinearIndependentTransitions.Stage215.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_215 : Section4Integration.LinearIndependentTransitions.Stage215.previous_upper = upper_214 := rfl
theorem previous_lower_215 : Section4Integration.LinearIndependentTransitions.Stage215.previous_lower = lower_214 := rfl

theorem bounds_215_false : boundsCheck capacity scale 455 upper_214 lower_214 false = true := by
  rw [← previous_upper_215, ← previous_lower_215]
  exact Section4Integration.LinearIndependentTransitions.Stage215.bounds_false

theorem bounds_215_true : boundsCheck capacity scale 455 upper_214 lower_214 true = true := by
  rw [← previous_upper_215, ← previous_lower_215]
  exact Section4Integration.LinearIndependentTransitions.Stage215.bounds_true

theorem step_215 : ∀ b k,
    tableStep capacity scale 215 (binData 416 215) (table capacity upper_214 lower_214) b k ≤
      table capacity upper_215 lower_215 b k := by
  rw [← previous_upper_215, ← previous_lower_215]
  exact Section4Integration.LinearIndependentTransitions.Stage215.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_215 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 215) ≤
      (table capacity upper_215 lower_215 b k : ℝ)/scale := by
  have hd := inputs_actual 416 215 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_214 lower_214 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 455 upper_214 lower_214
      (by decide) (by decide) bounds_215_false bounds_215_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 215 (by decide) scale
    (by decide) (binData 416 215) hd (table capacity upper_214 lower_214)
    (stagePrimes (binData 416) 214) (positive_stage 214 (by decide)) hn gap_214 b k
  have hc : (tableStep capacity scale 215 (binData 416 215)
      (table capacity upper_214 lower_214) b k : ℝ) ≤
        (table capacity upper_215 lower_215 b k : ℝ) := by exact_mod_cast step_215 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_216 : Row := Section4Integration.LinearIndependentTransitions.Stage216.upper
def lower_216 : Row := Section4Integration.LinearIndependentTransitions.Stage216.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_216 : Section4Integration.LinearIndependentTransitions.Stage216.previous_upper = upper_215 := rfl
theorem previous_lower_216 : Section4Integration.LinearIndependentTransitions.Stage216.previous_lower = lower_215 := rfl

theorem bounds_216_false : boundsCheck capacity scale 457 upper_215 lower_215 false = true := by
  rw [← previous_upper_216, ← previous_lower_216]
  exact Section4Integration.LinearIndependentTransitions.Stage216.bounds_false

theorem bounds_216_true : boundsCheck capacity scale 457 upper_215 lower_215 true = true := by
  rw [← previous_upper_216, ← previous_lower_216]
  exact Section4Integration.LinearIndependentTransitions.Stage216.bounds_true

theorem step_216 : ∀ b k,
    tableStep capacity scale 216 (binData 416 216) (table capacity upper_215 lower_215) b k ≤
      table capacity upper_216 lower_216 b k := by
  rw [← previous_upper_216, ← previous_lower_216]
  exact Section4Integration.LinearIndependentTransitions.Stage216.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_216 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 216) ≤
      (table capacity upper_216 lower_216 b k : ℝ)/scale := by
  have hd := inputs_actual 416 216 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_215 lower_215 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 457 upper_215 lower_215
      (by decide) (by decide) bounds_216_false bounds_216_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 216 (by decide) scale
    (by decide) (binData 416 216) hd (table capacity upper_215 lower_215)
    (stagePrimes (binData 416) 215) (positive_stage 215 (by decide)) hn gap_215 b k
  have hc : (tableStep capacity scale 216 (binData 416 216)
      (table capacity upper_215 lower_215) b k : ℝ) ≤
        (table capacity upper_216 lower_216 b k : ℝ) := by exact_mod_cast step_216 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_217 : Row := Section4Integration.LinearIndependentTransitions.Stage217.upper
def lower_217 : Row := Section4Integration.LinearIndependentTransitions.Stage217.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_217 : Section4Integration.LinearIndependentTransitions.Stage217.previous_upper = upper_216 := rfl
theorem previous_lower_217 : Section4Integration.LinearIndependentTransitions.Stage217.previous_lower = lower_216 := rfl

theorem bounds_217_false : boundsCheck capacity scale 459 upper_216 lower_216 false = true := by
  rw [← previous_upper_217, ← previous_lower_217]
  exact Section4Integration.LinearIndependentTransitions.Stage217.bounds_false

theorem bounds_217_true : boundsCheck capacity scale 459 upper_216 lower_216 true = true := by
  rw [← previous_upper_217, ← previous_lower_217]
  exact Section4Integration.LinearIndependentTransitions.Stage217.bounds_true

theorem step_217 : ∀ b k,
    tableStep capacity scale 217 (binData 416 217) (table capacity upper_216 lower_216) b k ≤
      table capacity upper_217 lower_217 b k := by
  rw [← previous_upper_217, ← previous_lower_217]
  exact Section4Integration.LinearIndependentTransitions.Stage217.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_217 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 217) ≤
      (table capacity upper_217 lower_217 b k : ℝ)/scale := by
  have hd := inputs_actual 416 217 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_216 lower_216 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 459 upper_216 lower_216
      (by decide) (by decide) bounds_217_false bounds_217_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 217 (by decide) scale
    (by decide) (binData 416 217) hd (table capacity upper_216 lower_216)
    (stagePrimes (binData 416) 216) (positive_stage 216 (by decide)) hn gap_216 b k
  have hc : (tableStep capacity scale 217 (binData 416 217)
      (table capacity upper_216 lower_216) b k : ℝ) ≤
        (table capacity upper_217 lower_217 b k : ℝ) := by exact_mod_cast step_217 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_218 : Row := Section4Integration.LinearIndependentTransitions.Stage218.upper
def lower_218 : Row := Section4Integration.LinearIndependentTransitions.Stage218.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_218 : Section4Integration.LinearIndependentTransitions.Stage218.previous_upper = upper_217 := rfl
theorem previous_lower_218 : Section4Integration.LinearIndependentTransitions.Stage218.previous_lower = lower_217 := rfl

theorem bounds_218_false : boundsCheck capacity scale 462 upper_217 lower_217 false = true := by
  rw [← previous_upper_218, ← previous_lower_218]
  exact Section4Integration.LinearIndependentTransitions.Stage218.bounds_false

theorem bounds_218_true : boundsCheck capacity scale 462 upper_217 lower_217 true = true := by
  rw [← previous_upper_218, ← previous_lower_218]
  exact Section4Integration.LinearIndependentTransitions.Stage218.bounds_true

theorem step_218 : ∀ b k,
    tableStep capacity scale 218 (binData 416 218) (table capacity upper_217 lower_217) b k ≤
      table capacity upper_218 lower_218 b k := by
  rw [← previous_upper_218, ← previous_lower_218]
  exact Section4Integration.LinearIndependentTransitions.Stage218.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_218 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 218) ≤
      (table capacity upper_218 lower_218 b k : ℝ)/scale := by
  have hd := inputs_actual 416 218 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_217 lower_217 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 462 upper_217 lower_217
      (by decide) (by decide) bounds_218_false bounds_218_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 218 (by decide) scale
    (by decide) (binData 416 218) hd (table capacity upper_217 lower_217)
    (stagePrimes (binData 416) 217) (positive_stage 217 (by decide)) hn gap_217 b k
  have hc : (tableStep capacity scale 218 (binData 416 218)
      (table capacity upper_217 lower_217) b k : ℝ) ≤
        (table capacity upper_218 lower_218 b k : ℝ) := by exact_mod_cast step_218 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_219 : Row := Section4Integration.LinearIndependentTransitions.Stage219.upper
def lower_219 : Row := Section4Integration.LinearIndependentTransitions.Stage219.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_219 : Section4Integration.LinearIndependentTransitions.Stage219.previous_upper = upper_218 := rfl
theorem previous_lower_219 : Section4Integration.LinearIndependentTransitions.Stage219.previous_lower = lower_218 := rfl

theorem bounds_219_false : boundsCheck capacity scale 464 upper_218 lower_218 false = true := by
  rw [← previous_upper_219, ← previous_lower_219]
  exact Section4Integration.LinearIndependentTransitions.Stage219.bounds_false

theorem bounds_219_true : boundsCheck capacity scale 464 upper_218 lower_218 true = true := by
  rw [← previous_upper_219, ← previous_lower_219]
  exact Section4Integration.LinearIndependentTransitions.Stage219.bounds_true

theorem step_219 : ∀ b k,
    tableStep capacity scale 219 (binData 416 219) (table capacity upper_218 lower_218) b k ≤
      table capacity upper_219 lower_219 b k := by
  rw [← previous_upper_219, ← previous_lower_219]
  exact Section4Integration.LinearIndependentTransitions.Stage219.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_219 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 219) ≤
      (table capacity upper_219 lower_219 b k : ℝ)/scale := by
  have hd := inputs_actual 416 219 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_218 lower_218 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 464 upper_218 lower_218
      (by decide) (by decide) bounds_219_false bounds_219_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 219 (by decide) scale
    (by decide) (binData 416 219) hd (table capacity upper_218 lower_218)
    (stagePrimes (binData 416) 218) (positive_stage 218 (by decide)) hn gap_218 b k
  have hc : (tableStep capacity scale 219 (binData 416 219)
      (table capacity upper_218 lower_218) b k : ℝ) ≤
        (table capacity upper_219 lower_219 b k : ℝ) := by exact_mod_cast step_219 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_220 : Row := Section4Integration.LinearIndependentTransitions.Stage220.upper
def lower_220 : Row := Section4Integration.LinearIndependentTransitions.Stage220.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_220 : Section4Integration.LinearIndependentTransitions.Stage220.previous_upper = upper_219 := rfl
theorem previous_lower_220 : Section4Integration.LinearIndependentTransitions.Stage220.previous_lower = lower_219 := rfl

theorem bounds_220_false : boundsCheck capacity scale 466 upper_219 lower_219 false = true := by
  rw [← previous_upper_220, ← previous_lower_220]
  exact Section4Integration.LinearIndependentTransitions.Stage220.bounds_false

theorem bounds_220_true : boundsCheck capacity scale 466 upper_219 lower_219 true = true := by
  rw [← previous_upper_220, ← previous_lower_220]
  exact Section4Integration.LinearIndependentTransitions.Stage220.bounds_true

theorem step_220 : ∀ b k,
    tableStep capacity scale 220 (binData 416 220) (table capacity upper_219 lower_219) b k ≤
      table capacity upper_220 lower_220 b k := by
  rw [← previous_upper_220, ← previous_lower_220]
  exact Section4Integration.LinearIndependentTransitions.Stage220.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_220 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 220) ≤
      (table capacity upper_220 lower_220 b k : ℝ)/scale := by
  have hd := inputs_actual 416 220 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_219 lower_219 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 466 upper_219 lower_219
      (by decide) (by decide) bounds_220_false bounds_220_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 220 (by decide) scale
    (by decide) (binData 416 220) hd (table capacity upper_219 lower_219)
    (stagePrimes (binData 416) 219) (positive_stage 219 (by decide)) hn gap_219 b k
  have hc : (tableStep capacity scale 220 (binData 416 220)
      (table capacity upper_219 lower_219) b k : ℝ) ≤
        (table capacity upper_220 lower_220 b k : ℝ) := by exact_mod_cast step_220 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_221 : Row := Section4Integration.LinearIndependentTransitions.Stage221.upper
def lower_221 : Row := Section4Integration.LinearIndependentTransitions.Stage221.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_221 : Section4Integration.LinearIndependentTransitions.Stage221.previous_upper = upper_220 := rfl
theorem previous_lower_221 : Section4Integration.LinearIndependentTransitions.Stage221.previous_lower = lower_220 := rfl

theorem bounds_221_false : boundsCheck capacity scale 468 upper_220 lower_220 false = true := by
  rw [← previous_upper_221, ← previous_lower_221]
  exact Section4Integration.LinearIndependentTransitions.Stage221.bounds_false

theorem bounds_221_true : boundsCheck capacity scale 468 upper_220 lower_220 true = true := by
  rw [← previous_upper_221, ← previous_lower_221]
  exact Section4Integration.LinearIndependentTransitions.Stage221.bounds_true

theorem step_221 : ∀ b k,
    tableStep capacity scale 221 (binData 416 221) (table capacity upper_220 lower_220) b k ≤
      table capacity upper_221 lower_221 b k := by
  rw [← previous_upper_221, ← previous_lower_221]
  exact Section4Integration.LinearIndependentTransitions.Stage221.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_221 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 221) ≤
      (table capacity upper_221 lower_221 b k : ℝ)/scale := by
  have hd := inputs_actual 416 221 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_220 lower_220 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 468 upper_220 lower_220
      (by decide) (by decide) bounds_221_false bounds_221_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 221 (by decide) scale
    (by decide) (binData 416 221) hd (table capacity upper_220 lower_220)
    (stagePrimes (binData 416) 220) (positive_stage 220 (by decide)) hn gap_220 b k
  have hc : (tableStep capacity scale 221 (binData 416 221)
      (table capacity upper_220 lower_220) b k : ℝ) ≤
        (table capacity upper_221 lower_221 b k : ℝ) := by exact_mod_cast step_221 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_222 : Row := Section4Integration.LinearIndependentTransitions.Stage222.upper
def lower_222 : Row := Section4Integration.LinearIndependentTransitions.Stage222.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_222 : Section4Integration.LinearIndependentTransitions.Stage222.previous_upper = upper_221 := rfl
theorem previous_lower_222 : Section4Integration.LinearIndependentTransitions.Stage222.previous_lower = lower_221 := rfl

theorem bounds_222_false : boundsCheck capacity scale 470 upper_221 lower_221 false = true := by
  rw [← previous_upper_222, ← previous_lower_222]
  exact Section4Integration.LinearIndependentTransitions.Stage222.bounds_false

theorem bounds_222_true : boundsCheck capacity scale 470 upper_221 lower_221 true = true := by
  rw [← previous_upper_222, ← previous_lower_222]
  exact Section4Integration.LinearIndependentTransitions.Stage222.bounds_true

theorem step_222 : ∀ b k,
    tableStep capacity scale 222 (binData 416 222) (table capacity upper_221 lower_221) b k ≤
      table capacity upper_222 lower_222 b k := by
  rw [← previous_upper_222, ← previous_lower_222]
  exact Section4Integration.LinearIndependentTransitions.Stage222.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_222 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 222) ≤
      (table capacity upper_222 lower_222 b k : ℝ)/scale := by
  have hd := inputs_actual 416 222 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_221 lower_221 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 470 upper_221 lower_221
      (by decide) (by decide) bounds_222_false bounds_222_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 222 (by decide) scale
    (by decide) (binData 416 222) hd (table capacity upper_221 lower_221)
    (stagePrimes (binData 416) 221) (positive_stage 221 (by decide)) hn gap_221 b k
  have hc : (tableStep capacity scale 222 (binData 416 222)
      (table capacity upper_221 lower_221) b k : ℝ) ≤
        (table capacity upper_222 lower_222 b k : ℝ) := by exact_mod_cast step_222 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_223 : Row := Section4Integration.LinearIndependentTransitions.Stage223.upper
def lower_223 : Row := Section4Integration.LinearIndependentTransitions.Stage223.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_223 : Section4Integration.LinearIndependentTransitions.Stage223.previous_upper = upper_222 := rfl
theorem previous_lower_223 : Section4Integration.LinearIndependentTransitions.Stage223.previous_lower = lower_222 := rfl

theorem bounds_223_false : boundsCheck capacity scale 472 upper_222 lower_222 false = true := by
  rw [← previous_upper_223, ← previous_lower_223]
  exact Section4Integration.LinearIndependentTransitions.Stage223.bounds_false

theorem bounds_223_true : boundsCheck capacity scale 472 upper_222 lower_222 true = true := by
  rw [← previous_upper_223, ← previous_lower_223]
  exact Section4Integration.LinearIndependentTransitions.Stage223.bounds_true

theorem step_223 : ∀ b k,
    tableStep capacity scale 223 (binData 416 223) (table capacity upper_222 lower_222) b k ≤
      table capacity upper_223 lower_223 b k := by
  rw [← previous_upper_223, ← previous_lower_223]
  exact Section4Integration.LinearIndependentTransitions.Stage223.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_223 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 223) ≤
      (table capacity upper_223 lower_223 b k : ℝ)/scale := by
  have hd := inputs_actual 416 223 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_222 lower_222 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 472 upper_222 lower_222
      (by decide) (by decide) bounds_223_false bounds_223_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 223 (by decide) scale
    (by decide) (binData 416 223) hd (table capacity upper_222 lower_222)
    (stagePrimes (binData 416) 222) (positive_stage 222 (by decide)) hn gap_222 b k
  have hc : (tableStep capacity scale 223 (binData 416 223)
      (table capacity upper_222 lower_222) b k : ℝ) ≤
        (table capacity upper_223 lower_223 b k : ℝ) := by exact_mod_cast step_223 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

def upper_224 : Row := Section4Integration.LinearIndependentTransitions.Stage224.upper
def lower_224 : Row := Section4Integration.LinearIndependentTransitions.Stage224.lower

/-- Exact literal row identity, checked definitionally; no numerical tolerance. -/
theorem previous_upper_224 : Section4Integration.LinearIndependentTransitions.Stage224.previous_upper = upper_223 := rfl
theorem previous_lower_224 : Section4Integration.LinearIndependentTransitions.Stage224.previous_lower = lower_223 := rfl

theorem bounds_224_false : boundsCheck capacity scale 474 upper_223 lower_223 false = true := by
  rw [← previous_upper_224, ← previous_lower_224]
  exact Section4Integration.LinearIndependentTransitions.Stage224.bounds_false

theorem bounds_224_true : boundsCheck capacity scale 474 upper_223 lower_223 true = true := by
  rw [← previous_upper_224, ← previous_lower_224]
  exact Section4Integration.LinearIndependentTransitions.Stage224.bounds_true

theorem step_224 : ∀ b k,
    tableStep capacity scale 224 (binData 416 224) (table capacity upper_223 lower_223) b k ≤
      table capacity upper_224 lower_224 b k := by
  rw [← previous_upper_224, ← previous_lower_224]
  exact Section4Integration.LinearIndependentTransitions.Stage224.step

/-- Actual normalized gap. Its induction uses the accepted from-empty parent. -/
theorem gap_224 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 416) 224) ≤
      (table capacity upper_224 lower_224 b k : ℝ)/scale := by
  have hd := inputs_actual 416 224 (by decide) (by decide) (by decide)
  have hn : ∀ b k, 0 ≤ table capacity upper_223 lower_223 b k := by
    intro b k
    have hx := (boundsCheck_sound capacity scale 474 upper_223 lower_223
      (by decide) (by decide) bounds_224_false bounds_224_true b k).1
    simpa only [rawGet, k.isLt, ite_true, table] using hx
  have h := tableStep_sound (logCost 1) primeDensity capacity 224 (by decide) scale
    (by decide) (binData 416 224) hd (table capacity upper_223 lower_223)
    (stagePrimes (binData 416) 223) (positive_stage 223 (by decide)) hn gap_223 b k
  have hc : (tableStep capacity scale 224 (binData 416 224)
      (table capacity upper_223 lower_223) b k : ℝ) ≤
        (table capacity upper_224 lower_224 b k : ℝ) := by exact_mod_cast step_224 b k
  exact h.trans (div_le_div_of_nonneg_right hc (by norm_num [scale]))

theorem row_224_false_2173 : table capacity upper_224 lower_224 false ⟨2173, by decide⟩ = 28678532 := by
  decide +kernel

theorem gap_224_false_2173 :
    normalizedGap (logCost 1) primeDensity false 2173 (stagePrimes (binData 416) 224) ≤
      (28678532 : ℝ) / 1000000000000 := by
  have h := gap_224 false ⟨2173, by decide⟩
  rw [row_224_false_2173] at h
  exact h

theorem row_224_true_2173 : table capacity upper_224 lower_224 true ⟨2173, by decide⟩ = 28678533 := by
  decide +kernel

theorem gap_224_true_2173 :
    normalizedGap (logCost 1) primeDensity true 2173 (stagePrimes (binData 416) 224) ≤
      (28678533 : ℝ) / 1000000000000 := by
  have h := gap_224 true ⟨2173, by decide⟩
  rw [row_224_true_2173] at h
  exact h

end
end Section4Integration.LinearProductionGap
