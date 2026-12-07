import Section4.Next431Numeric54
import Section4.Next431Gap54
import Section4.Next431Amplitude54
import Section4.Next318Sifted
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Sifted54.K281
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 281 ≤ k ∧ k ≤ 281) :
    PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k ≤
      4470641844420237617914408 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 281 ≤ k ∧ k ≤ 281) :
    (rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).1 ≤ 9123818349248 ∧
    (rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).2 ≤ 4409158630121600 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 281 ≤ k ∧ k ≤ 281) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 54) ≤
      (558830230552529702239301/1250000000000000000000000000:ℝ) := by
  have h := Next431Gap54.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 54) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k:ℝ)/(Next431Gap54.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k:ℝ) ≤
      4470641844420237617914408 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap54.S by norm_num [Next431Gap54.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap54.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 281 ≤ k ∧ k ≤ 281)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 54) ≤
      (4470903062984831/347400:ℝ)*Real.sqrt N+(331736332792189/45:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 54 k (by
      have hkR : (k : ℝ) ≤ 281 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 54) (complete_prime N (1/8) 54)] at ha
  have hr := Next431Numeric54.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 54) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude54.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 54))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).1:ℝ) ≤
      9123818349248 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).2:ℝ) ≤
      4409158630121600 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 54) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..281 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 281 ≤ k ∧ k ≤ 281)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4))
    (hs : (4050000000000000:ℝ) ≤ Real.sqrt N) :
    (9993786209/10000000000:ℝ) ≤ siftedA true N (Real.exp (54/8)) 1 /
      normalizingMass true N (Real.exp (54/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 54 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*54=54/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric54.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (54/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(85451/781250) ≤ normalizingMass true N (Real.exp (54/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-4050000000000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted54.K281

namespace Section4.Next431Sifted54.K282
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 282 ≤ k ∧ k ≤ 282) :
    PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k ≤
      4229045494120423455633793 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 282 ≤ k ∧ k ≤ 282) :
    (rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).1 ≤ 9840732310912 ∧
    (rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).2 ≤ 4775295007133568 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 282 ≤ k ∧ k ≤ 282) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 54) ≤
      (4229045494120423455633793/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap54.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 54) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k:ℝ)/(Next431Gap54.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k:ℝ) ≤
      4229045494120423455633793 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap54.S by norm_num [Next431Gap54.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap54.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 282 ≤ k ∧ k ≤ 282)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 54) ≤
      (1613809926884813/115800:ℝ)*Real.sqrt N+(357802876367066/45:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 54 k (by
      have hkR : (k : ℝ) ≤ 282 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 54) (complete_prime N (1/8) 54)] at ha
  have hr := Next431Numeric54.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 54) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude54.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 54))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).1:ℝ) ≤
      9840732310912 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).2:ℝ) ≤
      4775295007133568 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 54) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..282 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 282 ≤ k ∧ k ≤ 282)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4))
    (hs : (4884352540000000:ℝ) ≤ Real.sqrt N) :
    (4997102893/5000000000:ℝ) ≤ siftedA true N (Real.exp (54/8)) 1 /
      normalizingMass true N (Real.exp (54/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 54 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*54=54/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric54.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (54/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(85451/781250) ≤ normalizingMass true N (Real.exp (54/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-4884352540000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted54.K282

namespace Section4.Next431Sifted54.K283
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 283 ≤ k ∧ k ≤ 283) :
    PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k ≤
      4000145216450498007066163 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 283 ≤ k ∧ k ≤ 283) :
    (rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).1 ≤ 10611620725440 ∧
    (rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).2 ≤ 5170568325656128 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 283 ≤ k ∧ k ≤ 283) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 54) ≤
      (4000145216450498007066163/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap54.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 54) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k:ℝ)/(Next431Gap54.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k:ℝ) ≤
      4000145216450498007066163 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap54.S by norm_num [Next431Gap54.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap54.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 283 ≤ k ∧ k ≤ 283)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 54) ≤
      (2096554857209797/138960:ℝ)*Real.sqrt N+(25722126487603/3:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 54 k (by
      have hkR : (k : ℝ) ≤ 283 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 54) (complete_prime N (1/8) 54)] at ha
  have hr := Next431Numeric54.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 54) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude54.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 54))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).1:ℝ) ≤
      10611620725440 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).2:ℝ) ≤
      5170568325656128 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 54) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..283 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 283 ≤ k ∧ k ≤ 283)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4))
    (hs : (5365227540000000:ℝ) ≤ Real.sqrt N) :
    (4997228629/5000000000:ℝ) ≤ siftedA true N (Real.exp (54/8)) 1 /
      normalizingMass true N (Real.exp (54/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 54 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*54=54/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric54.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (54/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(85451/781250) ≤ normalizingMass true N (Real.exp (54/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-5365227540000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted54.K283

namespace Section4.Next431Sifted54.K284
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 284 ≤ k ∧ k ≤ 284) :
    PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k ≤
      3783383382417201070621937 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 284 ≤ k ∧ k ≤ 284) :
    (rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).1 ≤ 11440042605408 ∧
    (rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).2 ≤ 5597034809334496 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 284 ≤ k ∧ k ≤ 284) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 54) ≤
      (3783383382417201070621937/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap54.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 54) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k:ℝ)/(Next431Gap54.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k:ℝ) ≤
      3783383382417201070621937 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap54.S by norm_num [Next431Gap54.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap54.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 284 ≤ k ∧ k ≤ 284)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 54) ≤
      (22691390307529279/1389600:ℝ)*Real.sqrt N+(277301866070671/30:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 54 k (by
      have hkR : (k : ℝ) ≤ 284 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 54) (complete_prime N (1/8) 54)] at ha
  have hr := Next431Numeric54.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 54) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude54.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 54))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).1:ℝ) ≤
      11440042605408 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).2:ℝ) ≤
      5597034809334496 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 54) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..284 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 284 ≤ k ∧ k ≤ 284)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4))
    (hs : (5891090000000000:ℝ) ≤ Real.sqrt N) :
    (9994696069/10000000000:ℝ) ≤ siftedA true N (Real.exp (54/8)) 1 /
      normalizingMass true N (Real.exp (54/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 54 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*54=54/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric54.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (54/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(85451/781250) ≤ normalizingMass true N (Real.exp (54/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-5891090000000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted54.K284

namespace Section4.Next431Sifted54.K285
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 285 ≤ k ∧ k ≤ 285) :
    PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k ≤
      3578261642997968181566107 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 285 ≤ k ∧ k ≤ 285) :
    (rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).1 ≤ 12329515045664 ∧
    (rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).2 ≤ 6056756200720352 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 285 ≤ k ∧ k ≤ 285) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 54) ≤
      (3578261642997968181566107/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap54.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 54) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k:ℝ)/(Next431Gap54.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap54.upper Next431Gap54.lower false k:ℝ) ≤
      3578261642997968181566107 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap54.S by norm_num [Next431Gap54.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap54.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 285 ≤ k ∧ k ≤ 285)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 54) ≤
      (24551552560493807/1389600:ℝ)*Real.sqrt N+(896586922226879/90:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 54 k (by
      have hkR : (k : ℝ) ≤ 285 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 54) (complete_prime N (1/8) 54)] at ha
  have hr := Next431Numeric54.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 54) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude54.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 54))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).1:ℝ) ≤
      12329515045664 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude54.upper Next431Amplitude54.lower false k).2:ℝ) ≤
      6056756200720352 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 54) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..285 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 285 ≤ k ∧ k ≤ 285)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4))
    (hs : (7106499600000000:ℝ) ≤ Real.sqrt N) :
    (2498764479/2500000000:ℝ) ≤ siftedA true N (Real.exp (54/8)) 1 /
      normalizingMass true N (Real.exp (54/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 54 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*54=54/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric54.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (54/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(85451/781250) ≤ normalizingMass true N (Real.exp (54/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-7106499600000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted54.K285

namespace Section4.Next431Sifted54
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
def sqrtFloor (k : ℕ) : ℝ :=
  if k = 281 then 4050000000000000 else
  if k = 282 then 4884352540000000 else
  if k = 283 then 5365227540000000 else
  if k = 284 then 5891090000000000 else
  if k = 285 then 7106499600000000 else
  0
def lowerBound (k : ℕ) : ℝ :=
  if k = 281 then (9993786209/10000000000) else
  if k = 282 then (4997102893/5000000000) else
  if k = 283 then (4997228629/5000000000) else
  if k = 284 then (9994696069/10000000000) else
  if k = 285 then (2498764479/2500000000) else
  0
/-- A shared interface covering the original selector interval. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 281 ≤ k ∧ k ≤ 285)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4))
    (hs : sqrtFloor k ≤ Real.sqrt N) :
    lowerBound k ≤ siftedA true N (Real.exp (54/8)) 1 /
      normalizingMass true N (Real.exp (54/8)) := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · exact K281.normalized_sifted_lower N 281 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K282.normalized_sifted_lower N 282 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K283.normalized_sifted_lower N 283 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K284.normalized_sifted_lower N 284 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K285.normalized_sifted_lower N 285 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
end
end Section4.Next431Sifted54
