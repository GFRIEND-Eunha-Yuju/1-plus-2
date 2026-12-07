import Section4.Next431Numeric50
import Section4.Next431Gap50
import Section4.Next431Amplitude50
import Section4.Next318Sifted
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Sifted50.K260
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) :
    PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k ≤
      4105896977117241020658701 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) :
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1 ≤ 747365927424 ∧
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2 ≤ 328847583160384 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
      (4105896977117241020658701/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap50.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ)/(Next431Gap50.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ) ≤
      4105896977117241020658701 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap50.S by norm_num [Next431Gap50.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap50.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 50) ≤
      (669325740358781/694800:ℝ)*Real.sqrt N+(6477171371008/15:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 50 k (by
      have hkR : (k : ℝ) ≤ 260 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 50) (complete_prime N (1/8) 50)] at ha
  have hr := Next431Numeric50.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 50) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude50.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1:ℝ) ≤
      747365927424 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2:ℝ) ≤
      328847583160384 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..260 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8))
    (hs : (275567590000000:ℝ) ≤ Real.sqrt N) :
    (399764589/400000000:ℝ) ≤ siftedA true N (Real.exp (50/8)) 1 /
      normalizingMass true N (Real.exp (50/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 50 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*50=50/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric50.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (50/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(58939/500000) ≤ normalizingMass true N (Real.exp (50/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-275567590000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted50.K260

namespace Section4.Next431Sifted50.K261
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 261 ≤ k ∧ k ≤ 261) :
    PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k ≤
      3865220593488835165253534 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 261 ≤ k ∧ k ≤ 261) :
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1 ≤ 801718197120 ∧
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2 ≤ 354371908671616 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 261 ≤ k ∧ k ≤ 261) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
      (1932610296744417582626767/5000000000000000000000000000:ℝ) := by
  have h := Next431Gap50.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ)/(Next431Gap50.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ) ≤
      3865220593488835165253534 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap50.S by norm_num [Next431Gap50.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap50.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 261 ≤ k ∧ k ≤ 261)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 50) ≤
      (72114481138253/69480:ℝ)*Real.sqrt N+(463214958336:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 50 k (by
      have hkR : (k : ℝ) ≤ 261 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 50) (complete_prime N (1/8) 50)] at ha
  have hr := Next431Numeric50.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 50) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude50.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1:ℝ) ≤
      801718197120 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2:ℝ) ≤
      354371908671616 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..261 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 261 ≤ k ∧ k ≤ 261)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8))
    (hs : (297900050000000:ℝ) ≤ Real.sqrt N) :
    (9994361363/10000000000:ℝ) ≤ siftedA true N (Real.exp (50/8)) 1 /
      normalizingMass true N (Real.exp (50/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 50 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*50=50/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric50.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (50/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(58939/500000) ≤ normalizingMass true N (Real.exp (50/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-297900050000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted50.K261

namespace Section4.Next431Sifted50.K262
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 262 ≤ k ∧ k ≤ 262) :
    PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k ≤
      3637558663349397244773016 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 262 ≤ k ∧ k ≤ 262) :
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1 ≤ 860060466560 ∧
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2 ≤ 381887071123136 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 262 ≤ k ∧ k ≤ 262) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
      (454694832918674655596627/1250000000000000000000000000:ℝ) := by
  have h := Next431Gap50.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ)/(Next431Gap50.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ) ≤
      3637558663349397244773016 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap50.S by norm_num [Next431Gap50.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap50.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 262 ≤ k ∧ k ≤ 262)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 50) ≤
      (155399324784203/138960:ℝ)*Real.sqrt N+(4472314426112/9:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 50 k (by
      have hkR : (k : ℝ) ≤ 262 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 50) (complete_prime N (1/8) 50)] at ha
  have hr := Next431Numeric50.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 50) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude50.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1:ℝ) ≤
      860060466560 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2:ℝ) ≤
      381887071123136 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..262 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 262 ≤ k ∧ k ≤ 262)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8))
    (hs : (342987270000000:ℝ) ≤ Real.sqrt N) :
    (1998940571/2000000000:ℝ) ≤ siftedA true N (Real.exp (50/8)) 1 /
      normalizingMass true N (Real.exp (50/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 50 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*50=50/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric50.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (50/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(58939/500000) ≤ normalizingMass true N (Real.exp (50/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-342987270000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted50.K262

namespace Section4.Next431Sifted50.K263
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 263 ≤ k ∧ k ≤ 263) :
    PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k ≤
      3422326014626344992228677 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 263 ≤ k ∧ k ≤ 263) :
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1 ≤ 922655691616 ∧
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2 ≤ 411533737095136 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 263 ≤ k ∧ k ≤ 263) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
      (3422326014626344992228677/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap50.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ)/(Next431Gap50.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ) ≤
      3422326014626344992228677 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap50.S by norm_num [Next431Gap50.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap50.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 263 ≤ k ∧ k ≤ 263)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 50) ≤
      (1674330866208583/1389600:ℝ)*Real.sqrt N+(23989047982016/45:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 50 k (by
      have hkR : (k : ℝ) ≤ 263 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 50) (complete_prime N (1/8) 50)] at ha
  have hr := Next431Numeric50.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 50) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude50.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1:ℝ) ≤
      922655691616 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2:ℝ) ≤
      411533737095136 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..263 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 263 ≤ k ∧ k ≤ 263)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8))
    (hs : (388580670000000:ℝ) ≤ Real.sqrt N) :
    (624687461/625000000:ℝ) ≤ siftedA true N (Real.exp (50/8)) 1 /
      normalizingMass true N (Real.exp (50/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 50 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*50=50/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric50.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (50/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(58939/500000) ≤ normalizingMass true N (Real.exp (50/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-388580670000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted50.K263

namespace Section4.Next431Sifted50.K264
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 264 ≤ k ∧ k ≤ 264) :
    PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k ≤
      3219016005613607682990909 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 264 ≤ k ∧ k ≤ 264) :
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1 ≤ 989767324768 ∧
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2 ≤ 443454692564832 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 264 ≤ k ∧ k ≤ 264) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
      (3219016005613607682990909/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap50.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ)/(Next431Gap50.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ) ≤
      3219016005613607682990909 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap50.S by norm_num [Next431Gap50.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap50.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 264 ≤ k ∧ k ≤ 264)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 50) ≤
      (601293100987153/463200:ℝ)*Real.sqrt N+(25733950443968/45:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 50 k (by
      have hkR : (k : ℝ) ≤ 264 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 50) (complete_prime N (1/8) 50)] at ha
  have hr := Next431Numeric50.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 50) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude50.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1:ℝ) ≤
      989767324768 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2:ℝ) ≤
      443454692564832 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..264 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 264 ≤ k ∧ k ≤ 264)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8))
    (hs : (440373670000000:ℝ) ≤ Real.sqrt N) :
    (9995280557/10000000000:ℝ) ≤ siftedA true N (Real.exp (50/8)) 1 /
      normalizingMass true N (Real.exp (50/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 50 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*50=50/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric50.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (50/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(58939/500000) ≤ normalizingMass true N (Real.exp (50/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-440373670000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted50.K264

namespace Section4.Next431Sifted50.K265
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265) :
    PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k ≤
      3027384056537225738253945 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265) :
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1 ≤ 1061569188800 ∧
    (rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2 ≤ 477754050251008 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
      (605476811307445147650789/2000000000000000000000000000:ℝ) := by
  have h := Next431Gap50.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 50) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ)/(Next431Gap50.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap50.upper Next431Gap50.lower false k:ℝ) ≤
      3027384056537225738253945 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap50.S by norm_num [Next431Gap50.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap50.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 50) ≤
      (4857644572081/3474:ℝ)*Real.sqrt N+(5520159781760/9:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 50 k (by
      have hkR : (k : ℝ) ≤ 265 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 50) (complete_prime N (1/8) 50)] at ha
  have hr := Next431Numeric50.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 50) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude50.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).1:ℝ) ≤
      1061569188800 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude50.upper Next431Amplitude50.lower false k).2:ℝ) ≤
      477754050251008 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 50) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..265 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8))
    (hs : (514771290000000:ℝ) ≤ Real.sqrt N) :
    (2498897501/2500000000:ℝ) ≤ siftedA true N (Real.exp (50/8)) 1 /
      normalizingMass true N (Real.exp (50/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 50 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*50=50/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric50.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (50/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(58939/500000) ≤ normalizingMass true N (Real.exp (50/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-514771290000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted50.K265

namespace Section4.Next431Sifted50
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
def sqrtFloor (k : ℕ) : ℝ :=
  if k = 260 then 275567590000000 else
  if k = 261 then 297900050000000 else
  if k = 262 then 342987270000000 else
  if k = 263 then 388580670000000 else
  if k = 264 then 440373670000000 else
  if k = 265 then 514771290000000 else
  0
def lowerBound (k : ℕ) : ℝ :=
  if k = 260 then (399764589/400000000) else
  if k = 261 then (9994361363/10000000000) else
  if k = 262 then (1998940571/2000000000) else
  if k = 263 then (624687461/625000000) else
  if k = 264 then (9995280557/10000000000) else
  if k = 265 then (2498897501/2500000000) else
  0
/-- A shared interface covering the original selector interval. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 265)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8))
    (hs : sqrtFloor k ≤ Real.sqrt N) :
    lowerBound k ≤ siftedA true N (Real.exp (50/8)) 1 /
      normalizingMass true N (Real.exp (50/8)) := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · exact K260.normalized_sifted_lower N 260 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K261.normalized_sifted_lower N 261 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K262.normalized_sifted_lower N 262 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K263.normalized_sifted_lower N 263 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K264.normalized_sifted_lower N 264 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K265.normalized_sifted_lower N 265 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
end
end Section4.Next431Sifted50
