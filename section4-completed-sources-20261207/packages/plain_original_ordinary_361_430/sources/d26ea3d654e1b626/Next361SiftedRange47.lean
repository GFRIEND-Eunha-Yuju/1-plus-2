import Section4.Next361Numeric47
import Section4.Next361Amplitude47
import Section4.Next361Gap47
import Section4.Next318Sifted
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361SiftedRange47
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for exactly the six original lower selectors. -/
lemma gap_envelope (k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) :
    PlainFiniteTableCertificate.rowsValue Next361Gap47.upper Next361Gap47.lower false k ≤
      3311270702818010511671623 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) :
    (rowsValue Next361Head47Step5.upper Next361Head47Step5.lower false k).1 ≤ 177596387168 ∧
    (rowsValue Next361Head47Step5.upper Next361Head47Step5.lower false k).2 ≤ 74714673447712 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 47) ≤
      (3311270702818010511671623/10000000000000000000000000000:ℝ) := by
  have h := Next361Gap47.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 47) ≤
    (PlainFiniteTableCertificate.rowsValue Next361Gap47.upper Next361Gap47.lower false k:ℝ)/(Next361Gap47.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next361Gap47.upper Next361Gap47.lower false k:ℝ) ≤
      3311270702818010511671623 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next361Gap47.S by norm_num [Next361Gap47.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next361Gap47.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 47) ≤
      (304707731676409/1389600:ℝ)*Real.sqrt N+(1470720081235/18:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 47 k (by
      have hkR : (k : ℝ) ≤ 251 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 47) (complete_prime N (1/8) 47)] at ha
  have hr := Next361Numeric47.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 47) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next361Amplitude47.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 47))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next361Head47Step5.upper Next361Head47Step5.lower false k).1:ℝ) ≤
      177596387168 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next361Head47Step5.upper Next361Head47Step5.lower false k).2:ℝ) ≤
      74714673447712 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 47) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  simp only [Next361Amplitude47.upper,Next361Amplitude47.lower] at hf
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K246..251 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16))
    (hs : (44286750000000:ℝ) ≤ Real.sqrt N) :
    (99943167/100000000:ℝ) ≤ siftedA true N (Real.exp (47/8)) 1 /
      normalizingMass true N (Real.exp (47/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 47 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*47=47/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next361Numeric47.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (47/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(12524601/100000000) ≤ normalizingMass true N (Real.exp (47/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-44286750000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next361SiftedRange47
