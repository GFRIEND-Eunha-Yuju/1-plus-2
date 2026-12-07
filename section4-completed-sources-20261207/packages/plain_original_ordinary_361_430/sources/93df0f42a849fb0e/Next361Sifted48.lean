import Section4.Next361Numeric48
import Section4.Next361Amplitude48
import Section4.Next361Gap48
import Section4.Next318Sifted
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Sifted48
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for exactly the six original lower selectors. -/
lemma gap_envelope (k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) :
    PlainFiniteTableCertificate.rowsValue Next361Gap48.upper Next361Gap48.lower false k ≤
      3535137394465991146185174 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) :
    (rowsValue Next361Head48Step7.upper Next361Head48Step7.lower false k).1 ≤ 310962384992 ∧
    (rowsValue Next361Head48Step7.upper Next361Head48Step7.lower false k).2 ≤ 133463847969120 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 48) ≤
      (1767568697232995573092587/5000000000000000000000000000:ℝ) := by
  have h := Next361Gap48.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 48) ≤
    (PlainFiniteTableCertificate.rowsValue Next361Gap48.upper Next361Gap48.lower false k:ℝ)/(Next361Gap48.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next361Gap48.upper Next361Gap48.lower false k:ℝ) ≤
      3535137394465991146185174 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next361Gap48.S by norm_num [Next361Gap48.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next361Gap48.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 48) ≤
      (181283019581057/463200:ℝ)*Real.sqrt N+(9202543080857/60:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 48 k (by
      have hkR : (k : ℝ) ≤ 255 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 48) (complete_prime N (1/8) 48)] at ha
  have hr := Next361Numeric48.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 48) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next361Amplitude48.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 48))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next361Head48Step7.upper Next361Head48Step7.lower false k).1:ℝ) ≤
      310962384992 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next361Head48Step7.upper Next361Head48Step7.lower false k).2:ℝ) ≤
      133463847969120 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 48) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  simp only [Next361Amplitude48.upper,Next361Amplitude48.lower] at hf
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..255 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4))
    (hs : (86686070000000:ℝ) ≤ Real.sqrt N) :
    (49971279/50000000:ℝ) ≤ siftedA true N (Real.exp (48/8)) 1 /
      normalizingMass true N (Real.exp (48/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 48 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*48=48/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next361Numeric48.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (48/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(12263009/100000000) ≤ normalizingMass true N (Real.exp (48/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-86686070000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next361Sifted48
