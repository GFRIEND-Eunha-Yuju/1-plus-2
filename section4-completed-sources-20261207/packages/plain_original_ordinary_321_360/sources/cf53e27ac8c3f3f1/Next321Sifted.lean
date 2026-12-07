import Section4.Next321Numeric
import Section4.Next318Sifted
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321Sifted
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for exactly the six original lower selectors. -/
lemma gap_envelope (k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) :
    PlainFiniteTableCertificate.rowsValue Next318Gap.upper Next318Gap.lower false k ≤
      3323047279794239334394345 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) :
    (rowsValue Next318HeadStep5.upper Next318HeadStep5.lower false k).1 ≤ 100238352096 ∧
    (rowsValue Next318HeadStep5.upper Next318HeadStep5.lower false k).2 ≤ 41127147496416 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 46) ≤
      (664609455958847866878869/2000000000000000000000000000:ℝ) := by
  have h := Next318Gap.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 46) ≤
    (PlainFiniteTableCertificate.rowsValue Next318Gap.upper Next318Gap.lower false k:ℝ)/(Next318Gap.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next318Gap.upper Next318Gap.lower false k:ℝ) ≤
      3323047279794239334394345 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next318Gap.S by norm_num [Next318Gap.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next318Gap.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 46) ≤
      (55969223546941/463200:ℝ)*Real.sqrt N+(172284667665/4:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 46 k (by
      have hkR : (k : ℝ) ≤ 246 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 46) (complete_prime N (1/8) 46)] at ha
  have hr := Next321Numeric.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 46) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next318Amplitude.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 46))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next318HeadStep5.upper Next318HeadStep5.lower false k).1:ℝ) ≤
      100238352096 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next318HeadStep5.upper Next318HeadStep5.lower false k).2:ℝ) ≤
      41127147496416 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 46) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  simp only [Next318Amplitude.upper,Next318Amplitude.lower] at hf
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..246 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63)
    (hs : (22621780000000:ℝ) ≤ Real.sqrt N) :
    (9994/10000:ℝ) ≤ siftedA true N (Real.exp (46/8)) 1 /
      normalizingMass true N (Real.exp (46/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 46 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*46=46/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next318Numeric.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (46/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(25499/200000) ≤ normalizingMass true N (Real.exp (46/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-22621780000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next321Sifted
