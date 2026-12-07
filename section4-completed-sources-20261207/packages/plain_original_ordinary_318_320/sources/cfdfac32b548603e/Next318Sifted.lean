import Section4.Next318MiddleNumeric
import Section4.PlainSifted61Sharp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next318Sifted
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
lemma gap_value : PlainFiniteTableCertificate.rowsValue Next318Gap.upper Next318Gap.lower false 241 = 3323047279794239334394345 := by decide +kernel
lemma count_value : rowsValue Next318HeadStep5.upper Next318HeadStep5.lower false 241 = (73211081184,29314157704160) := by decide +kernel
lemma full_gap_le : normalizedGap (logCost (1/8)) fullDensity false 241
    (completeOddPrimes (1/8) 46) ≤ (664609455958847866878869/2000000000000000000000000000:ℝ) := by
  have h := Next318Gap.full_gap_le_integer false ⟨241,by decide⟩
  change normalizedGap (logCost (1/8)) fullDensity false 241 (completeOddPrimes (1/8) 46) ≤
    (PlainFiniteTableCertificate.rowsValue Next318Gap.upper Next318Gap.lower false 241:ℝ)/(Next318Gap.S:ℝ) at h
  norm_num only [gap_value,Next318Gap.S,Int.cast_ofNat] at h ⊢
  exact h
lemma actual_grouped_fee_le (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) 241 (completePrimes N (1/8) 46) ≤
      (119807080532567/1389600:ℝ)*Real.sqrt N+(607296086627/20:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 46 241 (by norm_num)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 46) (complete_prime N (1/8) 46)] at ha
  have hr := Next318Numeric.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 46) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next318Amplitude.selected_amplitude_le N false 241 (by decide)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 46))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  norm_num only [Next318Amplitude.upper,Next318Amplitude.lower,count_value,
    Prod.fst,Prod.snd,Nat.cast_ofNat] at hf
  exact (ha.trans hf).trans (by nlinarith)
/-- The original source lower selector K241 on the actual N-filtered z46 table. -/
theorem normalized_sifted_lower (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (hs : (22621780000000:ℝ) ≤ Real.sqrt N) :
    (9994/10000:ℝ) ≤ siftedA true N (Real.exp (46/8)) 1 /
      normalizingMass true N (Real.exp (46/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 46 241 (by decide)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*46=46/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next318Numeric.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (46/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(25499/200000) ≤ normalizingMass true N (Real.exp (46/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-22621780000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next318Sifted
