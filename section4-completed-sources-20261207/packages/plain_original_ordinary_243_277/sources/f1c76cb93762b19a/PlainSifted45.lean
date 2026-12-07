import Section4.PlainMiddleNumeric45
import Section4.PlainSifted61Sharp
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainSifted45
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
lemma gap_value : PlainFiniteTableCertificate.rowsValue PlainGap45.upper PlainGap45.lower false 241 = 2274809269185322237203460 := by decide +kernel
lemma count_value : rowsValue PlainHead45Step5.upper PlainHead45Step5.lower false 241 = (54852106752,21927296586560) := by decide +kernel
lemma full_gap_le : normalizedGap (logCost (1/8)) fullDensity false 241
    (completeOddPrimes (1/8) 45) ≤ (113740463459266111860173/500000000000000000000000000:ℝ) := by
  have h := PlainGap45.full_gap_le_integer false ⟨241,by decide⟩
  change normalizedGap (logCost (1/8)) fullDensity false 241 (completeOddPrimes (1/8) 45) ≤
    (PlainFiniteTableCertificate.rowsValue PlainGap45.upper PlainGap45.lower false 241:ℝ)/(PlainGap45.S:ℝ) at h
  norm_num only [gap_value,PlainGap45.S,Int.cast_ofNat] at h ⊢
  exact h
lemma actual_grouped_fee_le (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) 241 (completePrimes N (1/8) 45) ≤
      (44811711758713/694800:ℝ)*Real.sqrt N+(107561553084/5:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 45 241 (by norm_num)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 45) (complete_prime N (1/8) 45)] at ha
  have hr := PlainNumeric45.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 45) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := PlainHead45Amplitude.selected_amplitude_le N false 241 (by decide)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 45))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  norm_num only [PlainHead45Amplitude.upper,PlainHead45Amplitude.lower,count_value,
    Prod.fst,Prod.snd,Nat.cast_ofNat] at hf
  exact (ha.trans hf).trans (by nlinarith)
/-- Exact top45 lower selector, N-filtered, at K241 rather than the logged K235. -/
theorem normalized_sifted_lower (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (hs : (11598310000000:ℝ) ≤ Real.sqrt N) :
    (9995/10000:ℝ) ≤ siftedA true N (Real.exp (45/8)) 1 /
      normalizingMass true N (Real.exp (45/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 45 241 (by decide)
  norm_num only [show (1/8:ℝ)*45=45/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := PlainNumeric45.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (45/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(130107/1000000) ≤ normalizingMass true N (Real.exp (45/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-11598310000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.PlainSifted45
