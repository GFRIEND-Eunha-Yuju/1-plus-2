import Section4.Next841BulkEndpoints63
import Section4.Next841BulkNumeric63
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
namespace Section4.Ordinary841BulkSifted63
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Internal K325 witness on the full source list; no change to the original selector. -/
lemma full_gap_le :
    normalizedGap (logCost (1/8)) fullDensity false 325 (completeOddPrimes (1/8) 63) ≤
      (6042612927064457446051145:ℝ)/10000000000000000000000000000 := by
  unfold OrdinaryLowerGapComparison.fullDensity
  simpa only [PlainFiniteBinCertificate.completePrimes_one] using
    Next841BulkEndpoints63.gap_false_325 1

/-- The original fee theorem instantiated at the independently certified internal K325. -/
lemma actual_grouped_fee_le (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) 325 (completePrimes N (1/8) 63) ≤
      ((23247991548810041:ℝ)/7200)*Real.sqrt N+((65292475578867475:ℝ)/18) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith))
    (by linarith : 42.83 ≤ Real.log (N:ℝ)) (1/8) (by norm_num) 63 325 (by norm_num)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 63) (complete_prime N (1/8) 63)] at ha
  have hr := Next841BulkNumeric63.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 63) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next841BulkEndpoints63.amplitude_false_325 N
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 63))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  exact (ha.trans hf).trans (by nlinarith)

theorem normalized_sifted_lower_863 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8))
    (hs : (1583557151180000000:ℝ) ≤ Real.sqrt N) :
    ((9992656113:ℝ)/10000000000) ≤ siftedA true N (Real.exp (63/8)) 1 / normalizingMass true N (Real.exp (63/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 63 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*63=63/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric63.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (63/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2350401:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (63/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1583557151180000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_864 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8))
    (hs : (1633508209940000000:ℝ) ≤ Real.sqrt N) :
    ((1998539181:ℝ)/2000000000) ≤ siftedA true N (Real.exp (63/8)) 1 / normalizingMass true N (Real.exp (63/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 63 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*63=63/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric63.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (63/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2350401:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (63/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1633508209940000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_865 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8))
    (hs : (1685454369910000000:ℝ) ≤ Real.sqrt N) :
    ((156136481:ℝ)/156250000) ≤ siftedA true N (Real.exp (63/8)) 1 / normalizingMass true N (Real.exp (63/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 63 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*63=63/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric63.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (63/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2350401:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (63/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1685454369910000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_866 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8))
    (hs : (1738766459300000000:ℝ) ≤ Real.sqrt N) :
    ((999277227:ℝ)/1000000000) ≤ siftedA true N (Real.exp (63/8)) 1 / normalizingMass true N (Real.exp (63/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 63 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*63=63/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric63.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (63/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2350401:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (63/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1738766459300000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_867 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8))
    (hs : (1766330056600000000:ℝ) ≤ Real.sqrt N) :
    ((2498197691:ℝ)/2500000000) ≤ siftedA true N (Real.exp (63/8)) 1 / normalizingMass true N (Real.exp (63/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 63 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*63=63/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric63.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (63/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2350401:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (63/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1766330056600000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_868 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8))
    (hs : (1794330602680000000:ℝ) ≤ Real.sqrt N) :
    ((9992808969:ℝ)/10000000000) ≤ siftedA true N (Real.exp (63/8)) 1 / normalizingMass true N (Real.exp (63/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 63 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*63=63/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric63.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (63/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2350401:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (63/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1794330602680000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_869 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8))
    (hs : (1822500000000000000:ℝ) ≤ Real.sqrt N) :
    ((62455167:ℝ)/62500000) ≤ siftedA true N (Real.exp (63/8)) 1 / normalizingMass true N (Real.exp (63/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 63 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*63=63/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric63.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (63/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2350401:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (63/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1822500000000000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_870 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8))
    (hs : (1851390973710000000:ℝ) ≤ Real.sqrt N) :
    ((2498211091:ℝ)/2500000000) ≤ siftedA true N (Real.exp (63/8)) 1 / normalizingMass true N (Real.exp (63/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 63 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*63=63/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric63.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (63/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2350401:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (63/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1851390973710000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_871 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8))
    (hs : (1880456168190000000:ℝ) ≤ Real.sqrt N) :
    ((9992861567:ℝ)/10000000000) ≤ siftedA true N (Real.exp (63/8)) 1 / normalizingMass true N (Real.exp (63/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 63 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*63=63/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric63.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (63/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2350401:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (63/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1880456168190000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_872 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (681/8))
    (hs : (1909951752830000000:ℝ) ≤ Real.sqrt N) :
    ((999287849:ℝ)/1000000000) ≤ siftedA true N (Real.exp (63/8)) 1 / normalizingMass true N (Real.exp (63/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 63 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*63=63/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric63.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (63/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2350401:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (63/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1909951752830000000)^2 := sq_nonneg _
  nlinarith

end
end Section4.Ordinary841BulkSifted63
