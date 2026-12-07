import Section4.Next841BulkEndpoints62
import Section4.Next841BulkNumeric62
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
namespace Section4.Ordinary841BulkSifted62
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Internal K325 witness on the full source list; no change to the original selector. -/
lemma full_gap_le :
    normalizedGap (logCost (1/8)) fullDensity false 325 (completeOddPrimes (1/8) 62) ≤
      (4735148213400339487196667:ℝ)/10000000000000000000000000000 := by
  unfold OrdinaryLowerGapComparison.fullDensity
  simpa only [PlainFiniteBinCertificate.completePrimes_one] using
    Next841BulkEndpoints62.gap_false_325 1

/-- The original fee theorem instantiated at the independently certified internal K325. -/
lemma actual_grouped_fee_le (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) 325 (completePrimes N (1/8) 62) ≤
      ((1861404047857913971:ℝ)/694800)*Real.sqrt N+((41028727001477042:ℝ)/15) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith))
    (by linarith : 42.83 ≤ Real.log (N:ℝ)) (1/8) (by norm_num) 62 325 (by norm_num)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 62) (complete_prime N (1/8) 62)] at ha
  have hr := Next841BulkNumeric62.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 62) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next841BulkEndpoints62.amplitude_false_325 N
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 62))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  exact (ha.trans hf).trans (by nlinarith)

theorem normalized_sifted_lower_841 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (808816753830000000:ℝ) ≤ Real.sqrt N) :
    ((2498295639:ℝ)/2500000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-808816753830000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_842 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (821379365240000000:ℝ) ≤ Real.sqrt N) :
    ((2498303601:ℝ)/2500000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-821379365240000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_843 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (847499530200000000:ℝ) ≤ Real.sqrt N) :
    ((9993277599:ℝ)/10000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-847499530200000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_844 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (874306527480000000:ℝ) ≤ Real.sqrt N) :
    ((999333853:ℝ)/1000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-874306527480000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_845 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (902245928420000000:ℝ) ≤ Real.sqrt N) :
    ((4996699091:ℝ)/5000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-902245928420000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_846 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (930937679740000000:ℝ) ≤ Real.sqrt N) :
    ((9993455713:ℝ)/10000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-930937679740000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_847 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (960383883490000000:ℝ) ≤ Real.sqrt N) :
    ((9993511183:ℝ)/10000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-960383883490000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_848 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (990840765850000000:ℝ) ≤ Real.sqrt N) :
    ((312298909:ℝ)/312500000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-990840765850000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_849 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1022181745710000000:ℝ) ≤ Real.sqrt N) :
    ((2498404301:ℝ)/2500000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1022181745710000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_850 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1054846657540000000:ℝ) ≤ Real.sqrt N) :
    ((4996834113:ℝ)/5000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1054846657540000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_851 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1088391168000000000:ℝ) ≤ Real.sqrt N) :
    ((4996858717:ℝ)/5000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1088391168000000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_852 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1122817734660000000:ℝ) ≤ Real.sqrt N) :
    ((9993764879:ℝ)/10000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1122817734660000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_853 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1158523750290000000:ℝ) ≤ Real.sqrt N) :
    ((9993811109:ℝ)/10000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1158523750290000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_854 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1195067734750000000:ℝ) ≤ Real.sqrt N) :
    ((9993855563:ℝ)/10000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1195067734750000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_855 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1233257403410000000:ℝ) ≤ Real.sqrt N) :
    ((2498474801:ℝ)/2500000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1233257403410000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_856 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1272475441000000000:ℝ) ≤ Real.sqrt N) :
    ((9993941293:ℝ)/10000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1272475441000000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_857 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1312724720750000000:ℝ) ≤ Real.sqrt N) :
    ((15990371:ℝ)/16000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1312724720750000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_858 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1354469848160000000:ℝ) ≤ Real.sqrt N) :
    ((1249252677:ℝ)/1250000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1354469848160000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_859 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1397542485930000000:ℝ) ≤ Real.sqrt N) :
    ((9994059739:ℝ)/10000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1397542485930000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_860 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1441843525030000000:ℝ) ≤ Real.sqrt N) :
    ((9994096767:ℝ)/10000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1441843525030000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_861 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1487225604940000000:ℝ) ≤ Real.sqrt N) :
    ((999413241:ℝ)/1000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1487225604940000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_862 (N : ℕ)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1341/16))
    (hs : (1534751491070000000:ℝ) ≤ Real.sqrt N) :
    ((4997083739:ℝ)/5000000000) ≤ siftedA true N (Real.exp (62/8)) 1 / normalizingMass true N (Real.exp (62/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 62 325 (by norm_num)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*62=62/8 by norm_num] at hm
  have hg := full_gap_le
  have hv := Next841BulkNumeric62.volume_lower N
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (62/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*((2386051:ℝ)/25000000) ≤ normalizingMass true N (Real.exp (62/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1534751491070000000)^2 := sq_nonneg _
  nlinarith

end
end Section4.Ordinary841BulkSifted62
