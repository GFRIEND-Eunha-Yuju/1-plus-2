import Section4.Next431Numeric55
import Section4.Next431Gap55
import Section4.Next431Amplitude55
import Section4.Next318Sifted
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Sifted55.K286
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 286 ≤ k ∧ k ≤ 286) :
    PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k ≤
      4598422061625384314553949 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 286 ≤ k ∧ k ≤ 286) :
    (rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).1 ≤ 16700283103648 ∧
    (rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).2 ≤ 8241285896973408 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 286 ≤ k ∧ k ≤ 286) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 55) ≤
      (4598422061625384314553949/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap55.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 55) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k:ℝ)/(Next431Gap55.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k:ℝ) ≤
      4598422061625384314553949 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap55.S by norm_num [Next431Gap55.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap55.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 286 ≤ k ∧ k ≤ 286)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 55) ≤
      (3711245113853211/154400:ℝ)*Real.sqrt N+(263551342729445/18:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 55 k (by
      have hkR : (k : ℝ) ≤ 286 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 55) (complete_prime N (1/8) 55)] at ha
  have hr := Next431Numeric55.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 55) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude55.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 55))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).1:ℝ) ≤
      16700283103648 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).2:ℝ) ≤
      8241285896973408 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 55) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..286 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 286 ≤ k ∧ k ≤ 286)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2))
    (hs : (8054388170000000:ℝ) ≤ Real.sqrt N) :
    (1998747061/2000000000:ℝ) ≤ siftedA true N (Real.exp (55/8)) 1 /
      normalizingMass true N (Real.exp (55/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 55 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*55=55/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric55.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (55/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(5372979/50000000) ≤ normalizingMass true N (Real.exp (55/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-8054388170000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted55.K286

namespace Section4.Next431Sifted55.K287
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 287 ≤ k ∧ k ≤ 287) :
    PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k ≤
      4355983050399397233581733 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 287 ≤ k ∧ k ≤ 287) :
    (rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).1 ≤ 18026147761408 ∧
    (rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).2 ≤ 8931529697352064 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 287 ≤ k ∧ k ≤ 287) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 55) ≤
      (4355983050399397233581733/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap55.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 55) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k:ℝ)/(Next431Gap55.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k:ℝ) ≤
      4355983050399397233581733 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap55.S by norm_num [Next431Gap55.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap55.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 287 ≤ k ∧ k ≤ 287)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 55) ≤
      (9048357581128351/347400:ℝ)*Real.sqrt N+(142237572179860/9:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 55 k (by
      have hkR : (k : ℝ) ≤ 287 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 55) (complete_prime N (1/8) 55)] at ha
  have hr := Next431Numeric55.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 55) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude55.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 55))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).1:ℝ) ≤
      18026147761408 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).2:ℝ) ≤
      8931529697352064 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 55) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..287 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 287 ≤ k ∧ k ≤ 287)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2))
    (hs : (9126437390000000:ℝ) ≤ Real.sqrt N) :
    (9994050543/10000000000:ℝ) ≤ siftedA true N (Real.exp (55/8)) 1 /
      normalizingMass true N (Real.exp (55/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 55 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*55=55/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric55.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (55/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(5372979/50000000) ≤ normalizingMass true N (Real.exp (55/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-9126437390000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted55.K287

namespace Section4.Next431Sifted55.K288
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 288 ≤ k ∧ k ≤ 288) :
    PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k ≤
      4125968506386259957776523 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 288 ≤ k ∧ k ≤ 288) :
    (rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).1 ≤ 19453184705856 ∧
    (rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).2 ≤ 9677341122511168 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 288 ≤ k ∧ k ≤ 288) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 55) ≤
      (4125968506386259957776523/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap55.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 55) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k:ℝ)/(Next431Gap55.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k:ℝ) ≤
      4125968506386259957776523 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap55.S by norm_num [Next431Gap55.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap55.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 288 ≤ k ∧ k ≤ 288)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 55) ≤
      (19605019001447789/694800:ℝ)*Real.sqrt N+(51165928523215/3:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 55 k (by
      have hkR : (k : ℝ) ≤ 288 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 55) (complete_prime N (1/8) 55)] at ha
  have hr := Next431Numeric55.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 55) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude55.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 55))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).1:ℝ) ≤
      19453184705856 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).2:ℝ) ≤
      9677341122511168 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 55) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..288 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 288 ≤ k ∧ k ≤ 288)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2))
    (hs : (10342051020000000:ℝ) ≤ Real.sqrt N) :
    (156161729/156250000:ℝ) ≤ siftedA true N (Real.exp (55/8)) 1 /
      normalizingMass true N (Real.exp (55/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 55 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*55=55/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric55.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (55/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(5372979/50000000) ≤ normalizingMass true N (Real.exp (55/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-10342051020000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted55.K288

namespace Section4.Next431Sifted55.K289
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 289 ≤ k ∧ k ≤ 289) :
    PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k ≤
      3908057191006345458735827 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 289 ≤ k ∧ k ≤ 289) :
    (rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).1 ≤ 20986740880672 ∧
    (rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).2 ≤ 10481973570603680 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 289 ≤ k ∧ k ≤ 289) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 55) ≤
      (3908057191006345458735827/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap55.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 55) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k:ℝ)/(Next431Gap55.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap55.upper Next431Gap55.lower false k:ℝ) ≤
      3908057191006345458735827 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap55.S by norm_num [Next431Gap55.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap55.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 289 ≤ k ∧ k ≤ 289)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 55) ≤
      (42464124631409261/1389600:ℝ)*Real.sqrt N+(331197004523105/18:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 55 k (by
      have hkR : (k : ℝ) ≤ 289 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 55) (complete_prime N (1/8) 55)] at ha
  have hr := Next431Numeric55.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 55) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude55.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 55))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).1:ℝ) ≤
      20986740880672 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude55.upper Next431Amplitude55.lower false k).2:ℝ) ≤
      10481973570603680 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 55) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..289 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 289 ≤ k ∧ k ≤ 289)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2))
    (hs : (11718750000000000:ℝ) ≤ Real.sqrt N) :
    (2498658989/2500000000:ℝ) ≤ siftedA true N (Real.exp (55/8)) 1 /
      normalizingMass true N (Real.exp (55/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 55 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*55=55/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric55.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (55/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(5372979/50000000) ≤ normalizingMass true N (Real.exp (55/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-11718750000000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted55.K289

namespace Section4.Next431Sifted55
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
def sqrtFloor (k : ℕ) : ℝ :=
  if k = 286 then 8054388170000000 else
  if k = 287 then 9126437390000000 else
  if k = 288 then 10342051020000000 else
  if k = 289 then 11718750000000000 else
  0
def lowerBound (k : ℕ) : ℝ :=
  if k = 286 then (1998747061/2000000000) else
  if k = 287 then (9994050543/10000000000) else
  if k = 288 then (156161729/156250000) else
  if k = 289 then (2498658989/2500000000) else
  0
/-- A shared interface covering the original selector interval. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 286 ≤ k ∧ k ≤ 289)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2))
    (hs : sqrtFloor k ≤ Real.sqrt N) :
    lowerBound k ≤ siftedA true N (Real.exp (55/8)) 1 /
      normalizingMass true N (Real.exp (55/8)) := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · exact K286.normalized_sifted_lower N 286 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K287.normalized_sifted_lower N 287 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K288.normalized_sifted_lower N 288 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K289.normalized_sifted_lower N 289 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
end
end Section4.Next431Sifted55
