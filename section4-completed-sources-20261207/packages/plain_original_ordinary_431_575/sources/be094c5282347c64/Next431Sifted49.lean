import Section4.Next431Numeric49
import Section4.Next431Gap49
import Section4.Next431Amplitude49
import Section4.Next318Sifted
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Sifted49.K255
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 255 ≤ k ∧ k ≤ 255) :
    PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k ≤
      4003846105512591017932639 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 255 ≤ k ∧ k ≤ 255) :
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1 ≤ 414157860128 ∧
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2 ≤ 177944811181344 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 255 ≤ k ∧ k ≤ 255) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
      (4003846105512591017932639/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap49.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ)/(Next431Gap49.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ) ≤
      4003846105512591017932639 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap49.S by norm_num [Next431Gap49.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap49.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 255 ≤ k ∧ k ≤ 255)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 49) ≤
      (241690531267963/463200:ℝ)*Real.sqrt N+(2213156065059/10:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 49 k (by
      have hkR : (k : ℝ) ≤ 255 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 49) (complete_prime N (1/8) 49)] at ha
  have hr := Next431Numeric49.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 49) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude49.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1:ℝ) ≤
      414157860128 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2:ℝ) ≤
      177944811181344 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..255 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 255 ≤ k ∧ k ≤ 255)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2))
    (hs : (147514960000000:ℝ) ≤ Real.sqrt N) :
    (312319657/312500000:ℝ) ≤ siftedA true N (Real.exp (49/8)) 1 /
      normalizingMass true N (Real.exp (49/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 49 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*49=49/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric49.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (49/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(6004929/50000000) ≤ normalizingMass true N (Real.exp (49/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-147514960000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted49.K255

namespace Section4.Next431Sifted49.K256
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 256 ≤ k ∧ k ≤ 256) :
    PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k ≤
      3766224642811038466851448 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 256 ≤ k ∧ k ≤ 256) :
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1 ≤ 443303472192 ∧
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2 ≤ 191351984060224 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 256 ≤ k ∧ k ≤ 256) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
      (470778080351379808356431/1250000000000000000000000000:ℝ) := by
  have h := Next431Gap49.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ)/(Next431Gap49.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ) ≤
      3766224642811038466851448 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap49.S by norm_num [Next431Gap49.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap49.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 256 ≤ k ∧ k ≤ 256)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 49) ≤
      (389776388267573/694800:ℝ)*Real.sqrt N+(1184451464763/5:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 49 k (by
      have hkR : (k : ℝ) ≤ 256 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 49) (complete_prime N (1/8) 49)] at ha
  have hr := Next431Numeric49.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 49) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude49.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1:ℝ) ≤
      443303472192 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2:ℝ) ≤
      191351984060224 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..256 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 256 ≤ k ∧ k ≤ 256)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2))
    (hs : (157007110000000:ℝ) ≤ Real.sqrt N) :
    (9994448727/10000000000:ℝ) ≤ siftedA true N (Real.exp (49/8)) 1 /
      normalizingMass true N (Real.exp (49/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 49 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*49=49/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric49.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (49/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(6004929/50000000) ≤ normalizingMass true N (Real.exp (49/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-157007110000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted49.K256

namespace Section4.Next431Sifted49.K257
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 257 ≤ k ∧ k ≤ 257) :
    PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k ≤
      3541151196445103986077155 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 257 ≤ k ∧ k ≤ 257) :
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1 ≤ 474591311104 ∧
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2 ≤ 205806046992128 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 257 ≤ k ∧ k ≤ 257) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
      (708230239289020797215431/2000000000000000000000000000:ℝ) := by
  have h := Next431Gap49.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ)/(Next431Gap49.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ) ≤
      3541151196445103986077155 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap49.S by norm_num [Next431Gap49.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap49.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 257 ≤ k ∧ k ≤ 257)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 49) ≤
      (104784802150519/173700:ℝ)*Real.sqrt N+(1268048659356/5:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 49 k (by
      have hkR : (k : ℝ) ≤ 257 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 49) (complete_prime N (1/8) 49)] at ha
  have hr := Next431Numeric49.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 49) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude49.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1:ℝ) ≤
      474591311104 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2:ℝ) ≤
      205806046992128 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..257 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 257 ≤ k ∧ k ≤ 257)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2))
    (hs : (177934220000000:ℝ) ≤ Real.sqrt N) :
    (4997382543/5000000000:ℝ) ≤ siftedA true N (Real.exp (49/8)) 1 /
      normalizingMass true N (Real.exp (49/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 49 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*49=49/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric49.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (49/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(6004929/50000000) ≤ normalizingMass true N (Real.exp (49/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-177934220000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted49.K257

namespace Section4.Next431Sifted49.K258
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 258 ≤ k ∧ k ≤ 258) :
    PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k ≤
      3327975157649719237993812 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 258 ≤ k ∧ k ≤ 258) :
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1 ≤ 508203775296 ∧
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2 ≤ 221399783959424 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 258 ≤ k ∧ k ≤ 258) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
      (831993789412429809498453/2500000000000000000000000000:ℝ) := by
  have h := Next431Gap49.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ)/(Next431Gap49.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ) ≤
      3327975157649719237993812 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap49.S by norm_num [Next431Gap49.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap49.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 258 ≤ k ∧ k ≤ 258)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 49) ≤
      (225406038582137/347400:ℝ)*Real.sqrt N+(1357856962119/5:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 49 k (by
      have hkR : (k : ℝ) ≤ 258 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 49) (complete_prime N (1/8) 49)] at ha
  have hr := Next431Numeric49.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 49) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude49.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1:ℝ) ≤
      508203775296 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2:ℝ) ≤
      221399783959424 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..258 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 258 ≤ k ∧ k ≤ 258)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2))
    (hs : (204800000000000:ℝ) ≤ Real.sqrt N) :
    (9995089249/10000000000:ℝ) ≤ siftedA true N (Real.exp (49/8)) 1 /
      normalizingMass true N (Real.exp (49/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 49 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*49=49/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric49.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (49/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(6004929/50000000) ≤ normalizingMass true N (Real.exp (49/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-204800000000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted49.K258

namespace Section4.Next431Sifted49.K259
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 259 ≤ k ∧ k ≤ 259) :
    PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k ≤
      3126242988630018205255662 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 259 ≤ k ∧ k ≤ 259) :
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1 ≤ 544305515552 ∧
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2 ≤ 238219095389408 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 259 ≤ k ∧ k ≤ 259) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
      (1563121494315009102627831/5000000000000000000000000000:ℝ) := by
  have h := Next431Gap49.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ)/(Next431Gap49.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ) ≤
      3126242988630018205255662 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap49.S by norm_num [Next431Gap49.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap49.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 259 ≤ k ∧ k ≤ 259)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 49) ≤
      (969937453052951/1389600:ℝ)*Real.sqrt N+(2908632598731/10:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 49 k (by
      have hkR : (k : ℝ) ≤ 259 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 49) (complete_prime N (1/8) 49)] at ha
  have hr := Next431Numeric49.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 49) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude49.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1:ℝ) ≤
      544305515552 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2:ℝ) ≤
      238219095389408 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..259 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 259 ≤ k ∧ k ≤ 259)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2))
    (hs : (232059130000000:ℝ) ≤ Real.sqrt N) :
    (9995371069/10000000000:ℝ) ≤ siftedA true N (Real.exp (49/8)) 1 /
      normalizingMass true N (Real.exp (49/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 49 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*49=49/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric49.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (49/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(6004929/50000000) ≤ normalizingMass true N (Real.exp (49/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-232059130000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted49.K259

namespace Section4.Next431Sifted49.K260
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) :
    PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k ≤
      2936090610963529615575140 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) :
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1 ≤ 582926743008 ∧
    (rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2 ≤ 256290943419232 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
      (146804530548176480778757/500000000000000000000000000:ℝ) := by
  have h := Next431Gap49.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 49) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ)/(Next431Gap49.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap49.upper Next431Gap49.lower false k:ℝ) ≤
      2936090610963529615575140 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap49.S by norm_num [Next431Gap49.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap49.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 49) ≤
      (1043325820756579/1389600:ℝ)*Real.sqrt N+(3115014782949/10:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 49 k (by
      have hkR : (k : ℝ) ≤ 260 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 49) (complete_prime N (1/8) 49)] at ha
  have hr := Next431Numeric49.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 49) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude49.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).1:ℝ) ≤
      582926743008 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude49.upper Next431Amplitude49.lower false k).2:ℝ) ≤
      256290943419232 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 49) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..260 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2))
    (hs : (262906820000000:ℝ) ≤ Real.sqrt N) :
    (9995637179/10000000000:ℝ) ≤ siftedA true N (Real.exp (49/8)) 1 /
      normalizingMass true N (Real.exp (49/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 49 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*49=49/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric49.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (49/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(6004929/50000000) ≤ normalizingMass true N (Real.exp (49/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-262906820000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted49.K260

namespace Section4.Next431Sifted49
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
def sqrtFloor (k : ℕ) : ℝ :=
  if k = 255 then 147514960000000 else
  if k = 256 then 157007110000000 else
  if k = 257 then 177934220000000 else
  if k = 258 then 204800000000000 else
  if k = 259 then 232059130000000 else
  if k = 260 then 262906820000000 else
  0
def lowerBound (k : ℕ) : ℝ :=
  if k = 255 then (312319657/312500000) else
  if k = 256 then (9994448727/10000000000) else
  if k = 257 then (4997382543/5000000000) else
  if k = 258 then (9995089249/10000000000) else
  if k = 259 then (9995371069/10000000000) else
  if k = 260 then (9995637179/10000000000) else
  0
/-- A shared interface covering the original selector interval. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 255 ≤ k ∧ k ≤ 260)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2))
    (hs : sqrtFloor k ≤ Real.sqrt N) :
    lowerBound k ≤ siftedA true N (Real.exp (49/8)) 1 /
      normalizingMass true N (Real.exp (49/8)) := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · exact K255.normalized_sifted_lower N 255 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K256.normalized_sifted_lower N 256 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K257.normalized_sifted_lower N 257 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K258.normalized_sifted_lower N 258 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K259.normalized_sifted_lower N 259 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K260.normalized_sifted_lower N 260 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
end
end Section4.Next431Sifted49
