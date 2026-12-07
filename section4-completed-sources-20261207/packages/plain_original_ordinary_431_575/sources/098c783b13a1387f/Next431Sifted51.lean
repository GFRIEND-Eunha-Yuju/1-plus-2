import Section4.Next431Numeric51
import Section4.Next431Gap51
import Section4.Next431Amplitude51
import Section4.Next318Sifted
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Sifted51.K265
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265) :
    PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k ≤
      4063302373110345055382026 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265) :
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1 ≤ 1320895546496 ∧
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2 ≤ 594830713634752 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
      (2031651186555172527691013/5000000000000000000000000000:ℝ) := by
  have h := Next431Gap51.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ)/(Next431Gap51.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ) ≤
      4063302373110345055382026 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap51.S by norm_num [Next431Gap51.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap51.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 51) ≤
      (1209578645156699/694800:ℝ)*Real.sqrt N+(36974755805431/45:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 51 k (by
      have hkR : (k : ℝ) ≤ 265 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 51) (complete_prime N (1/8) 51)] at ha
  have hr := Next431Numeric51.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 51) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude51.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1:ℝ) ≤
      1320895546496 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2:ℝ) ≤
      594830713634752 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..265 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16))
    (hs : (548031700000000:ℝ) ≤ Real.sqrt N) :
    (4997146551/5000000000:ℝ) ≤ siftedA true N (Real.exp (51/8)) 1 /
      normalizingMass true N (Real.exp (51/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 51 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*51=51/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric51.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (51/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(231929/2000000) ≤ normalizingMass true N (Real.exp (51/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-548031700000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted51.K265

namespace Section4.Next431Sifted51.K266
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 266 ≤ k ∧ k ≤ 266) :
    PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k ≤
      3828737558169804154617721 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 266 ≤ k ∧ k ≤ 266) :
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1 ≤ 1418890640928 ∧
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2 ≤ 641810505269216 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 266 ≤ k ∧ k ≤ 266) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
      (3828737558169804154617721/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap51.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ)/(Next431Gap51.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ) ≤
      3828737558169804154617721 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap51.S by norm_num [Next431Gap51.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap51.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 266 ≤ k ∧ k ≤ 266)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 51) ≤
      (2609764496345039/1389600:ℝ)*Real.sqrt N+(52957137150469/60:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 51 k (by
      have hkR : (k : ℝ) ≤ 266 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 51) (complete_prime N (1/8) 51)] at ha
  have hr := Next431Numeric51.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 51) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude51.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1:ℝ) ≤
      1418890640928 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2:ℝ) ≤
      641810505269216 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..266 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 266 ≤ k ∧ k ≤ 266)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16))
    (hs : (583433200000000:ℝ) ≤ Real.sqrt N) :
    (1998901151/2000000000:ℝ) ≤ siftedA true N (Real.exp (51/8)) 1 /
      normalizingMass true N (Real.exp (51/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 51 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*51=51/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric51.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (51/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(231929/2000000) ≤ normalizingMass true N (Real.exp (51/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-583433200000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted51.K266

namespace Section4.Next431Sifted51.K267
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 267 ≤ k ∧ k ≤ 267) :
    PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k ≤
      3606919993338277044037909 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 267 ≤ k ∧ k ≤ 267) :
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1 ≤ 1524052864864 ∧
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2 ≤ 692438919984288 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 267 ≤ k ∧ k ≤ 267) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
      (3606919993338277044037909/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap51.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ)/(Next431Gap51.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ) ≤
      3606919993338277044037909 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap51.S by norm_num [Next431Gap51.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap51.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 267 ≤ k ∧ k ≤ 267)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 51) ≤
      (938380952427719/463200:ℝ)*Real.sqrt N+(170646294212741/180:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 51 k (by
      have hkR : (k : ℝ) ≤ 267 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 51) (complete_prime N (1/8) 51)] at ha
  have hr := Next431Numeric51.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 51) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude51.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1:ℝ) ≤
      1524052864864 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2:ℝ) ≤
      692438919984288 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..267 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 267 ≤ k ∧ k ≤ 267)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16))
    (hs : (660824650000000:ℝ) ≤ Real.sqrt N) :
    (4997403453/5000000000:ℝ) ≤ siftedA true N (Real.exp (51/8)) 1 /
      normalizingMass true N (Real.exp (51/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 51 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*51=51/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric51.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (51/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(231929/2000000) ≤ normalizingMass true N (Real.exp (51/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-660824650000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted51.K267

namespace Section4.Next431Sifted51.K268
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 268 ≤ k ∧ k ≤ 268) :
    PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k ≤
      3397261459791239305352858 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 268 ≤ k ∧ k ≤ 268) :
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1 ≤ 1636836958112 ∧
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2 ≤ 746965146318368 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 268 ≤ k ∧ k ≤ 268) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
      (1698630729895619652676429/5000000000000000000000000000:ℝ) := by
  have h := Next431Gap51.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ)/(Next431Gap51.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ) ≤
      3397261459791239305352858 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap51.S by norm_num [Next431Gap51.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap51.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 268 ≤ k ∧ k ≤ 268)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 51) ≤
      (3036298677649481/1389600:ℝ)*Real.sqrt N+(183274588153603/180:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 51 k (by
      have hkR : (k : ℝ) ≤ 268 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 51) (complete_prime N (1/8) 51)] at ha
  have hr := Next431Numeric51.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 51) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude51.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1:ℝ) ≤
      1636836958112 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2:ℝ) ≤
      746965146318368 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..268 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 268 ≤ k ∧ k ≤ 268)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16))
    (hs : (749090830000000:ℝ) ≤ Real.sqrt N) :
    (9995093539/10000000000:ℝ) ≤ siftedA true N (Real.exp (51/8)) 1 /
      normalizingMass true N (Real.exp (51/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 51 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*51=51/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric51.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (51/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(231929/2000000) ≤ normalizingMass true N (Real.exp (51/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-749090830000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted51.K268

namespace Section4.Next431Sifted51.K269
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 269 ≤ k ∧ k ≤ 269) :
    PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k ≤
      3199157345051913249023868 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 269 ≤ k ∧ k ≤ 269) :
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1 ≤ 1757793800960 ∧
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2 ≤ 805686853880768 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 269 ≤ k ∧ k ≤ 269) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
      (799789336262978312255967/2500000000000000000000000000:ℝ) := by
  have h := Next431Gap51.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ)/(Next431Gap51.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ) ≤
      3199157345051913249023868 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap51.S by norm_num [Next431Gap51.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap51.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 269 ≤ k ∧ k ≤ 269)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 51) ≤
      (327443459931623/138960:ℝ)*Real.sqrt N+(9840898732562/9:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 51 k (by
      have hkR : (k : ℝ) ≤ 269 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 51) (complete_prime N (1/8) 51)] at ha
  have hr := Next431Numeric51.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 51) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude51.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1:ℝ) ≤
      1757793800960 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2:ℝ) ≤
      805686853880768 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..269 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 269 ≤ k ∧ k ≤ 269)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16))
    (hs : (848867440000000:ℝ) ≤ Real.sqrt N) :
    (9995364583/10000000000:ℝ) ≤ siftedA true N (Real.exp (51/8)) 1 /
      normalizingMass true N (Real.exp (51/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 51 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*51=51/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric51.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (51/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(231929/2000000) ≤ normalizingMass true N (Real.exp (51/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-848867440000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted51.K269

namespace Section4.Next431Sifted51.K270
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270) :
    PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k ≤
      3012182222914419595775975 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270) :
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1 ≤ 1887362176896 ∧
    (rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2 ≤ 868853145658112 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
      (120487288916576783831039/400000000000000000000000000:ℝ) := by
  have h := Next431Gap51.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 51) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ)/(Next431Gap51.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap51.upper Next431Gap51.lower false k:ℝ) ≤
      3012182222914419595775975 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap51.S by norm_num [Next431Gap51.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap51.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 51) ≤
      (441319429722481/173700:ℝ)*Real.sqrt N+(5870155104009/5:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 51 k (by
      have hkR : (k : ℝ) ≤ 270 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 51) (complete_prime N (1/8) 51)] at ha
  have hr := Next431Numeric51.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 51) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude51.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).1:ℝ) ≤
      1887362176896 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude51.upper Next431Amplitude51.lower false k).2:ℝ) ≤
      868853145658112 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 51) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..270 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16))
    (hs : (961468300000000:ℝ) ≤ Real.sqrt N) :
    (4997810289/5000000000:ℝ) ≤ siftedA true N (Real.exp (51/8)) 1 /
      normalizingMass true N (Real.exp (51/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 51 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*51=51/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric51.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (51/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(231929/2000000) ≤ normalizingMass true N (Real.exp (51/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-961468300000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted51.K270

namespace Section4.Next431Sifted51
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
def sqrtFloor (k : ℕ) : ℝ :=
  if k = 265 then 548031700000000 else
  if k = 266 then 583433200000000 else
  if k = 267 then 660824650000000 else
  if k = 268 then 749090830000000 else
  if k = 269 then 848867440000000 else
  if k = 270 then 961468300000000 else
  0
def lowerBound (k : ℕ) : ℝ :=
  if k = 265 then (4997146551/5000000000) else
  if k = 266 then (1998901151/2000000000) else
  if k = 267 then (4997403453/5000000000) else
  if k = 268 then (9995093539/10000000000) else
  if k = 269 then (9995364583/10000000000) else
  if k = 270 then (4997810289/5000000000) else
  0
/-- A shared interface covering the original selector interval. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 265 ≤ k ∧ k ≤ 270)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16))
    (hs : sqrtFloor k ≤ Real.sqrt N) :
    lowerBound k ≤ siftedA true N (Real.exp (51/8)) 1 /
      normalizingMass true N (Real.exp (51/8)) := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · exact K265.normalized_sifted_lower N 265 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K266.normalized_sifted_lower N 266 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K267.normalized_sifted_lower N 267 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K268.normalized_sifted_lower N 268 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K269.normalized_sifted_lower N 269 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K270.normalized_sifted_lower N 270 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
end
end Section4.Next431Sifted51
