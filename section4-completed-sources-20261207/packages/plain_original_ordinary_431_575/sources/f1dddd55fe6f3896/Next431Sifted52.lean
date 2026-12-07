import Section4.Next431Numeric52
import Section4.Next431Gap52
import Section4.Next431Amplitude52
import Section4.Next318Sifted
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Sifted52.K270
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270) :
    PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k ≤
      4615329581648365769281428 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270) :
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1 ≤ 2589762906816 ∧
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2 ≤ 1193177300116032 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
      (1153832395412091442320357/2500000000000000000000000000:ℝ) := by
  have h := Next431Gap52.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ)/(Next431Gap52.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ) ≤
      4615329581648365769281428 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap52.S by norm_num [Next431Gap52.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap52.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 52) ≤
      (269349051053281/77200:ℝ)*Real.sqrt N+(8888821643707/5:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 52 k (by
      have hkR : (k : ℝ) ≤ 270 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 52) (complete_prime N (1/8) 52)] at ha
  have hr := Next431Numeric52.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 52) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude52.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1:ℝ) ≤
      2589762906816 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2:ℝ) ≤
      1193177300116032 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..270 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16))
    (hs : (1056300620000000:ℝ) ≤ Real.sqrt N) :
    (4996816999/5000000000:ℝ) ≤ siftedA true N (Real.exp (52/8)) 1 /
      normalizingMass true N (Real.exp (52/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 52 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*52=52/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric52.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (52/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(452811/4000000) ≤ normalizingMass true N (Real.exp (52/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1056300620000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted52.K270

namespace Section4.Next431Sifted52.K271
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 271 ≤ k ∧ k ≤ 271) :
    PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k ≤
      4357143127752529342315203 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 271 ≤ k ∧ k ≤ 271) :
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1 ≤ 2787397225600 ∧
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2 ≤ 1289834445015744 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 271 ≤ k ∧ k ≤ 271) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
      (4357143127752529342315203/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap52.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ)/(Next431Gap52.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ) ≤
      4357143127752529342315203 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap52.S by norm_num [Next431Gap52.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap52.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 271 ≤ k ∧ k ≤ 271)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 52) ≤
      (34934357833637/9264:ℝ)*Real.sqrt N+(5740296161470/3:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 52 k (by
      have hkR : (k : ℝ) ≤ 271 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 52) (complete_prime N (1/8) 52)] at ha
  have hr := Next431Numeric52.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 52) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude52.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1:ℝ) ≤
      2787397225600 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2:ℝ) ≤
      1289834445015744 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..271 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 271 ≤ k ∧ k ≤ 271)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16))
    (hs : (1089891370000000:ℝ) ≤ Real.sqrt N) :
    (9993809/10000000:ℝ) ≤ siftedA true N (Real.exp (52/8)) 1 /
      normalizingMass true N (Real.exp (52/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 52 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*52=52/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric52.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (52/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(452811/4000000) ≤ normalizingMass true N (Real.exp (52/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1089891370000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted52.K271

namespace Section4.Next431Sifted52.K272
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 272 ≤ k ∧ k ≤ 272) :
    PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k ≤
      4113158575854321056369339 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 272 ≤ k ∧ k ≤ 272) :
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1 ≤ 2999308462656 ∧
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2 ≤ 1393911918669952 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 272 ≤ k ∧ k ≤ 272) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
      (4113158575854321056369339/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap52.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ)/(Next431Gap52.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ) ≤
      4113158575854321056369339 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap52.S by norm_num [Next431Gap52.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap52.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 272 ≤ k ∧ k ≤ 272)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 52) ≤
      (1415510845572307/347400:ℝ)*Real.sqrt N+(10294501442137/5:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 52 k (by
      have hkR : (k : ℝ) ≤ 272 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 52) (complete_prime N (1/8) 52)] at ha
  have hr := Next431Numeric52.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 52) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude52.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1:ℝ) ≤
      2999308462656 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2:ℝ) ≤
      1393911918669952 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..272 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 272 ≤ k ∧ k ≤ 272)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16))
    (hs : (1274019840000000:ℝ) ≤ Real.sqrt N) :
    (9994191717/10000000000:ℝ) ≤ siftedA true N (Real.exp (52/8)) 1 /
      normalizingMass true N (Real.exp (52/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 52 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*52=52/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric52.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (52/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(452811/4000000) ≤ normalizingMass true N (Real.exp (52/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1274019840000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted52.K272

namespace Section4.Next431Sifted52.K273
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 273 ≤ k ∧ k ≤ 273) :
    PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k ≤
      3881818607332768509182934 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 273 ≤ k ∧ k ≤ 273) :
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1 ≤ 3227343000256 ∧
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2 ≤ 1506362740263488 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 273 ≤ k ∧ k ≤ 273) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
      (1940909303666384254591467/5000000000000000000000000000:ℝ) := by
  have h := Next431Gap52.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ)/(Next431Gap52.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ) ≤
      3881818607332768509182934 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap52.S by norm_num [Next431Gap52.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap52.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 273 ≤ k ∧ k ≤ 273)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 52) ≤
      (3058904201898889/694800:ℝ)*Real.sqrt N+(33231547455761/15:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 52 k (by
      have hkR : (k : ℝ) ≤ 273 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 52) (complete_prime N (1/8) 52)] at ha
  have hr := Next431Numeric52.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 52) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude52.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1:ℝ) ≤
      3227343000256 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2:ℝ) ≤
      1506362740263488 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..273 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 273 ≤ k ∧ k ≤ 273)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16))
    (hs : (1443830910000000:ℝ) ≤ Real.sqrt N) :
    (4997251011/5000000000:ℝ) ≤ siftedA true N (Real.exp (52/8)) 1 /
      normalizingMass true N (Real.exp (52/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 52 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*52=52/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric52.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (52/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(452811/4000000) ≤ normalizingMass true N (Real.exp (52/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1443830910000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted52.K273

namespace Section4.Next431Sifted52.K274
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 274 ≤ k ∧ k ≤ 274) :
    PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k ≤
      3662494642096097485979343 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 274 ≤ k ∧ k ≤ 274) :
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1 ≤ 3472682388608 ∧
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2 ≤ 1627835280089536 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 274 ≤ k ∧ k ≤ 274) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
      (3662494642096097485979343/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap52.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ)/(Next431Gap52.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ) ≤
      3662494642096097485979343 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap52.S by norm_num [Next431Gap52.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap52.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 274 ≤ k ∧ k ≤ 274)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 52) ≤
      (3305033475362627/694800:ℝ)*Real.sqrt N+(35757776470198/15:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 52 k (by
      have hkR : (k : ℝ) ≤ 274 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 52) (complete_prime N (1/8) 52)] at ha
  have hr := Next431Numeric52.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 52) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude52.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1:ℝ) ≤
      3472682388608 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2:ℝ) ≤
      1627835280089536 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..274 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 274 ≤ k ∧ k ≤ 274)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16))
    (hs : (1636144790000000:ℝ) ≤ Real.sqrt N) :
    (1998959311/2000000000:ℝ) ≤ siftedA true N (Real.exp (52/8)) 1 /
      normalizingMass true N (Real.exp (52/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 52 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*52=52/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric52.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (52/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(452811/4000000) ≤ normalizingMass true N (Real.exp (52/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1636144790000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted52.K274

namespace Section4.Next431Sifted52.K275
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 275 ≤ k ∧ k ≤ 275) :
    PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k ≤
      3454969234574265568918953 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 275 ≤ k ∧ k ≤ 275) :
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1 ≤ 3736145723040 ∧
    (rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2 ≤ 1758813595904608 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 275 ≤ k ∧ k ≤ 275) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
      (3454969234574265568918953/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap52.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 52) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ)/(Next431Gap52.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap52.upper Next431Gap52.lower false k:ℝ) ≤
      3454969234574265568918953 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap52.S by norm_num [Next431Gap52.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap52.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 275 ≤ k ∧ k ≤ 275)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 52) ≤
      (1428153831141479/277920:ℝ)*Real.sqrt N+(5129416732257/2:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 52 k (by
      have hkR : (k : ℝ) ≤ 275 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 52) (complete_prime N (1/8) 52)] at ha
  have hr := Next431Numeric52.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 52) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude52.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).1:ℝ) ≤
      3736145723040 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude52.upper Next431Amplitude52.lower false k).2:ℝ) ≤
      1758813595904608 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 52) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..275 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 275 ≤ k ∧ k ≤ 275)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16))
    (hs : (1854222640000000:ℝ) ≤ Real.sqrt N) :
    (4997538073/5000000000:ℝ) ≤ siftedA true N (Real.exp (52/8)) 1 /
      normalizingMass true N (Real.exp (52/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 52 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*52=52/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric52.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (52/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(452811/4000000) ≤ normalizingMass true N (Real.exp (52/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-1854222640000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted52.K275

namespace Section4.Next431Sifted52
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
def sqrtFloor (k : ℕ) : ℝ :=
  if k = 270 then 1056300620000000 else
  if k = 271 then 1089891370000000 else
  if k = 272 then 1274019840000000 else
  if k = 273 then 1443830910000000 else
  if k = 274 then 1636144790000000 else
  if k = 275 then 1854222640000000 else
  0
def lowerBound (k : ℕ) : ℝ :=
  if k = 270 then (4996816999/5000000000) else
  if k = 271 then (9993809/10000000) else
  if k = 272 then (9994191717/10000000000) else
  if k = 273 then (4997251011/5000000000) else
  if k = 274 then (1998959311/2000000000) else
  if k = 275 then (4997538073/5000000000) else
  0
/-- A shared interface covering the original selector interval. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 270 ≤ k ∧ k ≤ 275)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16))
    (hs : sqrtFloor k ≤ Real.sqrt N) :
    lowerBound k ≤ siftedA true N (Real.exp (52/8)) 1 /
      normalizingMass true N (Real.exp (52/8)) := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · exact K270.normalized_sifted_lower N 270 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K271.normalized_sifted_lower N 271 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K272.normalized_sifted_lower N 272 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K273.normalized_sifted_lower N 273 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K274.normalized_sifted_lower N 274 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K275.normalized_sifted_lower N 275 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
end
end Section4.Next431Sifted52
