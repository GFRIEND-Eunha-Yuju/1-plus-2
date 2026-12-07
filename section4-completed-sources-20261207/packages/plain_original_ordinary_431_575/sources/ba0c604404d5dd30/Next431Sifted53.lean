import Section4.Next431Numeric53
import Section4.Next431Gap53
import Section4.Next431Amplitude53
import Section4.Next318Sifted
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Sifted53.K276
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 276 ≤ k ∧ k ≤ 276) :
    PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k ≤
      4382349827847007249390332 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 276 ≤ k ∧ k ≤ 276) :
    (rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).1 ≤ 5013153052416 ∧
    (rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).2 ≤ 2371254229172608 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 276 ≤ k ∧ k ≤ 276) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 53) ≤
      (1095587456961751812347583/2500000000000000000000000000:ℝ) := by
  have h := Next431Gap53.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 53) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k:ℝ)/(Next431Gap53.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k:ℝ) ≤
      4382349827847007249390332 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap53.S by norm_num [Next431Gap53.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap53.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 276 ≤ k ∧ k ≤ 276)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 53) ≤
      (2406384696218527/347400:ℝ)*Real.sqrt N+(18620904436882/5:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 53 k (by
      have hkR : (k : ℝ) ≤ 276 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 53) (complete_prime N (1/8) 53)] at ha
  have hr := Next431Numeric53.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 53) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude53.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 53))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).1:ℝ) ≤
      5013153052416 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).2:ℝ) ≤
      2371254229172608 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 53) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..276 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 276 ≤ k ∧ k ≤ 276)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8))
    (hs : (2100705000000000:ℝ) ≤ Real.sqrt N) :
    (4996920079/5000000000:ℝ) ≤ siftedA true N (Real.exp (53/8)) 1 /
      normalizingMass true N (Real.exp (53/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 53 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*53=53/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric53.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (53/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(11130479/100000000) ≤ normalizingMass true N (Real.exp (53/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-2100705000000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted53.K276

namespace Section4.Next431Sifted53.K277
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 277 ≤ k ∧ k ≤ 277) :
    PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k ≤
      4140598642278964427834676 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 277 ≤ k ∧ k ≤ 277) :
    (rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).1 ≤ 5401564427232 ∧
    (rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).2 ≤ 2565804419549600 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 277 ≤ k ∧ k ≤ 277) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 53) ≤
      (1035149660569741106958669/2500000000000000000000000000:ℝ) := by
  have h := Next431Gap53.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 53) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k:ℝ)/(Next431Gap53.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k:ℝ) ≤
      4140598642278964427834676 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap53.S by norm_num [Next431Gap53.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap53.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 277 ≤ k ∧ k ≤ 277)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 53) ≤
      (10413611739286541/1389600:ℝ)*Real.sqrt N+(80254493694881/20:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 53 k (by
      have hkR : (k : ℝ) ≤ 277 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 53) (complete_prime N (1/8) 53)] at ha
  have hr := Next431Numeric53.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 53) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude53.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 53))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).1:ℝ) ≤
      5401564427232 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).2:ℝ) ≤
      2565804419549600 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 53) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..277 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 277 ≤ k ∧ k ≤ 277)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8))
    (hs : (2533691440000000:ℝ) ≤ Real.sqrt N) :
    (624641563/625000000:ℝ) ≤ siftedA true N (Real.exp (53/8)) 1 /
      normalizingMass true N (Real.exp (53/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 53 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*53=53/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric53.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (53/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(11130479/100000000) ≤ normalizingMass true N (Real.exp (53/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-2533691440000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted53.K277

namespace Section4.Next431Sifted53.K278
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 278 ≤ k ∧ k ≤ 278) :
    PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k ≤
      3911459514766447074680920 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 278 ≤ k ∧ k ≤ 278) :
    (rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).1 ≤ 5819372309152 ∧
    (rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).2 ≤ 2775921115804192 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 278 ≤ k ∧ k ≤ 278) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 53) ≤
      (97786487869161176867023/250000000000000000000000000:ℝ) := by
  have h := Next431Gap53.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 53) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k:ℝ)/(Next431Gap53.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k:ℝ) ≤
      3911459514766447074680920 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap53.S by norm_num [Next431Gap53.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap53.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 278 ≤ k ∧ k ≤ 278)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 53) ≤
      (11264618929485001/1389600:ℝ)*Real.sqrt N+(778159190964419/180:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 53 k (by
      have hkR : (k : ℝ) ≤ 278 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 53) (complete_prime N (1/8) 53)] at ha
  have hr := Next431Numeric53.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 53) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude53.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 53))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).1:ℝ) ≤
      5819372309152 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).2:ℝ) ≤
      2775921115804192 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 53) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..278 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 278 ≤ k ∧ k ≤ 278)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8))
    (hs : (2783138800000000:ℝ) ≤ Real.sqrt N) :
    (9994518433/10000000000:ℝ) ≤ siftedA true N (Real.exp (53/8)) 1 /
      normalizingMass true N (Real.exp (53/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 53 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*53=53/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric53.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (53/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(11130479/100000000) ≤ normalizingMass true N (Real.exp (53/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-2783138800000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted53.K278

namespace Section4.Next431Sifted53.K279
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 279 ≤ k ∧ k ≤ 279) :
    PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k ≤
      3694404264034081797902973 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 279 ≤ k ∧ k ≤ 279) :
    (rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).1 ≤ 6268573379520 ∧
    (rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).2 ≤ 3002732301344256 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 279 ≤ k ∧ k ≤ 279) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 53) ≤
      (3694404264034081797902973/10000000000000000000000000000:ℝ) := by
  have h := Next431Gap53.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 53) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k:ℝ)/(Next431Gap53.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k:ℝ) ≤
      3694404264034081797902973 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap53.S by norm_num [Next431Gap53.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap53.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 279 ≤ k ∧ k ≤ 279)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 53) ≤
      (33841975140191/3860:ℝ)*Real.sqrt N+(9313619962141/2:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 53 k (by
      have hkR : (k : ℝ) ≤ 279 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 53) (complete_prime N (1/8) 53)] at ha
  have hr := Next431Numeric53.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 53) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude53.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 53))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).1:ℝ) ≤
      6268573379520 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).2:ℝ) ≤
      3002732301344256 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 53) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..279 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 279 ≤ k ∧ k ≤ 279)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8))
    (hs : (3357337060000000:ℝ) ≤ Real.sqrt N) :
    (9994897893/10000000000:ℝ) ≤ siftedA true N (Real.exp (53/8)) 1 /
      normalizingMass true N (Real.exp (53/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 53 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*53=53/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric53.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (53/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(11130479/100000000) ≤ normalizingMass true N (Real.exp (53/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-3357337060000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted53.K279

namespace Section4.Next431Sifted53.K280
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PrunedConductorRounding PrunedDeletion
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
/-- Certified envelope for this exact original lower selector. -/
lemma gap_envelope (k : ℕ) (hk : 280 ≤ k ∧ k ≤ 280) :
    PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k ≤
      3489244189645789118009524 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma head_envelope (k : ℕ) (hk : 280 ≤ k ∧ k ≤ 280) :
    (rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).1 ≤ 6750514776768 ∧
    (rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).2 ≤ 3247064955398208 := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k <;> decide +kernel
lemma full_gap_le (k : ℕ) (hk : 280 ≤ k ∧ k ≤ 280) :
    normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 53) ≤
      (872311047411447279502381/2500000000000000000000000000:ℝ) := by
  have h := Next431Gap53.full_gap_le_integer false ⟨k,by omega⟩
  change normalizedGap (logCost (1/8)) fullDensity false k (completeOddPrimes (1/8) 53) ≤
    (PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k:ℝ)/(Next431Gap53.S:ℝ) at h
  have hg : (PlainFiniteTableCertificate.rowsValue Next431Gap53.upper Next431Gap53.lower false k:ℝ) ≤
      3489244189645789118009524 := by exact_mod_cast gap_envelope k hk
  have hb := div_le_div_of_nonneg_right hg (show (0:ℝ) ≤ Next431Gap53.S by norm_num [Next431Gap53.S])
  exact h.trans (by convert hb using 1 <;> norm_num [Next431Gap53.S])
lemma actual_grouped_fee_le (N k : ℕ) (hk : 280 ≤ k ∧ k ≤ 280)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) k (completePrimes N (1/8) 53) ≤
      (2195402664832139/231600:ℝ)*Real.sqrt N+(150445066300991/30:ℝ) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 53 k (by
      have hkR : (k : ℝ) ≤ 280 := by exact_mod_cast hk.2
      linarith)
  rw [OrdinaryLowerSelection.amplitude_lower_eq_selected _ _ _
    (completePrimes_nodup N (1/8) 53) (complete_prime N (1/8) 53)] at ha
  have hr := Next431Numeric53.restriction_le N hlo hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 53) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := Next431Amplitude53.selected_amplitude_le N false k (by omega)
    ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 53))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hc := head_envelope k hk
  have hc1 : ((rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).1:ℝ) ≤
      6750514776768 := by exact_mod_cast hc.1
  have hc2 : ((rowsValue Next431Amplitude53.upper Next431Amplitude53.lower false k).2:ℝ) ≤
      3247064955398208 := by exact_mod_cast hc.2
  have hm := mul_le_mul_of_nonneg_left hc1
    (show 0 ≤ (3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 53) by positivity)
  have ht := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (50/193:ℝ)*Real.sqrt N by positivity)
  exact (ha.trans hf).trans (by nlinarith)
/-- Height-uniform lower bound using any of the original K241..280 selectors. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 280 ≤ k ∧ k ≤ 280)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8))
    (hs : (3687562690000000:ℝ) ≤ Real.sqrt N) :
    (9995125041/10000000000:ℝ) ≤ siftedA true N (Real.exp (53/8)) 1 /
      normalizingMass true N (Real.exp (53/8)) := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 53 k (by omega)
  simp only [Nat.cast_ofNat, show (1/8:ℝ)*53=53/8 by norm_num] at hm
  have hg := full_gap_le k hk
  have hv := Next431Numeric53.volume_lower N
  have hf := actual_grouped_fee_le N k hk hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hmpos := normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (53/8))
  have hgap := mul_le_mul_of_nonneg_right hg hmpos.le
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(11130479/100000000) ≤ normalizingMass true N (Real.exp (53/8)) at hnvol
  apply (le_div_iff₀ hmpos).mpr
  have hsq : 0 ≤ (Real.sqrt N-3687562690000000)^2 := sq_nonneg _
  nlinarith
end
end Section4.Next431Sifted53.K280

namespace Section4.Next431Sifted53
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
def sqrtFloor (k : ℕ) : ℝ :=
  if k = 276 then 2100705000000000 else
  if k = 277 then 2533691440000000 else
  if k = 278 then 2783138800000000 else
  if k = 279 then 3357337060000000 else
  if k = 280 then 3687562690000000 else
  0
def lowerBound (k : ℕ) : ℝ :=
  if k = 276 then (4996920079/5000000000) else
  if k = 277 then (624641563/625000000) else
  if k = 278 then (9994518433/10000000000) else
  if k = 279 then (9994897893/10000000000) else
  if k = 280 then (9995125041/10000000000) else
  0
/-- A shared interface covering the original selector interval. -/
theorem normalized_sifted_lower (N k : ℕ) (hk : 276 ≤ k ∧ k ≤ 280)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8))
    (hs : sqrtFloor k ≤ Real.sqrt N) :
    lowerBound k ≤ siftedA true N (Real.exp (53/8)) 1 /
      normalizingMass true N (Real.exp (53/8)) := by
  obtain ⟨hl,hu⟩ := hk
  interval_cases k
  · exact K276.normalized_sifted_lower N 276 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K277.normalized_sifted_lower N 277 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K278.normalized_sifted_lower N 278 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K279.normalized_sifted_lower N 279 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
  · exact K280.normalized_sifted_lower N 280 (by omega) hlo hhi (by simpa [sqrtFloor] using hs)
end
end Section4.Next431Sifted53
