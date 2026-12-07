import Section4.PlainSifted61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.PlainSifted61Sharp
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PlainActualAmplitude44 PlainSifted44
open PlainFold44 PrunedConductorRounding PrunedDeletion RemovedPrimePowers
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open PlainSifted61
/-- Actual source sieve bound; no full-table N-coprimality or numeric premise. -/
theorem sifted_lower_99952 (N : ℕ) (hlo : 60 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) :
    (99952/100000:ℝ)*normalizingMass true N (Real.exp (11/2)) ≤
      siftedA true N (Real.exp (11/2)) 1 := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 44 232 (by decide)
  norm_num only [show (1/8:ℝ)*44=11/2 by norm_num] at hm
  have hg := full_gap_le
  have hv := volume_lower N
  have hs := sqrt_lower_1e13 N hlo
  have hf := actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hm0 := (normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (11/2))).le
  have hgap := mul_le_mul_of_nonneg_right hg hm0
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(13/100) ≤ normalizingMass true N (Real.exp (11/2)) at hnvol
  have hsq : 0 ≤ (Real.sqrt N-10000000000000)^2 := sq_nonneg _
  nlinarith

/-- The normalization is the true N-dependent mass, not a fixed Euler proxy. -/
theorem normalized_sifted_lower_99952 (N : ℕ) (hlo : 60 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) :
    (99952/100000:ℝ) ≤ siftedA true N (Real.exp (11/2)) 1 /
      normalizingMass true N (Real.exp (11/2)) := by
  exact (le_div_iff₀ (normalizingMass_pos true (positive_N N (by linarith)) _)).mpr
    (sifted_lower_99952 N hlo hhi)

end
end Section4.PlainSifted61Sharp
