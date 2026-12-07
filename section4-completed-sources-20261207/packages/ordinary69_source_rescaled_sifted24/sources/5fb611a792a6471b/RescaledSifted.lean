import Ordinary69.Head13Sifted
import Ordinary69.Scale

/-! Tighten the actual normalized source sieve using two already accepted components.
No new cutoff, finite witness, or numerical-budget assumption is introduced. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
namespace Ordinary69.RescaledSifted
open scoped BigOperators Classical
open Section4
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PlainActualAmplitude44
open PlainFold44 PrunedConductorRounding PrunedDeletion RemovedPrimePowers
open OrdinaryLowerSelection OrdinaryLowerAmplitude PrunedPrimitiveMoment
open PlainFoldTableCertificate
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open Section4.PlainSifted44
noncomputable section

/-- Source sieve at the unchanged cutoff and exact N-dependent normalizer. -/
theorem sifted_lower_999462 (N : ℕ) (hlo : 233/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60) :
    (999462/1000000:ℝ)*normalizingMass true N (Real.exp (11/2)) ≤
      siftedA true N (Real.exp (11/2)) 1 := by
  have hm := selected_sifted_lower true N (1/8) (by norm_num) 44 232 (by decide)
  norm_num only [show (1/8:ℝ)*44=11/2 by norm_num] at hm
  have hg := full_gap_le
  have hv := Ordinary69.Scale.volume_lower_133 N
  have hs := Ordinary69.Scale.sqrt_lower_4454600000000 N hlo
  have hf := Ordinary69.Head13Sifted.actual_grouped_fee_le N hlo hhi
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hm0 := (normalizingMass_pos true (positive_N N (by linarith)) (Real.exp (11/2))).le
  have hgap := mul_le_mul_of_nonneg_right hg hm0
  have hnvol := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ (N:ℝ)/6 by positivity)
  change (N:ℝ)/6*(133/1000) ≤ normalizingMass true N (Real.exp (11/2)) at hnvol
  have hsq : 0 ≤ (Real.sqrt N-4454600000000)^2 := sq_nonneg _
  nlinarith

theorem normalized_sifted_lower_999462 (N : ℕ) (hlo : 233/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60) :
    (999462/1000000:ℝ) ≤ siftedA true N (Real.exp (11/2)) 1 /
      normalizingMass true N (Real.exp (11/2)) := by
  exact (le_div_iff₀ (normalizingMass_pos true (positive_N N (by linarith)) _)).mpr
    (sifted_lower_999462 N hlo hhi)

end
end Ordinary69.RescaledSifted
