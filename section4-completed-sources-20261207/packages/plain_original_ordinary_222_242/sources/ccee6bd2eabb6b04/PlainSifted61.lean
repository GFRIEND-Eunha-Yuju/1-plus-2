import Section4.PlainOrdinary166Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.PlainSifted61
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap RosserLocalDensity OrdinaryLowerGapComparison
open OrdinaryLowerParametric OrdinaryLowerNumerical PlainActualAmplitude44 PlainSifted44
open PlainFold44 PrunedConductorRounding PrunedDeletion RemovedPrimePowers
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
lemma restriction_le (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) : restrictionLoss N (completePrimes N (1/8) 44) ≤ 10584 := by
  have hn := positive_N N (by linarith)
  have hp := List.prod_pos (fun p hp => (complete_prime N (1/8) 44 p hp).pos)
  have hl : Real.log ((N*(completePrimes N (1/8) 44).prod:ℕ):ℝ) ≤ 347 := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    linarith [table_product_log N]
  have ho := omega_le_twice_log (N*(completePrimes N (1/8) 44).prod) (Nat.mul_pos hn hp)
  have hm := mul_le_mul hhi (show (omega (N*(completePrimes N (1/8) 44).prod):ℝ) ≤ 694 by linarith)
    (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 61)
  norm_num [restrictionLoss, shapeCap]
  linarith


lemma sqrt_lower_1e13 (N : ℕ) (hlo : 60 ≤ Real.log (N:ℝ)) :
    (10000000000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary166Bands.sqrt_lower_from_powers N 30 39 60 10000000000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma actual_grouped_fee_le (N : ℕ) (hlo : 60 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) :
    OrdinaryLowerGrouped.groupedFee true N (logCost (1/8)) 232 (completePrimes N (1/8) 44) ≤
      6613472*((3/10:ℝ)*Real.sqrt N+10586) +
      (2497707855/16:ℝ)*((50/193:ℝ)*Real.sqrt N) := by
  have ha := quadratic_grouped_fee (positive_N N (by linarith)) (by linarith : 42.83 ≤ Real.log (N:ℝ))
    (1/8) (by norm_num) 44 232 (by norm_num)
  have hr := restriction_le N (by linarith) hhi
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/8) 44) := by
    unfold restrictionLoss
    have : 0 ≤ Real.log (N:ℝ) := by linarith
    norm_num [shapeCap]
    positivity
  have hf := lower_amplitude_le N ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N (1/8) 44))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  exact (ha.trans hf).trans (by nlinarith)

/-- Actual source sieve bound; no full-table N-coprimality or numeric premise. -/
theorem sifted_lower_9995 (N : ℕ) (hlo : 60 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) :
    (9995/10000:ℝ)*normalizingMass true N (Real.exp (11/2)) ≤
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
theorem normalized_sifted_lower_9995 (N : ℕ) (hlo : 60 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) :
    (9995/10000:ℝ) ≤ siftedA true N (Real.exp (11/2)) 1 /
      normalizingMass true N (Real.exp (11/2)) := by
  exact (le_div_iff₀ (normalizingMass_pos true (positive_N N (by linarith)) _)).mpr
    (sifted_lower_9995 N hlo hhi)

end
end Section4.PlainSifted61
