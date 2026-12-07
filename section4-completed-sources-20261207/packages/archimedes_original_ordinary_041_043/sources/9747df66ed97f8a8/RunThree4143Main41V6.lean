import Section4.RunThree4143AnalyticV3
import ChenSections.LowerRowProofTrans
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace Section4.RunThree4143Main41
open scoped BigOperators Classical
open Section4.FiniteRosser Section4.RosserArithmetic Section4.RosserLogBins
open Section4.RosserDensityGap Section4.RosserLocalDensity
open Section4.OrdinaryLowerMain Section4.OrdinaryLowerGrouped Section4.OrdinaryLowerParametric
open Section4.OrdinaryLowerSelection Section4.OrdinaryLowerNumerical
open Section4.PrunedConductorRounding Section4.PrunedDeletion
open Section4.RunThree4143Binding Section4.RunThree4143Analytic
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open Section4Integration.RunTwoCutoffFamily50 Section4Integration.RunThree4043Cutoff78
noncomputable section

theorem log_sqrtDen_lt : Real.log (134522848650:ℝ) < (205/8:ℝ) := by
  have h := (ChenSections.LowerRowProof.Bound.logarithm (134522848650:ℚ)).sound (by decide +kernel)
  have hh : (ChenSections.LowerRowProof.Bound.logarithm (134522848650:ℚ)).hi < (205/8:ℚ) := by decide +kernel
  have hh' := Rat.cast_lt (K := ℝ).mpr hh
  norm_num only [Rat.cast_ofNat,Rat.cast_div] at h hh'
  exact h.2.trans_lt hh'

theorem sqrt_lower (N : ℕ) (hlo : (205/4:ℝ) ≤ Real.log (N:ℝ)) :
    (134522848650:ℝ) ≤ Real.sqrt N := by
  have hn : (0:ℝ) < N := by exact_mod_cast positive_N N (by linarith)
  have he := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 134522848650)).mp log_sqrtDen_lt
  rw [← Real.exp_log hn, ← Real.exp_half]
  exact he.le.trans (Real.exp_le_exp.mpr (by linarith))

theorem fee_le (N : ℕ) (hlo : (205/4:ℝ) ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 52) :
    groupedFee true N (logCost (1/16)) 409 (completePrimes N (1/16) 76) ≤
      (39472435037/46320:ℝ) * Real.sqrt N + (4657910000/3:ℝ) := by
  have hN := positive_N N (by linarith : 43 ≤ Real.log (N:ℝ))
  have hlog : 0 ≤ Real.log (N:ℝ) := by linarith
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/16) 76) := by
    unfold restrictionLoss shapeCap
    positivity
  have hf := quadratic_grouped_fee hN (by linarith) (1/16) (by norm_num) 76 409 (by norm_num)
  have ha := amplitude_le41 N
    ((3/10:ℝ)*Real.sqrt N + 2 + restrictionLoss N (completePrimes N (1/16) 76))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hr := restriction_le N 76 (by omega) (by linarith) hhi
  nlinarith only [hf,ha,hr]

/-- Actual all-prime witness at the unmodified cutoff; every numerical term is proved. -/
theorem normalized_sifted_lower (N : ℕ) (hlo : (205/4:ℝ) ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 52) :
    (2499007869/2500000000:ℝ) ≤ siftedA true N z76 1 / normalizingMass true N z76 := by
  have hN := positive_N N (by linarith : 43 ≤ Real.log (N:ℝ))
  have hp := selected_sifted_lower true N (1/16) (by norm_num) 76 409 (by norm_num)
  rw [gap_exact41] at hp
  have hz : Real.exp ((1/16:ℝ)*76) = z76 := by congr 1 <;> norm_num [z76]
  simp only [Nat.cast_ofNat] at hp
  rw [hz] at hp
  have hf := fee_le N hlo hhi
  have hs := sqrt_lower N hlo
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hsn : (134522848650:ℝ)*Real.sqrt N ≤ (N:ℝ) := by
    nlinarith only [hs2, mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg (N:ℝ))]
  have hv := mul_le_mul_of_nonneg_left (volume76_lower N) (show 0 ≤ (N:ℝ)/6 by positivity)
  have hm : (24146621577267363/954763121002545152:ℝ)*(N:ℝ) ≤ normalizingMass true N z76 := by
    convert hv using 1 <;> norm_num [normalizingMass,volume76] <;> ring
  apply (le_div_iff₀ (normalizingMass_pos true hN z76)).mpr
  norm_num only [gap41] at hp
  nlinarith only [hp,hf,hs,hsn,hm]
end
end Section4.RunThree4143Main41
