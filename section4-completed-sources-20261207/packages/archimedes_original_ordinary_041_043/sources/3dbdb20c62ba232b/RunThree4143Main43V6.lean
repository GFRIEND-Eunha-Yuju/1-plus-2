import Section4.RunThree4143AnalyticV3
import ChenSections.LowerRowProofTrans
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace Section4.RunThree4143Main43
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

theorem log_sqrtDen_lt : Real.log (172730756791:ℝ) < (207/8:ℝ) := by
  have h := (ChenSections.LowerRowProof.Bound.logarithm (172730756791:ℚ)).sound (by decide +kernel)
  have hh : (ChenSections.LowerRowProof.Bound.logarithm (172730756791:ℚ)).hi < (207/8:ℚ) := by decide +kernel
  have hh' := Rat.cast_lt (K := ℝ).mpr hh
  norm_num only [Rat.cast_ofNat,Rat.cast_div] at h hh'
  exact h.2.trans_lt hh'

theorem sqrt_lower (N : ℕ) (hlo : (207/4:ℝ) ≤ Real.log (N:ℝ)) :
    (172730756791:ℝ) ≤ Real.sqrt N := by
  have hn : (0:ℝ) < N := by exact_mod_cast positive_N N (by linarith)
  have he := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 172730756791)).mp log_sqrtDen_lt
  rw [← Real.exp_log hn, ← Real.exp_half]
  exact he.le.trans (Real.exp_le_exp.mpr (by linarith))

theorem fee_le (N : ℕ) (hlo : (207/4:ℝ) ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 52) :
    groupedFee true N (logCost (1/16)) 412 (completePrimes N (1/16) 78) ≤
      (24236226409/23160:ℝ) * Real.sqrt N + (5662865000/3:ℝ) := by
  have hN := positive_N N (by linarith : 43 ≤ Real.log (N:ℝ))
  have hlog : 0 ≤ Real.log (N:ℝ) := by linarith
  have hr0 : 0 ≤ restrictionLoss N (completePrimes N (1/16) 78) := by
    unfold restrictionLoss shapeCap
    positivity
  have hf := quadratic_grouped_fee hN (by linarith) (1/16) (by norm_num) 78 412 (by norm_num)
  have ha := amplitude_le43 N
    ((3/10:ℝ)*Real.sqrt N + 2 + restrictionLoss N (completePrimes N (1/16) 78))
    ((50/193:ℝ)*Real.sqrt N) (by positivity) (by positivity)
  have hr := restriction_le N 78 (by omega) (by linarith) hhi
  nlinarith only [hf,ha,hr]

/-- Actual all-prime witness at the unmodified cutoff; every numerical term is proved. -/
theorem normalized_sifted_lower (N : ℕ) (hlo : (207/4:ℝ) ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 52) :
    (399842101/400000000:ℝ) ≤ siftedA true N z78 1 / normalizingMass true N z78 := by
  have hN := positive_N N (by linarith : 43 ≤ Real.log (N:ℝ))
  have hp := selected_sifted_lower true N (1/16) (by norm_num) 78 412 (by norm_num)
  rw [gap_exact43] at hp
  have hz : Real.exp ((1/16:ℝ)*78) = z78 := by congr 1 <;> norm_num [z78]
  simp only [Nat.cast_ofNat] at hp
  rw [hz] at hp
  have hf := fee_le N hlo hhi
  have hs := sqrt_lower N hlo
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg N)
  have hsn : (172730756791:ℝ)*Real.sqrt N ≤ (N:ℝ) := by
    nlinarith only [hs2, mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg (N:ℝ))]
  have hv := mul_le_mul_of_nonneg_left (volume78_lower N) (show 0 ≤ (N:ℝ)/6 by positivity)
  have hm : (335369744128713375/13366683694035632128:ℝ)*(N:ℝ) ≤ normalizingMass true N z78 := by
    convert hv using 1 <;> norm_num [normalizingMass,volume78] <;> ring
  apply (le_div_iff₀ (normalizingMass_pos true hN z78)).mpr
  norm_num only [gap43] at hp
  nlinarith only [hp,hf,hs,hsn,hm]
end
end Section4.RunThree4143Main43
