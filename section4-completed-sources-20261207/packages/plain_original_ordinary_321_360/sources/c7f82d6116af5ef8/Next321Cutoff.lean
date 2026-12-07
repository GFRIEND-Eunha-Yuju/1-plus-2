import Section4.Next321Corrections
import Section4.Next318Cutoff
import Section4.PlainCutoffTransport
import Section4.Next318PrimeTable
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next321Cutoff
open scoped BigOperators Classical
open ChenSections LowerArithmetic LowerOrdinaryProof LowerRowProof Manuscript
open Section4Integration OrdinaryCorrections OrdinaryProgressions OrdinarySquareTail
open OrdinaryLowerParametric RosserLogBins RosserDensityGap PlainCutoffTransport
noncomputable section
/-- Both actual extra prime bins are paid using their certified survival factors. -/
theorem all_square_deletion_lt {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (squareDebit true N (Real.exp (46/8)) + deletionLoss true N) /
      normalizingMass true N (Real.exp (46/8)) < (211419/50000000:ℝ) := by
  have hN := OrdinaryLowerNumerical.positive_N N (by linarith)
  have hold := Next321Corrections.all_square_deletion_lt he hlo hhi
  have hm0 := normalizingMass_pos true hN (Real.exp (11/2))
  have hm1 := normalizingMass_pos true hN (Real.exp (46/8))
  have hraw := square_antitone true hN
    (Real.exp_le_exp.mpr (by norm_num : (11/2:ℝ) ≤ 46/8))
  let rho : ℝ := (9799287837453337162948492170/10000000000000000000000000000:ℝ) * (9774338258886457038158031609/10000000000000000000000000000:ℝ)
  have hprod : rho * eulerProduct N (Real.exp (11/2)) ≤
      eulerProduct N (Real.exp (46/8)) := by
    have h := mul_le_mul_of_nonneg_left (product_45_lower N)
      (by norm_num : 0 ≤ (9799287837453337162948492170/10000000000000000000000000000:ℝ))
    apply le_trans ?_ (Next318Cutoff.product_46_lower N)
    simpa only [rho, mul_assoc] using h
  have hmass := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (N:ℝ)/6 by positivity)
  have hmass' : rho * normalizingMass true N (Real.exp (11/2)) ≤
      normalizingMass true N (Real.exp (46/8)) := by
    simpa only [normalizingMass, ite_true, mul_left_comm, mul_assoc] using hmass
  have hold' := (div_lt_iff₀ hm0).mp hold
  change squareDebit true N (Real.exp (11/2)) + deletionLoss true N <
    (81/20000)*normalizingMass true N (Real.exp (11/2)) at hold'
  have hnum : (81/20000:ℝ) < (211419/50000000) * rho := by norm_num [rho]
  have hpay := mul_lt_mul_of_pos_right hnum hm0
  have hpay' := mul_le_mul_of_nonneg_left hmass' (by norm_num : (0:ℝ) ≤ 211419/50000000)
  apply (div_lt_iff₀ hm1).mpr
  nlinarith only [hraw, hold', hpay, hpay']
end
end Section4.Next321Cutoff
