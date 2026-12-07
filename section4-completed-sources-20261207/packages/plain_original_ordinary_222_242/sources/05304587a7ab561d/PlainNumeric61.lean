import Section4.PlainNumeric60
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.PlainNumeric61
open scoped BigOperators Classical
open RosserLogBins RosserArithmetic OrdinaryLowerParametric OrdinaryLowerNumerical
open PlainActualAmplitude44 PlainFold44 RemovedPrimePowers PlainNumeric60
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
lemma omega_N_le_89 (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) : (omega N : ℝ) ≤ 89 := by
  have hn := positive_N N (by linarith)
  have h := omega_mul_log_two_le hn
  have h2 : (69/100:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hw : (0:ℝ) ≤ omega N := by positivity
  nlinarith

lemma input_loss_le_2166 (N r : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (hr : r.Prime) :
    PlainSignedSource.inputLoss N (r*(completePrimes N (1/8) 44).prod) ≤ 2166 := by
  have hn := positive_N N (by linarith)
  have hp : 0 < (completePrimes N (1/8) 44).prod :=
    List.prod_pos (fun p h => (complete_prime N (1/8) 44 p h).pos)
  have hm := omega_mul_le hn (Nat.mul_pos hr.pos hp)
  have ho := omega_outer_prod_le N r hr
  have hn87 := omega_N_le_89 N hlo hhi
  have hm' : (omega (N*(r*(completePrimes N (1/8) 44).prod)) : ℝ) ≤ 142 := by
    have hmR : (omega (N*(r*(completePrimes N (1/8) 44).prod)):ℝ) ≤
        (omega N:ℝ) + omega (r*(completePrimes N (1/8) 44).prod) := by exact_mod_cast hm
    have hoR : (omega (r*(completePrimes N (1/8) 44).prod):ℝ) ≤ 53 := by exact_mod_cast ho
    linarith
  have hx := mul_le_mul hhi hm' (by positivity) (by norm_num : (0:ℝ) ≤ 61)
  norm_num [PlainSignedSource.inputLoss, shapeCap]
  linarith

lemma external_deletion_le_809 (N r : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (hr : r.Prime) :
    shapeCap true * (Real.log N * (omega (r*(completePrimes N (1/8) 44).prod):ℝ)) ≤ 809 := by
  have ho : (omega (r*(completePrimes N (1/8) 44).prod):ℝ) ≤ 53 := by
    exact_mod_cast omega_outer_prod_le N r hr
  have h := mul_le_mul hhi ho (by positivity) (by norm_num : (0:ℝ) ≤ 61)
  norm_num [shapeCap]
  linarith


end
end Section4.PlainNumeric61
