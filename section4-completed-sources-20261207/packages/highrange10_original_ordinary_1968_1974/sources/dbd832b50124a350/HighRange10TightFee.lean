import Section4Integration.Linear80ReservedCell
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
namespace Section4Integration.HighRange10.Tight
open Real Section4 Section4Integration.Linear80Family Section4Integration.Linear80Source
open Section4Integration.OrdinaryAPBridge Section4Integration.OrdinaryProgressions
open Section4Integration.OrdinaryCorrections
open Section4.RemovedPrimePowers Section4.OrdinaryLowerMain
open Section4.FiniteRosser Section4.RosserArithmetic Section4.RosserLocalDensity
open Section4.RosserDensityGap Section4.RosserLogBins
open Section4.OrdinaryLowerGapComparison Section4.OrdinaryLowerParametric
open scoped BigOperators
noncomputable section

/-- A stronger elementary size bound, used only to pay actual archimedean and arithmetic terms. -/
lemma exp_half_ge_five_million_linear (x : ℝ) (hx : 40 ≤ x) :
    5000000*x ≤ exp (x/2) := by
  have hb : (8/3:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3) hb 10
  have he : exp (10:ℝ) = (exp 1)^10 := by rw [← exp_nat_mul]; norm_num
  have h16 : (16000:ℝ) ≤ exp 10 := by rw [he]; norm_num at hp; linarith
  have hl := Real.add_one_le_exp ((x-40)/4)
  have hlin : x/40 ≤ exp ((x-40)/4) := by linarith only [hl,hx]
  have hm := mul_le_mul h16 hlin (by linarith : (0:ℝ) ≤ x/40) (exp_pos 10).le
  have heq : exp 10 * exp ((x-40)/4) = exp (x/4) := by rw [← exp_add]; congr 1; ring
  rw [heq] at hm
  have h400 : 400*x ≤ exp (x/4) := by nlinarith only [hm]
  have hs := mul_self_le_mul_self (by linarith : (0:ℝ) ≤ 400*x) h400
  have heq2 : exp (x/4)*exp (x/4) = exp (x/2) := by rw [← exp_add]; congr 1; ring
  rw [heq2] at hs
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x) (by linarith : (0:ℝ) ≤ x-40)]

lemma sqrt_ge_five_million_log {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ log (N:ℝ)) : 5000000*log (N:ℝ) ≤ sqrt N := by
  have h := exp_half_ge_five_million_linear (log (N:ℝ)) (by linarith)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have he : exp (log (N:ℝ)/2) = sqrt N := by
    rw [← Real.log_sqrt hn.le, Real.exp_log (Real.sqrt_pos.mpr hn)]
  rwa [he] at h

/-- The same actual primitive fee. Both archimedean and deletion terms are explicitly paid. -/
theorem primitiveFee_le_reserved {N d : ℕ} [NeZero d]
    (hN : 0 < N) (hlo : 42.83 ≤ log (N:ℝ)) (hd : Odd d)
    (hlevel : log (d:ℝ) ≤ (3/5:ℝ)*log (N:ℝ)) :
    primitiveFee false N d ≤ sqrt N *
      (max (3127/500:ℝ) ((43/80:ℝ)*log d) + log (N:ℝ)/1000000) := by
  have hN1 : 1 < N := by
    by_contra hn
    have he : N = 1 := by omega
    subst N
    norm_num at hlo
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by exact_mod_cast hN
  have hphi : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have hmean : (∑ χ : DirichletCharacter ℂ d, ‖primitiveResidual false N d χ‖) /
      d.totient ≤ sqrt N * max (3127/500:ℝ) ((43/80:ℝ)*log d) + archFee N d := by
    apply (div_le_iff₀ hphi).2
    simpa only [mul_comm] using sum_primitiveResidual_paper_bound hN hlo hd
  have hfour : 4/(N:ℝ) ≤ 4 := by apply (div_le_iff₀ hn0).2; linarith
  have harch : archFee N d ≤ 65*log (N:ℝ) := by unfold archFee; linarith only [hfour,hlevel,hlo]
  have hlog2 : (1/2:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have harith : (8/5:ℝ)*log (N:ℝ)^2/log 2 ≤ (16/5)*log (N:ℝ)^2 := by
    apply (div_le_iff₀ (by linarith : (0:ℝ) < log 2)).2
    nlinarith only [mul_le_mul_of_nonneg_left hlog2 (by positivity : (0:ℝ) ≤ (16/5)*log (N:ℝ)^2)]
  have hs := mul_le_mul_of_nonneg_right (sqrt_ge_five_million_log hN hlo)
    (by linarith : (0:ℝ) ≤ log (N:ℝ))
  have hpay : archFee N d + (8/5:ℝ)*log (N:ℝ)^2/log 2 ≤ sqrt N*log (N:ℝ)/1000000 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ log (N:ℝ))
      (by linarith : (0:ℝ) ≤ log (N:ℝ)-40)]
  have ha := omega_pair_budget (NeZero.pos d) hN1 hlevel
  rw [primitiveFee_eq]
  simp only [shapeCap, Bool.false_eq_true, ↓reduceIte, one_mul]
  nlinarith only [hmean,ha,hpay]
end
end Section4Integration.HighRange10.Tight
