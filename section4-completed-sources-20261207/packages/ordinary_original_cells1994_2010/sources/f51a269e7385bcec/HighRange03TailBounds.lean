import Section4Integration.Actual416LogBound
import Section4Integration.Linear80MiddleBins

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Section4Integration.HighRange03
open Real Section4Integration.WeightedCompanionHarmonic
open Section4Integration.Actual416
open Section4Integration.LinearHighPrimeBins Section4Integration.Linear80MiddleBins
noncomputable section

lemma exp_large {a : ℝ} (ha : 100 ≤ a) : (10:ℝ)^30 ≤ exp a := by
  have htwo : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  calc
    _ ≤ (2:ℝ)^100 := by norm_num
    _ ≤ (exp 1)^100 := pow_le_pow_left₀ (by positivity) htwo _
    _ = exp 100 := by rw [← exp_nat_mul]; norm_num
    _ ≤ exp a := exp_le_exp.mpr ha

lemma exp_neg_half_small {a : ℝ} (ha : 200 ≤ a) :
    exp (-a/2) ≤ 1/(10:ℝ)^30 := by
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(10:ℝ)^30)
    (exp_large (a := a/2) (by linarith))
  simpa only [one_div, ← exp_neg, neg_div] using h

lemma reciprocal_unit_upper {a : ℝ} (ha : 200 ≤ a) :
    reciprocalInflation a ≤ 1+1/(10:ℝ)^12 := by
  have h := exp_large (a := a) (by linarith)
  unfold reciprocalInflation
  have hp : 0 < exp a - 1 := by linarith
  have hb : 1/(exp a-1) ≤ 1/(10:ℝ)^12 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [h]
  linarith only [hb]

lemma theta_unit_upper {a : ℝ} (ha : 200 ≤ a) (hb : a+1 ≤ 1500) :
    thetaRadius a (a+1) ≤ 1/(10:ℝ)^12 := by
  have hea := exp_neg_half_small (a := a) (by linarith)
  have heb := exp_neg_half_small (a := a+1) (by linarith)
  have h1 := mul_le_mul (show a ≤ 1500 by linarith) hea
    (exp_pos _).le (by norm_num : (0:ℝ) ≤ 1500)
  have h2 := mul_le_mul hb heb (exp_pos _).le (by norm_num : (0:ℝ) ≤ 1500)
  have h3 := mul_le_mul hb hea (exp_pos _).le (by norm_num : (0:ℝ) ≤ 1500)
  unfold thetaRadius
  ring_nf at *
  linarith only [h1,h2,h3]

lemma harmonic_unit_upper {a : ℝ} (ha : 200 ≤ a) (hb : a+1 ≤ 1500) :
    sourceHarmonics a (a+1) ≤ (1/a+1/(a+1))/2 + 1/(10:ℝ)^12 := by
  rw [sourceHarmonics_eq_theta (by linarith) (by linarith) (by linarith)]
  exact add_le_add (log_unit_bin_upper (by linarith)) (theta_unit_upper ha hb)

lemma prime_count_unit_upper {a : ℝ} (ha : 200 ≤ a) (hb : a+1 ≤ 1500) :
    highPrimeCount a (a+1) ≤ (64/100:ℝ)*exp (a+1)/a := by
  have hapos : 0 < a := by linarith
  have hE : 0 < exp (a+1) := exp_pos _
  have hEA : exp a ≤ exp (a+1) := exp_le_exp.mpr (by linarith)
  have hbase : exp (a+1) ≤ (11/4:ℝ)*exp a := by
    rw [exp_add]
    nlinarith only [mul_le_mul_of_nonneg_left (show exp 1 ≤ (11/4:ℝ) by linarith [exp_one_lt_d9]) (exp_pos a).le]
  have hs (x : ℝ) (hx : 200 ≤ x) : exp (x/2) ≤ exp x/(10:ℝ)^30 := by
    have h := mul_le_mul_of_nonneg_right (exp_neg_half_small hx) (exp_pos x).le
    have hid : exp (-x/2)*exp x = exp (x/2) := by rw [← exp_add]; congr 1; ring
    rw [hid] at h
    simpa only [div_mul_eq_mul_div, one_mul] using h
  have hsa := (hs a (by linarith)).trans (div_le_div_of_nonneg_right hEA (by positivity))
  have hsb := hs (a+1) (by linarith)
  have ha2 : a^2 ≤ (1500:ℝ)^2 := by nlinarith
  have hb2 : (a+1)^2 ≤ (1500:ℝ)^2 := by nlinarith
  have hpa := mul_le_mul hsa ha2 (sq_nonneg _) (by positivity : 0 ≤ exp (a+1)/(10:ℝ)^30)
  have hpb := mul_le_mul hsb hb2 (sq_nonneg _) (by positivity : 0 ≤ exp (a+1)/(10:ℝ)^30)
  unfold highPrimeCount
  apply (div_le_div_iff_of_pos_right hapos).mpr
  nlinarith only [hbase, hpa, hpb, hE]

end
end Section4Integration.HighRange03
