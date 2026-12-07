import Section4Integration.HighRange01Scale
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Section4Integration.HighRange05
open Real Section4Integration.LinearSharpCountInput
noncomputable section

/-- A lower auxiliary Rosser level, not a change to any original source cutoff. -/
theorem middle_scale_offset_three (k : ℕ) (hk : k ≤ 2173) (t lo : ℝ)
    (hlevel : t+(k:ℝ) = lo/2-3) :
    exp t * exp (-lo/2)/(countRatio:ℝ)^k ≤
      (135336/1000000)*(367880/1000000) := by
  have hs := Section4Integration.HighRange01.middle_scale_upper k hk (t+1) lo
    (by linarith only [hlevel])
  have he : exp (-1) ≤ (367880/1000000:ℝ) := by
    have h := Real.exp_neg_one_lt_d9
    linarith only [h]
  have hex : exp (t+1)*exp (-1) = exp t := by
    rw [← exp_add]
    congr 1
    ring
  have hid : (exp (t+1)*exp (-lo/2)/(countRatio:ℝ)^k)*exp (-1) =
      exp t*exp (-lo/2)/(countRatio:ℝ)^k := by
    calc
      _ = (exp (t+1)*exp (-1))*exp (-lo/2)/(countRatio:ℝ)^k := by ring
      _ = _ := by rw [hex]
  rw [← hid]
  exact (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))
end
end Section4Integration.HighRange05
