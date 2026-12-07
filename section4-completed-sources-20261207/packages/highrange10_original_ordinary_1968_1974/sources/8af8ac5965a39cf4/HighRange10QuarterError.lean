import Section4Integration.HighRange07Error
import Section4Integration.HighRange10TightTransport
import Section4Integration.HighRange05Error
import Section4Integration.HighRange03TightBin
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
namespace Section4Integration.HighRange10.Quarter
open Real Section4 Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.Linear80Upper Section4Integration.Linear80Middle
open Section4Integration.HighRange10.Tight Section4Integration.LinearSharpCountInput
open Section4Integration.LinearProductionEuler Section4Integration.HighRange01
noncomputable section

/-- A rational half-step exponential bound, proved from the existing analytic theorem. -/
theorem exp_neg_quarter_upper : exp (-(1:ℝ)/4) ≤ (778801/1000000:ℝ) := by
  have hp := exp_pos (-(1:ℝ)/4)
  have hs : exp (-(1:ℝ)/4)^2 = exp (-(1:ℝ)/2) := by
    rw [← exp_nat_mul]
    norm_num
  have hh : exp (-(1:ℝ)/2) ≤ (6065309/10000000:ℝ) := by
    have hhpos := exp_pos (-(1:ℝ)/2)
    have hhsq : exp (-(1:ℝ)/2)^2 = exp (-1) := by
      rw [← exp_nat_mul]
      norm_num
    nlinarith only [hhpos, hhsq, Real.exp_neg_one_lt_d9]
  nlinarith only [hp, hs, hh]

theorem exp_neg_quarters_upper (r : ℕ) :
    exp (-(r:ℝ)/4) ≤ (778801/1000000:ℝ)^r := by
  have h := pow_le_pow_left₀ (exp_pos (-(1:ℝ)/4)).le exp_neg_quarter_upper r
  rw [← exp_nat_mul] at h
  convert h using 1 <;> congr 1 <;> ring

/-- The auxiliary level may vary by bin; no source cutoff or target is changed. -/
theorem middle_scale_quarters (k r : ℕ) (hk : k ≤ 2173) (t lo : ℝ)
    (hlevel : t+(k:ℝ) = lo/2-2-(r:ℝ)/4) :
    exp t*exp (-lo/2)/(countRatio:ℝ)^k ≤
      (135336/1000000)*(778801/1000000:ℝ)^r := by
  have hs := middle_scale_upper k hk (t+(r:ℝ)/4) lo (by linarith only [hlevel])
  have hid : (exp (t+(r:ℝ)/4)*exp (-lo/2)/(countRatio:ℝ)^k)*exp (-(r:ℝ)/4) =
      exp t*exp (-lo/2)/(countRatio:ℝ)^k := by
    have hx : exp (t+(r:ℝ)/4)*exp (-(r:ℝ)/4) = exp t := by
      rw [← exp_add]; congr 1; ring
    calc
      _ = (exp (t+(r:ℝ)/4)*exp (-(r:ℝ)/4))*exp (-lo/2)/(countRatio:ℝ)^k := by ring
      _ = _ := by rw [hx]
  rw [← hid]
  exact (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (exp_neg_quarters_upper r) (by norm_num))

/-- Original error coefficient, retaining the cell's actual level and endpoint. -/
theorem exp_cellError_quarters (state : Bool) (top k r : ℕ) (hk : k ≤ 2173)
    (lo hi t C E F M : ℝ) (hhi0 : 0 ≤ hi)
    (hlevel : t+(k:ℝ) = lo/2-2-(r:ℝ)/4)
    (hE : (eulerVolume fullDensity (completeOddPrimes 1 top))⁻¹ ≤ E)
    (hF : max (3127/500:ℝ) ((43/80)*(t+1*k))+hi/1000000 ≤ F)
    (hM : 2*E*F*((135336/1000000)*(778801/1000000:ℝ)^r) ≤ M)
    (hcount : (countRatio:ℝ)^k * rosserCount (logCost 1) state k (completeOddPrimes 1 top) ≤ C) :
    exp t * cellError state lo hi 1 top k t ≤ M*C := by
  have hcn := rosserCount_nonneg (logCost 1) state k (completeOddPrimes 1 top)
  have hC0 : 0 ≤ C := (mul_nonneg (pow_nonneg countRatio_pos.le _) hcn).trans hcount
  have hqpos : 0 < (countRatio:ℝ)^k := pow_pos countRatio_pos _
  have hC : rosserCount (logCost 1) state k (completeOddPrimes 1 top) ≤ C/(countRatio:ℝ)^k := by
    apply (le_div_iff₀ hqpos).mpr
    simpa only [mul_comm] using hcount
  have hEp : 0 < eulerVolume fullDensity (completeOddPrimes 1 top) := full_euler_pos _ _
  have hE0 : 0 ≤ E := (inv_nonneg.mpr hEp.le).trans hE
  have hs := middle_scale_quarters k r hk t lo hlevel
  let f : ℝ := max (3127/500) ((43/80)*(t+1*k))+hi/1000000
  have hf0 : 0 ≤ f := by dsimp [f]; positivity
  have hF0 : 0 ≤ F := hf0.trans hF
  have hid : exp t * cellError state lo hi 1 top k t =
      (2*rosserCount (logCost 1) state k (completeOddPrimes 1 top)) *
      (eulerVolume fullDensity (completeOddPrimes 1 top))⁻¹ * (exp t*exp (-lo/2))*f := by
    unfold cellError f
    ring
  rw [hid]
  calc
    _ ≤ (2*(C/(countRatio:ℝ)^k))*E*(exp t*exp (-lo/2))*F := by
      gcongr <;> positivity
    _ = (2*E*F)*C*(exp t*exp (-lo/2)/(countRatio:ℝ)^k) := by ring
    _ ≤ (2*E*F)*C*((135336/1000000)*(778801/1000000:ℝ)^r) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ M*C := by nlinarith only [mul_le_mul_of_nonneg_right hM hC0]
end
end Section4Integration.HighRange10.Quarter
