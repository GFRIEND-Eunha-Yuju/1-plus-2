import Section4Integration.HighRange03TightError
import Section4Integration.LinearProductionScale2173

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Section4Integration.HighRange04
open Real Section4Integration.LinearSharpCountInput
open Section4Integration.LinearProductionEuler
open Section4 Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.Linear80Upper Section4Integration.Linear80Middle
open Section4Integration.Linear80ReservedCell
noncomputable section

/-- Uniform exponential cancellation for the original linear-cell levels. -/
theorem middle_scale_upper (k : ℕ) (hk : k ≤ 2273) (b lo : ℝ)
    (hlevel : b + k = lo/2-2) :
    exp b * exp (-lo/2)/(countRatio:ℝ)^k ≤ 135336/1000000 := by
  have hq : (0:ℝ) < (countRatio:ℝ)^k := pow_pos countRatio_pos _
  have hp : (0:ℝ) < ((countRatio:ℝ)*exp 1)^k :=
    pow_pos (mul_pos countRatio_pos (exp_pos _)) _
  have hkr : (k:ℝ) ≤ 2273 := by exact_mod_cast hk
  have hl := countRatio_exp_one_pow_lower k
  have hl' : (999997727:ℝ)/1000000000 ≤ ((countRatio:ℝ)*exp 1)^k := by
    linarith only [hl, hkr]
  have hex : (exp b * exp (-lo/2))*(exp 1)^k = exp (-2) := by
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    push_cast
    linarith only [hlevel]
  have hid : exp b * exp (-lo/2)/(countRatio:ℝ)^k =
      exp (-2)/((countRatio:ℝ)*exp 1)^k := by
    rw [mul_pow]
    apply (div_eq_div_iff hq.ne' (mul_pos hq (pow_pos (exp_pos _) _)).ne').mpr
    nlinarith only [congrArg (fun t : ℝ => t * (countRatio:ℝ)^k) hex]
  rw [hid]
  apply (div_le_iff₀ hp).mpr
  have hprod := mul_le_mul_of_nonneg_left hl' (by norm_num : (0:ℝ) ≤ 135336/1000000)
  nlinarith only [hprod, exp_neg_two_upper]



/-- Original error coefficient, retaining the cell's actual level and endpoint. -/
theorem exp_cellError_tight (state : Bool) (top k : ℕ) (hk : k ≤ 2273)
    (lo hi t C E F M : ℝ) (hhi0 : 0 ≤ hi)
    (hlevel : t+(k:ℝ) = lo/2-2)
    (hE : (eulerVolume fullDensity (completeOddPrimes 1 top))⁻¹ ≤ E)
    (hF : max (3127/500:ℝ) ((43/80)*(t+1*k))+9*hi/12800 ≤ F)
    (hM : 2*E*F*(135336/1000000) ≤ M)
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
  have hs := middle_scale_upper k hk t lo hlevel
  let f : ℝ := max (3127/500) ((43/80)*(t+1*k))+9*hi/12800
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
    _ ≤ (2*E*F)*C*(135336/1000000) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ M*C := by nlinarith only [mul_le_mul_of_nonneg_right hM hC0]
end
end Section4Integration.HighRange04
