import Section4Integration.HighRange03TightError
import Section4Integration.HighRange05Scale
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
namespace Section4Integration.HighRange05
open Real Section4 Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.Linear80Upper Section4Integration.Linear80Middle
open Section4Integration.Linear80ReservedCell Section4Integration.LinearSharpCountInput
open Section4Integration.LinearProductionEuler Section4Integration.HighRange01
noncomputable section

/-- Original error coefficient, retaining the cell's actual level and endpoint. -/
theorem exp_cellError_offset_three (state : Bool) (top k : ℕ) (hk : k ≤ 2173)
    (lo hi t C E F M : ℝ) (hhi0 : 0 ≤ hi)
    (hlevel : t+(k:ℝ) = lo/2-3)
    (hE : (eulerVolume fullDensity (completeOddPrimes 1 top))⁻¹ ≤ E)
    (hF : max (3127/500:ℝ) ((43/80)*(t+1*k))+9*hi/12800 ≤ F)
    (hM : 2*E*F*((135336/1000000)*(367880/1000000)) ≤ M)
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
  have hs := middle_scale_offset_three k hk t lo hlevel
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
    _ ≤ (2*E*F)*C*((135336/1000000)*(367880/1000000)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ M*C := by nlinarith only [mul_le_mul_of_nonneg_right hM hC0]
end
end Section4Integration.HighRange05
