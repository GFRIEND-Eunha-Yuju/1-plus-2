import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next824Sqrt61
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Original-cell824 lower endpoint; no numerical premise. -/
theorem sqrt_lower {N : ℕ} (hlo : (1311:ℝ)/16 ≤ Real.log (N:ℝ)) :
    (620120656280000000:ℝ) ≤ Real.sqrt (N:ℝ) := by
  exact PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers
    N 34 62 1 (1311/16) 620120656280000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end Section4.Next824Sqrt61
