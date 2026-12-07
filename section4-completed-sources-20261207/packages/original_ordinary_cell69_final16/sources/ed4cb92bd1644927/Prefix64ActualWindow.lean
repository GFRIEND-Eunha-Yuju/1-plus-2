import Ordinary69.Prefix64Level3_000
import Ordinary69.Prefix64Window
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open scoped BigOperators Classical
noncomputable section
namespace Ordinary69.Prefix64ActualWindow

theorem actual_prefix_upper {N : ℕ}
    (hlo : 233/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    (∑ p ∈ Ordinary69.PrimePsi.primeWindow (11/2) 17,
      Ordinary69.HybridSource.summand N p) ≤ (1206876146853145784069169354572865237500443364228207286391692462546862386438067/1910106766935150000000000000000000000000000000000000000000000000000000000000000:ℝ) := by
  apply Ordinary69.Prefix64Level3_000.finite_source_sum
    (Ordinary69.PrimePsi.primeWindow (11/2) 17)
    (fun _ hp => Ordinary69.Prefix64Window.window_source_subset hp) hlo hhi
  intro p hp
  exact Ordinary69.Prefix64Window.window_integer_range hp

end Ordinary69.Prefix64ActualWindow
end
