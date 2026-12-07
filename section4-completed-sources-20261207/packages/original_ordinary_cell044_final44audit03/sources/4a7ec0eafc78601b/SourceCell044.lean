import Ordinary4468.Cell44
import Ordinary4468.Contracts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace Section4Integration.Ordinary4468
open Section4 Section4.Strategy ChenSections OrdinaryProgressions
noncomputable section
/-- Original index 44. No freely assumed numerical error budget. -/
theorem cell044_source_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell cell044 N) :
    (cell044.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell cell044) N (paperZ cell044) (paperY cell044) /
        normalizingMass (quadraticCell cell044) N (paperZ cell044) := by
  obtain ⟨hl,hu⟩ := (cell044_range N).mp hc
  rw [cell044_quadratic,cell044_z,cell044_y,cell044_budget]
  convert Cell44.ordinary_lower_printed he hl hu using 1 <;>
    norm_num [RunThree4043Cutoff78.z78]
end
end Section4Integration.Ordinary4468
