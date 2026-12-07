import Section4Integration.RunTwoCell29
import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoSourceCell029
open Section4 Section4.Strategy ChenSections OrdinaryProgressions
noncomputable section

def cell029 : Cell := ⟨12352, 12416, 184306103, 166753841, 10930765, 1⟩
theorem cell029_mem : cell029 ∈ paperCells := by decide
theorem cell029_eq_paperCells_getElem : paperCells[29]? = some cell029 := by decide +kernel
def strategy029 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 74, 274, 4, true, true, [⟨73, 200, 281, 93⟩, ⟨7, 20, 270, 89⟩, ⟨29, 100, 223, 74⟩, ⟨29, 100, 223, 74⟩, ⟨29, 100, 223, 74⟩]⟩
theorem cell029_strategy : paperStrategy cell029 = strategy029 := by decide
theorem cell029_quadratic : quadraticCell cell029 = true := by decide
theorem cell029_z : paperZ cell029 = Real.exp (74/16) := by
  unfold paperZ
  rw [cell029_strategy]
  norm_num [strategy029, SourceStrategy.z, SourceStrategy.step]
theorem cell029_y : paperY cell029 = Real.exp (274/16) := by
  unfold paperY
  rw [cell029_strategy]
  norm_num [strategy029, SourceStrategy.y, SourceStrategy.step]
theorem cell029_contains_iff (N : ℕ) : InCell cell029 N ↔
    (193/4:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 97/2 := by
  change ((12352:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 12416) ↔ _
  constructor
  · rintro ⟨hl,hu⟩; constructor <;> linarith
  · rintro ⟨hl,hu⟩; constructor <;> linarith

/-- Original global paper cell 29: only evenness and actual cell membership. -/
theorem cell029_source_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell cell029 N) :
    (cell029.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell cell029) N (paperZ cell029) (paperY cell029) /
        normalizingMass (quadraticCell cell029) N (paperZ cell029) := by
  obtain ⟨hl,hu⟩ := (cell029_contains_iff N).mp hc
  rw [cell029_quadratic, cell029_z, cell029_y]
  convert RunTwoCell29.ordinary_lower_printed he hl (by linarith) using 1
  norm_num [cell029, valueScale, RunTwoZ74ActualAlgebra.newZ, RunTwoCutoffFamily.z74]

end
end Section4Integration.RunTwoSourceCell029
