import Section4Integration.RunTwoCell25
import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoSourceCell025
open Section4 Section4.Strategy ChenSections OrdinaryProgressions
noncomputable section

def cell025 : Cell := ⟨12096, 12160, 186412457, 167656621, 13138812, 1⟩
theorem cell025_mem : cell025 ∈ paperCells := by decide
theorem cell025_eq_paperCells_getElem : paperCells[25]? = some cell025 := by decide +kernel
def strategy025 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 72, 268, 4, true, true, [⟨73, 200, 275, 91⟩, ⟨7, 20, 264, 87⟩, ⟨29, 100, 219, 72⟩, ⟨29, 100, 219, 72⟩, ⟨29, 100, 219, 72⟩]⟩
theorem cell025_strategy : paperStrategy cell025 = strategy025 := by decide
theorem cell025_quadratic : quadraticCell cell025 = true := by decide
theorem cell025_z : paperZ cell025 = Real.exp (72/16) := by
  unfold paperZ
  rw [cell025_strategy]
  norm_num [strategy025, SourceStrategy.z, SourceStrategy.step]
theorem cell025_y : paperY cell025 = Real.exp (268/16) := by
  unfold paperY
  rw [cell025_strategy]
  norm_num [strategy025, SourceStrategy.y, SourceStrategy.step]
theorem cell025_contains_iff (N : ℕ) : InCell cell025 N ↔
    (189/4:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 95/2 := by
  change ((12096:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 12160) ↔ _
  constructor
  · rintro ⟨hl,hu⟩; constructor <;> linarith
  · rintro ⟨hl,hu⟩; constructor <;> linarith

/-- Original global paper cell 25: only evenness and actual cell membership. -/
theorem cell025_source_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell cell025 N) :
    (cell025.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell cell025) N (paperZ cell025) (paperY cell025) /
        normalizingMass (quadraticCell cell025) N (paperZ cell025) := by
  obtain ⟨hl,hu⟩ := (cell025_contains_iff N).mp hc
  rw [cell025_quadratic, cell025_z, cell025_y]
  convert RunTwoCell25.ordinary_lower_printed he hl (by linarith) using 1
  norm_num [cell025, valueScale, RunTwoZ72ActualAlgebra.newZ, RunTwoCutoffFamily.z72]

end
end Section4Integration.RunTwoSourceCell025
