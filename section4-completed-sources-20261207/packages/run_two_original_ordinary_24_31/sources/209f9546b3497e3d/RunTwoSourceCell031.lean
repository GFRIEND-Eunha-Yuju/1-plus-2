import Section4Integration.RunTwoCell31
import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoSourceCell031
open Section4 Section4.Strategy ChenSections OrdinaryProgressions
noncomputable section

def cell031 : Cell := ⟨12480, 12544, 188128629, 171879428, 10545691, 1⟩
theorem cell031_mem : cell031 ∈ paperCells := by decide
theorem cell031_eq_paperCells_getElem : paperCells[31]? = some cell031 := by decide +kernel
def strategy031 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 74, 276, 4, true, true, [⟨73, 200, 284, 94⟩, ⟨7, 20, 273, 90⟩, ⟨29, 100, 226, 75⟩, ⟨29, 100, 226, 75⟩, ⟨29, 100, 226, 75⟩]⟩
theorem cell031_strategy : paperStrategy cell031 = strategy031 := by decide
theorem cell031_quadratic : quadraticCell cell031 = true := by decide
theorem cell031_z : paperZ cell031 = Real.exp (74/16) := by
  unfold paperZ
  rw [cell031_strategy]
  norm_num [strategy031, SourceStrategy.z, SourceStrategy.step]
theorem cell031_y : paperY cell031 = Real.exp (276/16) := by
  unfold paperY
  rw [cell031_strategy]
  norm_num [strategy031, SourceStrategy.y, SourceStrategy.step]
theorem cell031_contains_iff (N : ℕ) : InCell cell031 N ↔
    (195/4:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 49 := by
  change ((12480:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 12544) ↔ _
  constructor
  · rintro ⟨hl,hu⟩; constructor <;> linarith
  · rintro ⟨hl,hu⟩; constructor <;> linarith

/-- Original global paper cell 31: only evenness and actual cell membership. -/
theorem cell031_source_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell cell031 N) :
    (cell031.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell cell031) N (paperZ cell031) (paperY cell031) /
        normalizingMass (quadraticCell cell031) N (paperZ cell031) := by
  obtain ⟨hl,hu⟩ := (cell031_contains_iff N).mp hc
  rw [cell031_quadratic, cell031_z, cell031_y]
  convert RunTwoCell31.ordinary_lower_printed he hl (by linarith) using 1
  norm_num [cell031, valueScale, RunTwoZ74ActualAlgebra.newZ, RunTwoCutoffFamily.z74]

end
end Section4Integration.RunTwoSourceCell031
