import Section4Integration.RunTwoCell26
import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoSourceCell026
open Section4 Section4.Strategy ChenSections OrdinaryProgressions
noncomputable section

def cell026 : Cell := ⟨12160, 12224, 188419861, 169803591, 13211117, 1⟩
theorem cell026_mem : cell026 ∈ paperCells := by decide
theorem cell026_eq_paperCells_getElem : paperCells[26]? = some cell026 := by decide +kernel
def strategy026 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 72, 269, 4, true, true, [⟨73, 200, 277, 92⟩, ⟨7, 20, 266, 88⟩, ⟨29, 100, 220, 73⟩, ⟨29, 100, 220, 73⟩, ⟨29, 100, 220, 73⟩]⟩
theorem cell026_strategy : paperStrategy cell026 = strategy026 := by decide
theorem cell026_quadratic : quadraticCell cell026 = true := by decide
theorem cell026_z : paperZ cell026 = Real.exp (72/16) := by
  unfold paperZ
  rw [cell026_strategy]
  norm_num [strategy026, SourceStrategy.z, SourceStrategy.step]
theorem cell026_y : paperY cell026 = Real.exp (269/16) := by
  unfold paperY
  rw [cell026_strategy]
  norm_num [strategy026, SourceStrategy.y, SourceStrategy.step]
theorem cell026_contains_iff (N : ℕ) : InCell cell026 N ↔
    (95/2:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 191/4 := by
  change ((12160:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 12224) ↔ _
  constructor
  · rintro ⟨hl,hu⟩; constructor <;> linarith
  · rintro ⟨hl,hu⟩; constructor <;> linarith

/-- Original global paper cell 26: only evenness and actual cell membership. -/
theorem cell026_source_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell cell026 N) :
    (cell026.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell cell026) N (paperZ cell026) (paperY cell026) /
        normalizingMass (quadraticCell cell026) N (paperZ cell026) := by
  obtain ⟨hl,hu⟩ := (cell026_contains_iff N).mp hc
  rw [cell026_quadratic, cell026_z, cell026_y]
  convert RunTwoCell26.ordinary_lower_printed he hl (by linarith) using 1
  norm_num [cell026, valueScale, RunTwoZ72ActualAlgebra.newZ, RunTwoCutoffFamily.z72]

end
end Section4Integration.RunTwoSourceCell026
