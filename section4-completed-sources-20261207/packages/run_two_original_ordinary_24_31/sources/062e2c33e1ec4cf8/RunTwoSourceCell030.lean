import Section4Integration.RunTwoCell30
import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoSourceCell030
open Section4 Section4.Strategy ChenSections OrdinaryProgressions
noncomputable section

def cell030 : Cell := ⟨12416, 12480, 186246712, 168792748, 11060604, 1⟩
theorem cell030_mem : cell030 ∈ paperCells := by decide
theorem cell030_eq_paperCells_getElem : paperCells[30]? = some cell030 := by decide +kernel
def strategy030 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 74, 275, 4, true, true, [⟨73, 200, 283, 94⟩, ⟨7, 20, 271, 90⟩, ⟨29, 100, 225, 74⟩, ⟨29, 100, 225, 74⟩, ⟨29, 100, 225, 74⟩]⟩
theorem cell030_strategy : paperStrategy cell030 = strategy030 := by decide
theorem cell030_quadratic : quadraticCell cell030 = true := by decide
theorem cell030_z : paperZ cell030 = Real.exp (74/16) := by
  unfold paperZ
  rw [cell030_strategy]
  norm_num [strategy030, SourceStrategy.z, SourceStrategy.step]
theorem cell030_y : paperY cell030 = Real.exp (275/16) := by
  unfold paperY
  rw [cell030_strategy]
  norm_num [strategy030, SourceStrategy.y, SourceStrategy.step]
theorem cell030_contains_iff (N : ℕ) : InCell cell030 N ↔
    (97/2:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 195/4 := by
  change ((12416:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 12480) ↔ _
  constructor
  · rintro ⟨hl,hu⟩; constructor <;> linarith
  · rintro ⟨hl,hu⟩; constructor <;> linarith

/-- Original global paper cell 30: only evenness and actual cell membership. -/
theorem cell030_source_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell cell030 N) :
    (cell030.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell cell030) N (paperZ cell030) (paperY cell030) /
        normalizingMass (quadraticCell cell030) N (paperZ cell030) := by
  obtain ⟨hl,hu⟩ := (cell030_contains_iff N).mp hc
  rw [cell030_quadratic, cell030_z, cell030_y]
  convert RunTwoCell30.ordinary_lower_printed he hl (by linarith) using 1
  norm_num [cell030, valueScale, RunTwoZ74ActualAlgebra.newZ, RunTwoCutoffFamily.z74]

end
end Section4Integration.RunTwoSourceCell030
