import Section4Integration.RunTwoCell24
import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoSourceCell024
open Section4 Section4.Strategy ChenSections OrdinaryProgressions
noncomputable section

def cell024 : Cell := ⟨12032, 12096, 188877140, 167991653, 14530439, 1⟩
theorem cell024_mem : cell024 ∈ paperCells := by decide
theorem cell024_eq_paperCells_getElem : paperCells[24]? = some cell024 := by decide +kernel
def strategy024 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 72, 266, 4, true, true, [⟨73, 200, 274, 91⟩, ⟨7, 20, 263, 87⟩, ⟨29, 100, 218, 72⟩, ⟨29, 100, 218, 72⟩, ⟨29, 100, 218, 72⟩]⟩
theorem cell024_strategy : paperStrategy cell024 = strategy024 := by decide
theorem cell024_quadratic : quadraticCell cell024 = true := by decide
theorem cell024_z : paperZ cell024 = Real.exp (72/16) := by
  unfold paperZ
  rw [cell024_strategy]
  norm_num [strategy024, SourceStrategy.z, SourceStrategy.step]
theorem cell024_y : paperY cell024 = Real.exp (266/16) := by
  unfold paperY
  rw [cell024_strategy]
  norm_num [strategy024, SourceStrategy.y, SourceStrategy.step]
theorem cell024_contains_iff (N : ℕ) : InCell cell024 N ↔
    (47:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 189/4 := by
  change ((12032:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 12096) ↔ _
  constructor
  · rintro ⟨hl,hu⟩; constructor <;> linarith
  · rintro ⟨hl,hu⟩; constructor <;> linarith

/-- Original global paper cell 24: only evenness and actual cell membership. -/
theorem cell024_source_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell cell024 N) :
    (cell024.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell cell024) N (paperZ cell024) (paperY cell024) /
        normalizingMass (quadraticCell cell024) N (paperZ cell024) := by
  obtain ⟨hl,hu⟩ := (cell024_contains_iff N).mp hc
  rw [cell024_quadratic, cell024_z, cell024_y]
  convert RunTwoCell24.ordinary_lower_printed he hl (by linarith) using 1
  norm_num [cell024, valueScale, RunTwoZ72ActualAlgebra.newZ, RunTwoCutoffFamily.z72]

end
end Section4Integration.RunTwoSourceCell024
