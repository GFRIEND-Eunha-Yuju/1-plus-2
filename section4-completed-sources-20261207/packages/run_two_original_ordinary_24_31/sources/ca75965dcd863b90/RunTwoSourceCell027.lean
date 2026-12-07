import Section4Integration.RunTwoCell27
import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoSourceCell027
open Section4 Section4.Strategy ChenSections OrdinaryProgressions
noncomputable section

def cell027 : Cell := ⟨12224, 12288, 185944659, 168363549, 11896449, 1⟩
theorem cell027_mem : cell027 ∈ paperCells := by decide
theorem cell027_eq_paperCells_getElem : paperCells[27]? = some cell027 := by decide +kernel
def strategy027 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 73, 271, 4, true, true, [⟨73, 200, 278, 92⟩, ⟨7, 20, 267, 88⟩, ⟨29, 100, 221, 73⟩, ⟨29, 100, 221, 73⟩, ⟨29, 100, 221, 73⟩]⟩
theorem cell027_strategy : paperStrategy cell027 = strategy027 := by decide
theorem cell027_quadratic : quadraticCell cell027 = true := by decide
theorem cell027_z : paperZ cell027 = Real.exp (73/16) := by
  unfold paperZ
  rw [cell027_strategy]
  norm_num [strategy027, SourceStrategy.z, SourceStrategy.step]
theorem cell027_y : paperY cell027 = Real.exp (271/16) := by
  unfold paperY
  rw [cell027_strategy]
  norm_num [strategy027, SourceStrategy.y, SourceStrategy.step]
theorem cell027_contains_iff (N : ℕ) : InCell cell027 N ↔
    (191/4:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 48 := by
  change ((12224:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 12288) ↔ _
  constructor
  · rintro ⟨hl,hu⟩; constructor <;> linarith
  · rintro ⟨hl,hu⟩; constructor <;> linarith

/-- Original global paper cell 27: only evenness and actual cell membership. -/
theorem cell027_source_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell cell027 N) :
    (cell027.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell cell027) N (paperZ cell027) (paperY cell027) /
        normalizingMass (quadraticCell cell027) N (paperZ cell027) := by
  obtain ⟨hl,hu⟩ := (cell027_contains_iff N).mp hc
  rw [cell027_quadratic, cell027_z, cell027_y]
  change _ ≤ ordinaryPrimeSum true N RunTwoCutoffFamily.z73 (Real.exp (271/16)) /
    normalizingMass true N RunTwoCutoffFamily.z73
  rw [← RunTwoCutoffFamily.ordinary_z72_eq_z73, ← RunTwoCutoffFamily.mass_z72_eq_z73]
  convert RunTwoCell27.ordinary_lower_printed he hl (by linarith) using 1
  norm_num [cell027, valueScale, RunTwoZ72ActualAlgebra.newZ, RunTwoCutoffFamily.z72]

end
end Section4Integration.RunTwoSourceCell027
