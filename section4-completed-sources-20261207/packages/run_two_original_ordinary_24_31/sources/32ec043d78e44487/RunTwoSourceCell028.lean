import Section4Integration.RunTwoCell28
import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace Section4Integration.RunTwoSourceCell028
open Section4 Section4.Strategy ChenSections OrdinaryProgressions
noncomputable section

def cell028 : Cell := ⟨12288, 12352, 187846556, 170760488, 11692109, 1⟩
theorem cell028_mem : cell028 ∈ paperCells := by decide
theorem cell028_eq_paperCells_getElem : paperCells[28]? = some cell028 := by decide +kernel
def strategy028 : SourceStrategy := ⟨1, 16, 12, 125, 71, 200, 73, 272, 4, true, true, [⟨73, 200, 280, 93⟩, ⟨7, 20, 268, 89⟩, ⟨29, 100, 222, 73⟩, ⟨29, 100, 222, 73⟩, ⟨29, 100, 222, 73⟩]⟩
theorem cell028_strategy : paperStrategy cell028 = strategy028 := by decide
theorem cell028_quadratic : quadraticCell cell028 = true := by decide
theorem cell028_z : paperZ cell028 = Real.exp (73/16) := by
  unfold paperZ
  rw [cell028_strategy]
  norm_num [strategy028, SourceStrategy.z, SourceStrategy.step]
theorem cell028_y : paperY cell028 = Real.exp (272/16) := by
  unfold paperY
  rw [cell028_strategy]
  norm_num [strategy028, SourceStrategy.y, SourceStrategy.step]
theorem cell028_contains_iff (N : ℕ) : InCell cell028 N ↔
    (48:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 193/4 := by
  change ((12288:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 12352) ↔ _
  constructor
  · rintro ⟨hl,hu⟩; constructor <;> linarith
  · rintro ⟨hl,hu⟩; constructor <;> linarith

/-- Original global paper cell 28: only evenness and actual cell membership. -/
theorem cell028_source_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell cell028 N) :
    (cell028.ordinary:ℝ)/valueScale ≤
      ordinaryPrimeSum (quadraticCell cell028) N (paperZ cell028) (paperY cell028) /
        normalizingMass (quadraticCell cell028) N (paperZ cell028) := by
  obtain ⟨hl,hu⟩ := (cell028_contains_iff N).mp hc
  rw [cell028_quadratic, cell028_z, cell028_y]
  change _ ≤ ordinaryPrimeSum true N RunTwoCutoffFamily.z73 (Real.exp (272/16)) /
    normalizingMass true N RunTwoCutoffFamily.z73
  rw [← RunTwoCutoffFamily.ordinary_z72_eq_z73, ← RunTwoCutoffFamily.mass_z72_eq_z73]
  convert RunTwoCell28.ordinary_lower_printed he hl (by linarith) using 1
  norm_num [cell028, valueScale, RunTwoZ72ActualAlgebra.newZ, RunTwoCutoffFamily.z72]

end
end Section4Integration.RunTwoSourceCell028
