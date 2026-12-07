import Section4.OrdinarySecondCell
import Section4.StrategyResults

/-! The second exact source paper cell and its proved ordinary lower field.
This preserves all six printed fields and the original selected cutoffs.
The underlying lower certificate uses the legal alternative selector K=336;
no equality with the source's selected K=338 is claimed. No triples bound is asserted. -/
namespace Section4Integration.SecondCellOrdinarySource
open Section4 Section4.Strategy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def secondCell : Cell := ⟨11040, 11072, 190774417, 173496094, 8506194, 1⟩

theorem secondCell_mem : secondCell ∈ paperCells := by decide

theorem secondCell_eq_run001_getElem : paperCellsRun001[1]? = some secondCell := by decide

def secondStrategy : SourceStrategy :=
  ⟨1, 16, 12, 125, 71, 200, 66, 244, 4, true, true,
    [⟨3, 10, 207, 68⟩, ⟨3, 10, 207, 68⟩,
     ⟨29, 100, 200, 66⟩, ⟨29, 100, 200, 66⟩, ⟨29, 100, 200, 66⟩]⟩

theorem secondCell_strategy : paperStrategy secondCell = secondStrategy := by decide

theorem secondCell_quadratic : quadraticCell secondCell = true := by decide

theorem secondCell_z : paperZ secondCell = Real.exp (33/8) := by
  unfold paperZ
  rw [secondCell_strategy]
  norm_num [secondStrategy, SourceStrategy.z, SourceStrategy.step]

theorem secondCell_y : paperY secondCell = Real.exp (61/4) := by
  unfold paperY
  rw [secondCell_strategy]
  norm_num [secondStrategy, SourceStrategy.y, SourceStrategy.step]

theorem secondCell_contains_iff (N : ℕ) :
    InCell secondCell N ↔ 345/8 ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 173/4 := by
  change ((11040:ℝ) ≤ 256 * Real.log (N:ℝ) ∧
    256 * Real.log (N:ℝ) ≤ 11072) ↔ _
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

/-- The original lower field on this whole closed cell, with no numeric premise. -/
theorem secondCell_source_ordinary_lower (N : ℕ) (he : Even N)
    (hc : InCell secondCell N) :
    (secondCell.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell secondCell) N (paperZ secondCell) (paperY secondCell) /
        normalizingMass (quadraticCell secondCell) N (paperZ secondCell) := by
  obtain ⟨hlo, hhi⟩ := (secondCell_contains_iff N).mp hc
  rw [secondCell_quadratic, secondCell_z, secondCell_y]
  convert Section4.OrdinarySecondCell.secondCell_ordinary_lower_printed he hlo hhi
    using 1 <;> norm_num [secondCell, valueScale]

end
end Section4Integration.SecondCellOrdinarySource
