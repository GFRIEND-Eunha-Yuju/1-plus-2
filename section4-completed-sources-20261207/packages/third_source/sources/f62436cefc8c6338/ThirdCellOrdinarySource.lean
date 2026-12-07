import Section4.RunOneCell002
import Section4.StrategyResults

/-! The third exact source paper cell and its proved ordinary lower field.
All six source fields and original cutoffs are preserved. The lower certificate
uses a legal alternative selector; no equality of selectors is claimed.
No triple upper bound is asserted. -/
namespace Section4Integration.ThirdCellOrdinarySource
open Section4 Section4.Strategy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def thirdCell : Cell := ⟨11072, 11104, 189490493, 172678250, 7968326, 1⟩

theorem thirdCell_mem : thirdCell ∈ paperCells := by decide

theorem thirdCell_eq_run001_getElem : paperCellsRun001[2]? = some thirdCell := by decide

def thirdStrategy : SourceStrategy :=
  ⟨1, 16, 12, 125, 71, 200, 66, 245, 4, true, true,
    [⟨3, 10, 207, 68⟩, ⟨3, 10, 207, 68⟩,
     ⟨29, 100, 200, 66⟩, ⟨29, 100, 200, 66⟩, ⟨29, 100, 200, 66⟩]⟩

theorem thirdCell_strategy : paperStrategy thirdCell = thirdStrategy := by decide

theorem thirdCell_quadratic : quadraticCell thirdCell = true := by decide

theorem thirdCell_z : paperZ thirdCell = Real.exp (33/8) := by
  unfold paperZ
  rw [thirdCell_strategy]
  norm_num [thirdStrategy, SourceStrategy.z, SourceStrategy.step]

theorem thirdCell_y : paperY thirdCell = Real.exp (245/16) := by
  unfold paperY
  rw [thirdCell_strategy]
  norm_num [thirdStrategy, SourceStrategy.y, SourceStrategy.step]

theorem thirdCell_contains_iff (N : ℕ) :
    InCell thirdCell N ↔ 173/4 ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 347/8 := by
  change ((11072:ℝ) ≤ 256 * Real.log (N:ℝ) ∧
    256 * Real.log (N:ℝ) ≤ 11104) ↔ _
  constructor
  · rintro ⟨hl, hu⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

/-- The original lower field on this whole closed cell, with no numeric premise. -/
theorem thirdCell_source_ordinary_lower (N : ℕ) (he : Even N)
    (hc : InCell thirdCell N) :
    (thirdCell.ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell thirdCell) N (paperZ thirdCell) (paperY thirdCell) /
        normalizingMass (quadraticCell thirdCell) N (paperZ thirdCell) := by
  obtain ⟨hlo, hhi⟩ := (thirdCell_contains_iff N).mp hc
  rw [thirdCell_quadratic, thirdCell_z, thirdCell_y]
  convert Section4.RunOneCell002.ordinary_lower_printed he hlo hhi
    using 1 <;> norm_num [thirdCell, valueScale]

end
end Section4Integration.ThirdCellOrdinarySource
