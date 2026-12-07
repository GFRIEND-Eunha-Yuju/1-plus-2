import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2010
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2010 : Cell := ⟨1062400, 1075200, 241142270, 213386728, 1, 1⟩

theorem original_cell_index : paperCells[2010]? = some originalCell2010 := by decide +kernel

theorem original_cell_mem : originalCell2010 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2010 =
    ⟨2, 1, 12, 125, 33, 100, 199, 684, 1, false, false, [⟨49, 100, 1016, 338⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2010 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2010 = Real.exp 398 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2010 = Real.exp 1368 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2010 N) :
    (4150:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 4200 := by
  change (1062400:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 1075200 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2010
