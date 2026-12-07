import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2008
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2008 : Cell := ⟨1036800, 1049600, 240252846, 213155470, 1, 1⟩

theorem original_cell_index : paperCells[2008]? = some originalCell2008 := by decide +kernel

theorem original_cell_mem : originalCell2008 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2008 =
    ⟨2, 1, 12, 125, 33, 100, 194, 668, 1, false, false, [⟨49, 100, 992, 330⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2008 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2008 = Real.exp 388 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2008 = Real.exp 1336 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2008 N) :
    (4050:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 4100 := by
  change (1036800:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 1049600 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2008
