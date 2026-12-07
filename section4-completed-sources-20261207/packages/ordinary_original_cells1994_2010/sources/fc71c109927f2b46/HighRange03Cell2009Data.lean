import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2009
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2009 : Cell := ⟨1049600, 1062400, 240803980, 213317480, 1, 1⟩

theorem original_cell_index : paperCells[2009]? = some originalCell2009 := by decide +kernel

theorem original_cell_mem : originalCell2009 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2009 =
    ⟨2, 1, 12, 125, 33, 100, 196, 676, 1, false, false, [⟨49, 100, 1004, 334⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2009 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2009 = Real.exp 392 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2009 = Real.exp 1352 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2009 N) :
    (4100:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 4150 := by
  change (1049600:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 1062400 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2009
