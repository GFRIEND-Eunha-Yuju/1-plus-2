import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2004
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2004 : Cell := ⟨985600, 998400, 239955104, 214438684, 1, 1⟩

theorem original_cell_index : paperCells[2004]? = some originalCell2004 := by decide +kernel

theorem original_cell_mem : originalCell2004 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2004 =
    ⟨2, 1, 12, 125, 33, 100, 184, 635, 1, false, false, [⟨49, 100, 943, 314⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2004 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2004 = Real.exp 368 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2004 = Real.exp 1270 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2004 N) :
    (3850:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3900 := by
  change (985600:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 998400 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2004
