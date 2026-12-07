import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell1998
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell1998 : Cell := ⟨911360, 921600, 239692438, 212165142, 1, 1⟩

theorem original_cell_index : paperCells[1998]? = some originalCell1998 := by decide +kernel

theorem original_cell_mem : originalCell1998 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell1998 =
    ⟨2, 1, 12, 125, 33, 100, 170, 587, 1, false, false, [⟨49, 100, 872, 290⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell1998 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell1998 = Real.exp 340 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell1998 = Real.exp 1174 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell1998 N) :
    (3560:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3600 := by
  change (911360:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 921600 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell1998
