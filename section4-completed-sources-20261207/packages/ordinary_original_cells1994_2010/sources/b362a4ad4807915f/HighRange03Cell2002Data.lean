import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2002
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2002 : Cell := ⟨960000, 972800, 240482680, 215919056, 1, 1⟩

theorem original_cell_index : paperCells[2002]? = some originalCell2002 := by decide +kernel

theorem original_cell_mem : originalCell2002 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2002 =
    ⟨2, 1, 12, 125, 33, 100, 180, 618, 1, false, false, [⟨49, 100, 918, 305⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2002 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2002 = Real.exp 360 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2002 = Real.exp 1236 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2002 N) :
    (3750:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3800 := by
  change (960000:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 972800 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2002
