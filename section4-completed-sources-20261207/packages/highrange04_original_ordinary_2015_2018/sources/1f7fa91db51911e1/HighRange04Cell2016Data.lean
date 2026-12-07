import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange04.Cell2016
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2016 : Cell := ⟨1139200, 1152000, 240895260, 211050809, 1, 1⟩

theorem original_cell_index : paperCells[2016]? = some originalCell2016 := by decide +kernel

theorem original_cell_mem : originalCell2016 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2016 =
    ⟨2, 1, 12, 125, 33, 100, 213, 734, 1, false, false, [⟨49, 100, 1090, 363⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2016 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2016 = Real.exp 426 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2016 = Real.exp 1468 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2016 N) :
    (4450:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 4500 := by
  change (1139200:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 1152000 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange04.Cell2016
