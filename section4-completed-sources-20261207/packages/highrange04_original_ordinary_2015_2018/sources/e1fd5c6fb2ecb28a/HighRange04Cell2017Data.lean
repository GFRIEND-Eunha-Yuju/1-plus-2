import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange04.Cell2017
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2017 : Cell := ⟨1152000, 1164800, 241283828, 211136458, 1, 1⟩

theorem original_cell_index : paperCells[2017]? = some originalCell2017 := by decide +kernel

theorem original_cell_mem : originalCell2017 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2017 =
    ⟨2, 1, 12, 125, 33, 100, 216, 742, 1, false, false, [⟨49, 100, 1102, 367⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2017 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2017 = Real.exp 432 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2017 = Real.exp 1484 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2017 N) :
    (4500:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 4550 := by
  change (1152000:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 1164800 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange04.Cell2017
