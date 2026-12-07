import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange04.Cell2018
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2018 : Cell := ⟨1164800, 1177600, 241696297, 211302341, 1, 1⟩

theorem original_cell_index : paperCells[2018]? = some originalCell2018 := by decide +kernel

theorem original_cell_mem : originalCell2018 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2018 =
    ⟨2, 1, 12, 125, 33, 100, 218, 750, 1, false, false, [⟨49, 100, 1114, 371⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2018 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2018 = Real.exp 436 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2018 = Real.exp 1500 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2018 N) :
    (4550:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 4600 := by
  change (1164800:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 1177600 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange04.Cell2018
