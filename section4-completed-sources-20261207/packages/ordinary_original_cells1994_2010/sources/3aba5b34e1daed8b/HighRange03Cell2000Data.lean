import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2000
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2000 : Cell := ⟨934400, 947200, 239484085, 215728503, 1, 1⟩

theorem original_cell_index : paperCells[2000]? = some originalCell2000 := by decide +kernel

theorem original_cell_mem : originalCell2000 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2000 =
    ⟨2, 1, 12, 125, 33, 100, 175, 602, 1, false, false, [⟨49, 100, 894, 297⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2000 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2000 = Real.exp 350 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2000 = Real.exp 1204 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2000 N) :
    (3650:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3700 := by
  change (934400:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 947200 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2000
