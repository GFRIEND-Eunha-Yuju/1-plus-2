import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2001
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2001 : Cell := ⟨947200, 960000, 240098012, 215873356, 1, 1⟩

theorem original_cell_index : paperCells[2001]? = some originalCell2001 := by decide +kernel

theorem original_cell_mem : originalCell2001 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2001 =
    ⟨2, 1, 12, 125, 33, 100, 177, 610, 1, false, false, [⟨49, 100, 906, 301⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2001 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2001 = Real.exp 354 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2001 = Real.exp 1220 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2001 N) :
    (3700:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3750 := by
  change (947200:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 960000 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2001
