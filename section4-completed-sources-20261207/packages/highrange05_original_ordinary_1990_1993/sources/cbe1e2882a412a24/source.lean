import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange05.Cell1990
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell1990 : Cell := ⟨829440, 839680, 239307252, 214913221, 1, 1⟩

theorem original_cell_index : paperCells[1990]? = some originalCell1990 := by decide +kernel

theorem original_cell_mem : originalCell1990 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell1990 =
    ⟨2, 1, 12, 125, 33, 100, 155, 534, 1, false, false, [⟨49, 100, 793, 264⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell1990 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell1990 = Real.exp 310 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell1990 = Real.exp 1068 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell1990 N) :
    (3240:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3280 := by
  change (829440:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 839680 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange05.Cell1990
