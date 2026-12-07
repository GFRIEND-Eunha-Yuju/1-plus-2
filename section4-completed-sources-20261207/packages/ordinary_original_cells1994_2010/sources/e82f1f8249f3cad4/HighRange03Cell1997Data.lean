import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell1997
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell1997 : Cell := ⟨901120, 911360, 240328828, 213167043, 1, 1⟩

theorem original_cell_index : paperCells[1997]? = some originalCell1997 := by decide +kernel

theorem original_cell_mem : originalCell1997 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell1997 =
    ⟨2, 1, 12, 125, 33, 100, 168, 580, 1, false, false, [⟨49, 100, 862, 287⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell1997 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell1997 = Real.exp 336 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell1997 = Real.exp 1160 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell1997 N) :
    (3520:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3560 := by
  change (901120:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 911360 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell1997
