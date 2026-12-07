import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2006
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2006 : Cell := ⟨1011200, 1024000, 240895355, 214650635, 1, 1⟩

theorem original_cell_index : paperCells[2006]? = some originalCell2006 := by decide +kernel

theorem original_cell_mem : originalCell2006 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2006 =
    ⟨2, 1, 12, 125, 33, 100, 189, 651, 1, false, false, [⟨49, 100, 967, 322⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2006 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2006 = Real.exp 378 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2006 = Real.exp 1302 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2006 N) :
    (3950:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 4000 := by
  change (1011200:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 1024000 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2006
