import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2007
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2007 : Cell := ⟨1024000, 1036800, 239757542, 212990726, 1, 1⟩

theorem original_cell_index : paperCells[2007]? = some originalCell2007 := by decide +kernel

theorem original_cell_mem : originalCell2007 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2007 =
    ⟨2, 1, 12, 125, 33, 100, 192, 660, 1, false, false, [⟨49, 100, 980, 326⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2007 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2007 = Real.exp 384 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2007 = Real.exp 1320 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2007 N) :
    (4000:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 4050 := by
  change (1024000:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 1036800 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2007
