import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2003
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2003 : Cell := ⟨972800, 985600, 239431504, 214281180, 1, 1⟩

theorem original_cell_index : paperCells[2003]? = some originalCell2003 := by decide +kernel

theorem original_cell_mem : originalCell2003 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2003 =
    ⟨2, 1, 12, 125, 33, 100, 182, 627, 1, false, false, [⟨49, 100, 931, 310⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2003 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2003 = Real.exp 364 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2003 = Real.exp 1254 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2003 N) :
    (3800:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3850 := by
  change (972800:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 985600 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2003
