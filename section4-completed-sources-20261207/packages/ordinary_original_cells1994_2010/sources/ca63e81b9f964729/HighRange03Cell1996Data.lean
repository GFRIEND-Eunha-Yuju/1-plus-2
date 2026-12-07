import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell1996
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell1996 : Cell := ⟨890880, 901120, 239027639, 212342857, 1, 1⟩

theorem original_cell_index : paperCells[1996]? = some originalCell1996 := by decide +kernel

theorem original_cell_mem : originalCell1996 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell1996 =
    ⟨2, 1, 12, 125, 33, 100, 167, 574, 1, false, false, [⟨49, 100, 852, 283⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell1996 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell1996 = Real.exp 334 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell1996 = Real.exp 1148 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell1996 N) :
    (3480:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3520 := by
  change (890880:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 901120 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell1996
