import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell1994
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell1994 : Cell := ⟨870400, 880640, 238501737, 212409798, 1, 1⟩

theorem original_cell_index : paperCells[1994]? = some originalCell1994 := by decide +kernel

theorem original_cell_mem : originalCell1994 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell1994 =
    ⟨2, 1, 12, 125, 33, 100, 163, 561, 1, false, false, [⟨49, 100, 833, 277⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell1994 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell1994 = Real.exp 326 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell1994 = Real.exp 1122 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell1994 N) :
    (3400:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3440 := by
  change (870400:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 880640 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell1994
