import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell1995
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell1995 : Cell := ⟨880640, 890880, 239678492, 213374452, 1, 1⟩

theorem original_cell_index : paperCells[1995]? = some originalCell1995 := by decide +kernel

theorem original_cell_mem : originalCell1995 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell1995 =
    ⟨2, 1, 12, 125, 33, 100, 165, 567, 1, false, false, [⟨49, 100, 842, 280⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell1995 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell1995 = Real.exp 330 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell1995 = Real.exp 1134 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell1995 N) :
    (3440:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3480 := by
  change (880640:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 890880 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell1995
