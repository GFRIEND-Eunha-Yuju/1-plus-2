import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange05.Cell1993
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell1993 : Cell := ⟨860160, 870400, 239161916, 213464281, 1, 1⟩

theorem original_cell_index : paperCells[1993]? = some originalCell1993 := by decide +kernel

theorem original_cell_mem : originalCell1993 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell1993 =
    ⟨2, 1, 12, 125, 33, 100, 161, 554, 1, false, false, [⟨49, 100, 823, 274⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell1993 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell1993 = Real.exp 322 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell1993 = Real.exp 1108 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell1993 N) :
    (3360:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3400 := by
  change (860160:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 870400 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange05.Cell1993
