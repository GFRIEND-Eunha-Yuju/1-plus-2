import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange04.Cell2015
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2015 : Cell := ⟨1126400, 1139200, 240464272, 210875341, 1, 1⟩

theorem original_cell_index : paperCells[2015]? = some originalCell2015 := by decide +kernel

theorem original_cell_mem : originalCell2015 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2015 =
    ⟨2, 1, 12, 125, 33, 100, 211, 726, 1, false, false, [⟨49, 100, 1078, 359⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2015 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2015 = Real.exp 422 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2015 = Real.exp 1452 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2015 N) :
    (4400:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 4450 := by
  change (1126400:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 1139200 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange04.Cell2015
