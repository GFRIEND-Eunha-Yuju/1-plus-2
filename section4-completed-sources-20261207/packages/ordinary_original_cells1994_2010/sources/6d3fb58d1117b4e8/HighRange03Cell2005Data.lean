import Section4.StrategyResults

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange03.Cell2005
open Section4 Section4.Strategy

/-- The unchanged original cell, with its four printed integer targets. -/
def originalCell2005 : Cell := ⟨998400, 1011200, 240399302, 214499289, 1, 1⟩

theorem original_cell_index : paperCells[2005]? = some originalCell2005 := by decide +kernel

theorem original_cell_mem : originalCell2005 ∈ paperCells := by decide +kernel

theorem original_cell_strategy : paperStrategy originalCell2005 =
    ⟨2, 1, 12, 125, 33, 100, 187, 643, 1, false, false, [⟨49, 100, 955, 318⟩]⟩ := by
  decide +kernel

theorem original_cell_linear : quadraticCell originalCell2005 = false := by decide +kernel

theorem original_cell_z : paperZ originalCell2005 = Real.exp 374 := by
  unfold paperZ
  rw [original_cell_strategy]
  norm_num [SourceStrategy.z, SourceStrategy.step]

theorem original_cell_y : paperY originalCell2005 = Real.exp 1286 := by
  unfold paperY
  rw [original_cell_strategy]
  norm_num [SourceStrategy.y, SourceStrategy.step]

theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell2005 N) :
    (3900:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 3950 := by
  change (998400:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 1011200 at h
  constructor <;> linarith [h.1,h.2]

end Section4Integration.HighRange03.Cell2005
