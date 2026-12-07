import Section4.StrategyResults
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange10.Cell1974
open Section4 Section4.Strategy
/-- All six original fields, unchanged. -/
def originalCell1974 : Cell := ⟨678400, 687360, 236807835, 220686187, 1, 1⟩
theorem original_cell_index : paperCells[1974]? = some originalCell1974 := by decide +kernel
theorem original_cell_mem : originalCell1974 ∈ paperCells := by decide +kernel
theorem original_cell_strategy : paperStrategy originalCell1974 =
   ⟨2, 1, 12, 125, 33, 100, 127, 437, 1, false, false, [⟨241, 500, 638, 212⟩]⟩ := by decide +kernel
theorem original_cell_linear : quadraticCell originalCell1974 = false := by decide +kernel
theorem original_cell_z : paperZ originalCell1974 = Real.exp 254 := by
 unfold paperZ
 rw [original_cell_strategy]
 norm_num [SourceStrategy.z, SourceStrategy.step]
theorem original_cell_y : paperY originalCell1974 = Real.exp 874 := by
 unfold paperY
 rw [original_cell_strategy]
 norm_num [SourceStrategy.y, SourceStrategy.step]
theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell1974 N) :
   (2650:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 2685 := by
 change (678400:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 687360 at h
 constructor <;> linarith [h.1,h.2]
end Section4Integration.HighRange10.Cell1974
