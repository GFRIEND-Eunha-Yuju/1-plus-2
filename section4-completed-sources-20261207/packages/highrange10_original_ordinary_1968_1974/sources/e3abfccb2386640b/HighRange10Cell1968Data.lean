import Section4.StrategyResults
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace Section4Integration.HighRange10.Cell1968
open Section4 Section4.Strategy
/-- All six original fields, unchanged. -/
def originalCell1968 : Cell := ⟨624640, 633600, 236820773, 223718393, 1, 1⟩
theorem original_cell_index : paperCells[1968]? = some originalCell1968 := by decide +kernel
theorem original_cell_mem : originalCell1968 ∈ paperCells := by decide +kernel
theorem original_cell_strategy : paperStrategy originalCell1968 =
   ⟨2, 1, 12, 125, 33, 100, 117, 402, 1, false, false, [⟨241, 500, 588, 195⟩]⟩ := by decide +kernel
theorem original_cell_linear : quadraticCell originalCell1968 = false := by decide +kernel
theorem original_cell_z : paperZ originalCell1968 = Real.exp 234 := by
 unfold paperZ
 rw [original_cell_strategy]
 norm_num [SourceStrategy.z, SourceStrategy.step]
theorem original_cell_y : paperY originalCell1968 = Real.exp 804 := by
 unfold paperY
 rw [original_cell_strategy]
 norm_num [SourceStrategy.y, SourceStrategy.step]
theorem original_cell_log_bounds {N : ℕ} (h : InCell originalCell1968 N) :
   (2440:ℝ) ≤ Real.log (N:ℝ) ∧ Real.log (N:ℝ) ≤ 2475 := by
 change (624640:ℝ) ≤ 256*Real.log (N:ℝ) ∧ 256*Real.log (N:ℝ) ≤ 633600 at h
 constructor <;> linarith [h.1,h.2]
end Section4Integration.HighRange10.Cell1968
