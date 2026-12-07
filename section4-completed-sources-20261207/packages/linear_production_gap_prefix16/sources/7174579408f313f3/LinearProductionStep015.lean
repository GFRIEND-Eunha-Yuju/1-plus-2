import Section4Integration.LinearProductionBounds015
import Section4Integration.LinearProductionCheck015False000
import Section4Integration.LinearProductionCheck015True000
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
noncomputable section

/-- Integer transition for both parities and every capacity, with the tail paid. -/
theorem step_15 : ∀ b k,
    tableStep capacity scale 15 (binData 416 15) (table capacity upper_14 lower_14) b k ≤
      table capacity upper_15 lower_15 b k := by
  apply checked_step_le capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 128 (by decide) (by decide) (by decide) (by decide) (by decide)
    bounds_15_false bounds_15_true tail_15
  intro b q hq
  have hq' : q ≤ 17 := by simpa only [capacity, Nat.reduceDiv] using hq
  cases b
  · interval_cases q
    · exact check_15_false_0
    · exact check_15_false_1
    · exact check_15_false_2
    · exact check_15_false_3
    · exact check_15_false_4
    · exact check_15_false_5
    · exact check_15_false_6
    · exact check_15_false_7
    · exact check_15_false_8
    · exact check_15_false_9
    · exact check_15_false_10
    · exact check_15_false_11
    · exact check_15_false_12
    · exact check_15_false_13
    · exact check_15_false_14
    · exact check_15_false_15
    · exact check_15_false_16
    · exact check_15_false_17
  · interval_cases q
    · exact check_15_true_0
    · exact check_15_true_1
    · exact check_15_true_2
    · exact check_15_true_3
    · exact check_15_true_4
    · exact check_15_true_5
    · exact check_15_true_6
    · exact check_15_true_7
    · exact check_15_true_8
    · exact check_15_true_9
    · exact check_15_true_10
    · exact check_15_true_11
    · exact check_15_true_12
    · exact check_15_true_13
    · exact check_15_true_14
    · exact check_15_true_15
    · exact check_15_true_16
    · exact check_15_true_17

end
end Section4Integration.LinearProductionGap
