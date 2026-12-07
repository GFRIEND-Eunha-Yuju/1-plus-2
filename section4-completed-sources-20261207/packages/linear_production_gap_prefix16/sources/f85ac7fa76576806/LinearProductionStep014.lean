import Section4Integration.LinearProductionBounds014
import Section4Integration.LinearProductionCheck014False000
import Section4Integration.LinearProductionCheck014True000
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
theorem step_14 : ∀ b k,
    tableStep capacity scale 14 (binData 416 14) (table capacity upper_13 lower_13) b k ≤
      table capacity upper_14 lower_14 b k := by
  apply checked_step_le capacity scale 14 (binData 416 14) upper_13 lower_13 upper_14 lower_14 28 7 128 (by decide) (by decide) (by decide) (by decide) (by decide)
    bounds_14_false bounds_14_true tail_14
  intro b q hq
  have hq' : q ≤ 17 := by simpa only [capacity, Nat.reduceDiv] using hq
  cases b
  · interval_cases q
    · exact check_14_false_0
    · exact check_14_false_1
    · exact check_14_false_2
    · exact check_14_false_3
    · exact check_14_false_4
    · exact check_14_false_5
    · exact check_14_false_6
    · exact check_14_false_7
    · exact check_14_false_8
    · exact check_14_false_9
    · exact check_14_false_10
    · exact check_14_false_11
    · exact check_14_false_12
    · exact check_14_false_13
    · exact check_14_false_14
    · exact check_14_false_15
    · exact check_14_false_16
    · exact check_14_false_17
  · interval_cases q
    · exact check_14_true_0
    · exact check_14_true_1
    · exact check_14_true_2
    · exact check_14_true_3
    · exact check_14_true_4
    · exact check_14_true_5
    · exact check_14_true_6
    · exact check_14_true_7
    · exact check_14_true_8
    · exact check_14_true_9
    · exact check_14_true_10
    · exact check_14_true_11
    · exact check_14_true_12
    · exact check_14_true_13
    · exact check_14_true_14
    · exact check_14_true_15
    · exact check_14_true_16
    · exact check_14_true_17

end
end Section4Integration.LinearProductionGap
