import Section4Integration.LinearProductionBounds006
import Section4Integration.LinearProductionCheck006False000
import Section4Integration.LinearProductionCheck006True000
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
theorem step_6 : ∀ b k,
    tableStep capacity scale 6 (binData 416 6) (table capacity upper_5 lower_5) b k ≤
      table capacity upper_6 lower_6 b k := by
  apply checked_step_le capacity scale 6 (binData 416 6) upper_5 lower_5 upper_6 lower_6 8 8 128 (by decide) (by decide) (by decide) (by decide) (by decide)
    bounds_6_false bounds_6_true tail_6
  intro b q hq
  have hq' : q ≤ 17 := by simpa only [capacity, Nat.reduceDiv] using hq
  cases b
  · interval_cases q
    · exact check_6_false_0
    · exact check_6_false_1
    · exact check_6_false_2
    · exact check_6_false_3
    · exact check_6_false_4
    · exact check_6_false_5
    · exact check_6_false_6
    · exact check_6_false_7
    · exact check_6_false_8
    · exact check_6_false_9
    · exact check_6_false_10
    · exact check_6_false_11
    · exact check_6_false_12
    · exact check_6_false_13
    · exact check_6_false_14
    · exact check_6_false_15
    · exact check_6_false_16
    · exact check_6_false_17
  · interval_cases q
    · exact check_6_true_0
    · exact check_6_true_1
    · exact check_6_true_2
    · exact check_6_true_3
    · exact check_6_true_4
    · exact check_6_true_5
    · exact check_6_true_6
    · exact check_6_true_7
    · exact check_6_true_8
    · exact check_6_true_9
    · exact check_6_true_10
    · exact check_6_true_11
    · exact check_6_true_12
    · exact check_6_true_13
    · exact check_6_true_14
    · exact check_6_true_15
    · exact check_6_true_16
    · exact check_6_true_17

end
end Section4Integration.LinearProductionGap
