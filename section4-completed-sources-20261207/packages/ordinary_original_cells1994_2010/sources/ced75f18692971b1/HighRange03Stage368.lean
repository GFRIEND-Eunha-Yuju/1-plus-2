import Section4Integration.HighRange01Stages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4Integration.HighRange03
open Section4Integration.HighRange01
open Section4 Section4.RosserLogBins Section4.RosserMultiBin Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProductionCount Section4Integration.LinearProductionCountTable
open Section4Integration.LinearSharpCountInput Section4Integration.Linear80Upper
open Section4Integration.CountRecovery416
noncomputable section

theorem count_prefix368 : countStages cap countScale countData (table cap initialRow initialRow) 368 =
    table cap Stage368.upper Stage368.lower := by
  have h368 := prefix_368
  exact h368

theorem actual_count368 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 368) ≤
      (table cap Stage368.upper Stage368.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 368 (by decide) _ _ count_prefix368 b k

theorem actual_gap368 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 368) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_368
        Section4Integration.LinearProductionGap.lower_368 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_368 b k
  rw [gap_source 368 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
