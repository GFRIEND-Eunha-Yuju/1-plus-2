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

theorem count_prefix340 : countStages cap countScale countData (table cap initialRow initialRow) 340 =
    table cap Stage340.upper Stage340.lower := by
  have h336 := prefix_336
  have h337 := Stage337.from_previous h336
  have h338 := Stage338.from_previous h337
  have h339 := Stage339.from_previous h338
  have h340 := Stage340.from_previous h339
  exact h340

theorem actual_count340 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 340) ≤
      (table cap Stage340.upper Stage340.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 340 (by decide) _ _ count_prefix340 b k

theorem actual_gap340 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 340) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_340
        Section4Integration.LinearProductionGap.lower_340 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_340 b k
  rw [gap_source 340 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
