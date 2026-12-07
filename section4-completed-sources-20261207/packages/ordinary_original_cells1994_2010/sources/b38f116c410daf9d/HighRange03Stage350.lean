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

theorem count_prefix350 : countStages cap countScale countData (table cap initialRow initialRow) 350 =
    table cap Stage350.upper Stage350.lower := by
  have h336 := prefix_336
  have h337 := Stage337.from_previous h336
  have h338 := Stage338.from_previous h337
  have h339 := Stage339.from_previous h338
  have h340 := Stage340.from_previous h339
  have h341 := Stage341.from_previous h340
  have h342 := Stage342.from_previous h341
  have h343 := Stage343.from_previous h342
  have h344 := Stage344.from_previous h343
  have h345 := Stage345.from_previous h344
  have h346 := Stage346.from_previous h345
  have h347 := Stage347.from_previous h346
  have h348 := Stage348.from_previous h347
  have h349 := Stage349.from_previous h348
  have h350 := Stage350.from_previous h349
  exact h350

theorem actual_count350 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 350) ≤
      (table cap Stage350.upper Stage350.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 350 (by decide) _ _ count_prefix350 b k

theorem actual_gap350 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 350) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_350
        Section4Integration.LinearProductionGap.lower_350 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_350 b k
  rw [gap_source 350 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
