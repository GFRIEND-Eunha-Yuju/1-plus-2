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

theorem count_prefix344 : countStages cap countScale countData (table cap initialRow initialRow) 344 =
    table cap Stage344.upper Stage344.lower := by
  have h336 := prefix_336
  have h337 := Stage337.from_previous h336
  have h338 := Stage338.from_previous h337
  have h339 := Stage339.from_previous h338
  have h340 := Stage340.from_previous h339
  have h341 := Stage341.from_previous h340
  have h342 := Stage342.from_previous h341
  have h343 := Stage343.from_previous h342
  have h344 := Stage344.from_previous h343
  exact h344

theorem actual_count344 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 344) ≤
      (table cap Stage344.upper Stage344.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 344 (by decide) _ _ count_prefix344 b k

theorem actual_gap344 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 344) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_344
        Section4Integration.LinearProductionGap.lower_344 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_344 b k
  rw [gap_source 344 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
