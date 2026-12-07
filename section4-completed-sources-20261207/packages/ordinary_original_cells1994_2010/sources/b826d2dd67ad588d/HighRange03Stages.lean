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

theorem count_prefix398 : countStages cap countScale countData (table cap initialRow initialRow) 398 =
    table cap Stage398.upper Stage398.lower := by
  have h384 := prefix_384
  have h385 := Stage385.from_previous h384
  have h386 := Stage386.from_previous h385
  have h387 := Stage387.from_previous h386
  have h388 := Stage388.from_previous h387
  have h389 := Stage389.from_previous h388
  have h390 := Stage390.from_previous h389
  have h391 := Stage391.from_previous h390
  have h392 := Stage392.from_previous h391
  have h393 := Stage393.from_previous h392
  have h394 := Stage394.from_previous h393
  have h395 := Stage395.from_previous h394
  have h396 := Stage396.from_previous h395
  have h397 := Stage397.from_previous h396
  have h398 := Stage398.from_previous h397
  exact h398

theorem actual_count398 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 398) ≤
      (table cap Stage398.upper Stage398.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 398 (by decide) _ _ count_prefix398 b k

theorem actual_gap398 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 398) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_398
        Section4Integration.LinearProductionGap.lower_398 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_398 b k
  rw [gap_source 398 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
