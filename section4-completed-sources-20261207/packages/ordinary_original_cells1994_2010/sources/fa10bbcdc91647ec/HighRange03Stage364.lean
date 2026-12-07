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

theorem count_prefix364 : countStages cap countScale countData (table cap initialRow initialRow) 364 =
    table cap Stage364.upper Stage364.lower := by
  have h352 := prefix_352
  have h353 := Stage353.from_previous h352
  have h354 := Stage354.from_previous h353
  have h355 := Stage355.from_previous h354
  have h356 := Stage356.from_previous h355
  have h357 := Stage357.from_previous h356
  have h358 := Stage358.from_previous h357
  have h359 := Stage359.from_previous h358
  have h360 := Stage360.from_previous h359
  have h361 := Stage361.from_previous h360
  have h362 := Stage362.from_previous h361
  have h363 := Stage363.from_previous h362
  have h364 := Stage364.from_previous h363
  exact h364

theorem actual_count364 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 364) ≤
      (table cap Stage364.upper Stage364.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 364 (by decide) _ _ count_prefix364 b k

theorem actual_gap364 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 364) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_364
        Section4Integration.LinearProductionGap.lower_364 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_364 b k
  rw [gap_source 364 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
