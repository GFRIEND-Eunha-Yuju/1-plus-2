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

theorem count_prefix392 : countStages cap countScale countData (table cap initialRow initialRow) 392 =
    table cap Stage392.upper Stage392.lower := by
  have h384 := prefix_384
  have h385 := Stage385.from_previous h384
  have h386 := Stage386.from_previous h385
  have h387 := Stage387.from_previous h386
  have h388 := Stage388.from_previous h387
  have h389 := Stage389.from_previous h388
  have h390 := Stage390.from_previous h389
  have h391 := Stage391.from_previous h390
  have h392 := Stage392.from_previous h391
  exact h392

theorem actual_count392 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 392) ≤
      (table cap Stage392.upper Stage392.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 392 (by decide) _ _ count_prefix392 b k

theorem actual_gap392 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 392) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_392
        Section4Integration.LinearProductionGap.lower_392 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_392 b k
  rw [gap_source 392 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
