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

theorem count_prefix374 : countStages cap countScale countData (table cap initialRow initialRow) 374 =
    table cap Stage374.upper Stage374.lower := by
  have h368 := prefix_368
  have h369 := Stage369.from_previous h368
  have h370 := Stage370.from_previous h369
  have h371 := Stage371.from_previous h370
  have h372 := Stage372.from_previous h371
  have h373 := Stage373.from_previous h372
  have h374 := Stage374.from_previous h373
  exact h374

theorem actual_count374 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 374) ≤
      (table cap Stage374.upper Stage374.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 374 (by decide) _ _ count_prefix374 b k

theorem actual_gap374 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 374) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_374
        Section4Integration.LinearProductionGap.lower_374 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_374 b k
  rw [gap_source 374 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
