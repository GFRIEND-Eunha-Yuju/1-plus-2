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

theorem count_prefix354 : countStages cap countScale countData (table cap initialRow initialRow) 354 =
    table cap Stage354.upper Stage354.lower := by
  have h352 := prefix_352
  have h353 := Stage353.from_previous h352
  have h354 := Stage354.from_previous h353
  exact h354

theorem actual_count354 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 354) ≤
      (table cap Stage354.upper Stage354.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 354 (by decide) _ _ count_prefix354 b k

theorem actual_gap354 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 354) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_354
        Section4Integration.LinearProductionGap.lower_354 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_354 b k
  rw [gap_source 354 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
