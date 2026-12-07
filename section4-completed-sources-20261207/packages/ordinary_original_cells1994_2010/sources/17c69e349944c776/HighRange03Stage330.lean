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

theorem count_prefix330 : countStages cap countScale countData (table cap initialRow initialRow) 330 =
    table cap Stage330.upper Stage330.lower := by
  have h320 := prefix_320
  have h321 := Stage321.from_previous h320
  have h322 := Stage322.from_previous h321
  have h323 := Stage323.from_previous h322
  have h324 := Stage324.from_previous h323
  have h325 := Stage325.from_previous h324
  have h326 := Stage326.from_previous h325
  have h327 := Stage327.from_previous h326
  have h328 := Stage328.from_previous h327
  have h329 := Stage329.from_previous h328
  have h330 := Stage330.from_previous h329
  exact h330

theorem actual_count330 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 330) ≤
      (table cap Stage330.upper Stage330.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 330 (by decide) _ _ count_prefix330 b k

theorem actual_gap330 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 330) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_330
        Section4Integration.LinearProductionGap.lower_330 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_330 b k
  rw [gap_source 330 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
