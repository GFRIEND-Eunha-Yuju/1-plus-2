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

theorem count_prefix326 : countStages cap countScale countData (table cap initialRow initialRow) 326 =
    table cap Stage326.upper Stage326.lower := by
  have h320 := prefix_320
  have h321 := Stage321.from_previous h320
  have h322 := Stage322.from_previous h321
  have h323 := Stage323.from_previous h322
  have h324 := Stage324.from_previous h323
  have h325 := Stage325.from_previous h324
  have h326 := Stage326.from_previous h325
  exact h326

theorem actual_count326 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 326) ≤
      (table cap Stage326.upper Stage326.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 326 (by decide) _ _ count_prefix326 b k

theorem actual_gap326 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 326) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_326
        Section4Integration.LinearProductionGap.lower_326 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_326 b k
  rw [gap_source 326 (by decide)] at h
  exact h

end
end Section4Integration.HighRange03
