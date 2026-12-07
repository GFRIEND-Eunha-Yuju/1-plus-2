import Section4Integration.HighRange01Stages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4Integration.HighRange05
open Section4Integration.HighRange01
open Section4 Section4.RosserLogBins Section4.RosserMultiBin Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProductionCount Section4Integration.LinearProductionCountTable
open Section4Integration.LinearSharpCountInput Section4Integration.Linear80Upper
open Section4Integration.CountRecovery416
noncomputable section

theorem count_prefix322 : countStages cap countScale countData (table cap initialRow initialRow) 322 =
    table cap Stage322.upper Stage322.lower := by
  have h320 := prefix_320
  have h321 := Stage321.from_previous h320
  have h322 := Stage322.from_previous h321
  exact h322

theorem actual_count322 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 322) ≤
      (table cap Stage322.upper Stage322.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 322 (by decide) _ _ count_prefix322 b k

theorem actual_gap322 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 322) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_322
        Section4Integration.LinearProductionGap.lower_322 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_322 b k
  rw [gap_source 322 (by decide)] at h
  exact h

end
end Section4Integration.HighRange05
