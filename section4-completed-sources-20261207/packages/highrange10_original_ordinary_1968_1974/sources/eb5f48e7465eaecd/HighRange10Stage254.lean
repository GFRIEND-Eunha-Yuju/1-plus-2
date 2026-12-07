import Section4Integration.HighRange09Stages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace Section4Integration.HighRange10
open Section4Integration.HighRange01
open Section4 Section4.RosserLogBins Section4.RosserMultiBin Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProductionCount Section4Integration.LinearProductionCountTable
open Section4Integration.LinearSharpCountInput Section4Integration.Linear80Upper
open Section4Integration.CountRecovery416
noncomputable section

theorem count_prefix254 : countStages cap countScale countData (table cap initialRow initialRow) 254 =
    table cap Stage254.upper Stage254.lower := by
  have h250 := Section4Integration.HighRange09.count_prefix250
  have h251 := Stage251.from_previous h250
  have h252 := Stage252.from_previous h251
  have h253 := Stage253.from_previous h252
  have h254 := Stage254.from_previous h253
  exact h254

theorem actual_count254 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 254) ≤
      (table cap Stage254.upper Stage254.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 254 (by decide) _ _ count_prefix254 b k

theorem actual_gap254 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 254) ≤
      (table capacity Section4Integration.LinearProductionGap.upper_254
        Section4Integration.LinearProductionGap.lower_254 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_254 b k
  rw [gap_source 254 (by decide)] at h
  exact h
end
end Section4Integration.HighRange10
