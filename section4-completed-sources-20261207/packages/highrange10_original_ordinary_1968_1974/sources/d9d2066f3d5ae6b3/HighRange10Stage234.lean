import Section4Integration.HighRange01Stages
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

theorem count_prefix234 : countStages cap countScale countData (table cap initialRow initialRow) 234 =
    table cap Stage234.upper Stage234.lower := by
  have h224 := prefix_224
  have h225 := Stage225.from_previous h224
  have h226 := Stage226.from_previous h225
  have h227 := Stage227.from_previous h226
  have h228 := Stage228.from_previous h227
  have h229 := Stage229.from_previous h228
  have h230 := Stage230.from_previous h229
  have h231 := Stage231.from_previous h230
  have h232 := Stage232.from_previous h231
  have h233 := Stage233.from_previous h232
  have h234 := Stage234.from_previous h233
  exact h234

theorem actual_count234 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 234) ≤
      (table cap Stage234.upper Stage234.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 234 (by decide) _ _ count_prefix234 b k

theorem actual_gap234 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 234) ≤
      (table capacity Section4Integration.LinearProductionGap.upper_234
        Section4Integration.LinearProductionGap.lower_234 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_234 b k
  rw [gap_source 234 (by decide)] at h
  exact h
end
end Section4Integration.HighRange10
