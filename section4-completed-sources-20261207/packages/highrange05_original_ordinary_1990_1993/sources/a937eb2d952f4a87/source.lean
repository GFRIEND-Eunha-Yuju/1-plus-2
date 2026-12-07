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

theorem count_prefix314 : countStages cap countScale countData (table cap initialRow initialRow) 314 =
    table cap Stage314.upper Stage314.lower := by
  have h304 := prefix_304
  have h305 := Stage305.from_previous h304
  have h306 := Stage306.from_previous h305
  have h307 := Stage307.from_previous h306
  have h308 := Stage308.from_previous h307
  have h309 := Stage309.from_previous h308
  have h310 := Stage310.from_previous h309
  have h311 := Stage311.from_previous h310
  have h312 := Stage312.from_previous h311
  have h313 := Stage313.from_previous h312
  have h314 := Stage314.from_previous h313
  exact h314

theorem actual_count314 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 314) ≤
      (table cap Stage314.upper Stage314.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 314 (by decide) _ _ count_prefix314 b k

theorem actual_gap314 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 314) ≤
      (table capacity
        Section4Integration.LinearProductionGap.upper_314
        Section4Integration.LinearProductionGap.lower_314 b k : ℝ)/scale := by
  have h := Section4Integration.LinearProductionGap.gap_314 b k
  rw [gap_source 314 (by decide)] at h
  exact h

end
end Section4Integration.HighRange05
