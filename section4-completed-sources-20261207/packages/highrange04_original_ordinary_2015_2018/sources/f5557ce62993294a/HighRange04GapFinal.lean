import Section4Integration.HighRange04GapTail417
import Section4Integration.HighRange04GapTail418
import Section4Integration.HighRange04GapTail419
import Section4Integration.HighRange04GapTail420
import Section4Integration.HighRange04GapTail421
import Section4Integration.HighRange04GapTail422
import Section4Integration.HighRange04GapTail423
import Section4Integration.HighRange04GapTail424
import Section4Integration.HighRange04GapTail425
import Section4Integration.HighRange04GapTail426
import Section4Integration.HighRange04GapTail427
import Section4Integration.HighRange04GapTail428
import Section4Integration.HighRange04GapTail429
import Section4Integration.HighRange04GapTail430
import Section4Integration.HighRange04GapTail431
import Section4Integration.HighRange04GapTail432
import Section4Integration.HighRange04GapTail433
import Section4Integration.HighRange04GapTail434
import Section4Integration.HighRange04GapTail435
import Section4Integration.HighRange04GapTail436
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04
open Section4 Section4.RosserLogBins Section4.RosserMultiBin Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearFiniteInputs Section4Integration.Linear80Upper
open Section4Integration.LinearPsiSieveBins
noncomputable section
theorem gap_bound417 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 417) ≤
      (table capacity Gap417.upper Gap417.lower b k : ℝ)/scale :=
  Gap417.from_previous gap_base
theorem gap_bound418 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 418) ≤
      (table capacity Gap418.upper Gap418.lower b k : ℝ)/scale :=
  Gap418.from_previous gap_bound417
theorem gap_bound419 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 419) ≤
      (table capacity Gap419.upper Gap419.lower b k : ℝ)/scale :=
  Gap419.from_previous gap_bound418
theorem gap_bound420 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 420) ≤
      (table capacity Gap420.upper Gap420.lower b k : ℝ)/scale :=
  Gap420.from_previous gap_bound419
theorem gap_bound421 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 421) ≤
      (table capacity Gap421.upper Gap421.lower b k : ℝ)/scale :=
  Gap421.from_previous gap_bound420
theorem gap_bound422 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 422) ≤
      (table capacity Gap422.upper Gap422.lower b k : ℝ)/scale :=
  Gap422.from_previous gap_bound421
theorem gap_bound423 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 423) ≤
      (table capacity Gap423.upper Gap423.lower b k : ℝ)/scale :=
  Gap423.from_previous gap_bound422
theorem gap_bound424 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 424) ≤
      (table capacity Gap424.upper Gap424.lower b k : ℝ)/scale :=
  Gap424.from_previous gap_bound423
theorem gap_bound425 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 425) ≤
      (table capacity Gap425.upper Gap425.lower b k : ℝ)/scale :=
  Gap425.from_previous gap_bound424
theorem gap_bound426 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 426) ≤
      (table capacity Gap426.upper Gap426.lower b k : ℝ)/scale :=
  Gap426.from_previous gap_bound425
theorem gap_bound427 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 427) ≤
      (table capacity Gap427.upper Gap427.lower b k : ℝ)/scale :=
  Gap427.from_previous gap_bound426
theorem gap_bound428 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 428) ≤
      (table capacity Gap428.upper Gap428.lower b k : ℝ)/scale :=
  Gap428.from_previous gap_bound427
theorem gap_bound429 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 429) ≤
      (table capacity Gap429.upper Gap429.lower b k : ℝ)/scale :=
  Gap429.from_previous gap_bound428
theorem gap_bound430 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 430) ≤
      (table capacity Gap430.upper Gap430.lower b k : ℝ)/scale :=
  Gap430.from_previous gap_bound429
theorem gap_bound431 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 431) ≤
      (table capacity Gap431.upper Gap431.lower b k : ℝ)/scale :=
  Gap431.from_previous gap_bound430
theorem gap_bound432 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 432) ≤
      (table capacity Gap432.upper Gap432.lower b k : ℝ)/scale :=
  Gap432.from_previous gap_bound431
theorem gap_bound433 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 433) ≤
      (table capacity Gap433.upper Gap433.lower b k : ℝ)/scale :=
  Gap433.from_previous gap_bound432
theorem gap_bound434 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 434) ≤
      (table capacity Gap434.upper Gap434.lower b k : ℝ)/scale :=
  Gap434.from_previous gap_bound433
theorem gap_bound435 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 435) ≤
      (table capacity Gap435.upper Gap435.lower b k : ℝ)/scale :=
  Gap435.from_previous gap_bound434
theorem gap_bound436 : ∀ b (k : Fin (capacity+1)),
    normalizedGap (logCost 1) primeDensity b k (stagePrimes (binData 436) 436) ≤
      (table capacity Gap436.upper Gap436.lower b k : ℝ)/scale :=
  Gap436.from_previous gap_bound435
theorem actual_gap422 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 422) ≤
      (table capacity Gap422.upper Gap422.lower b k : ℝ)/scale := by
  have h := gap_bound422 b k
  rw [gap_source 422 (by decide)] at h
  exact h
theorem actual_gap426 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 426) ≤
      (table capacity Gap426.upper Gap426.lower b k : ℝ)/scale := by
  have h := gap_bound426 b k
  rw [gap_source 426 (by decide)] at h
  exact h
theorem actual_gap432 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 432) ≤
      (table capacity Gap432.upper Gap432.lower b k : ℝ)/scale := by
  have h := gap_bound432 b k
  rw [gap_source 432 (by decide)] at h
  exact h
theorem actual_gap436 (b : Bool) (k : Fin (capacity+1)) :
    normalizedGap (logCost 1) fullDensity b k (completeOddPrimes 1 436) ≤
      (table capacity Gap436.upper Gap436.lower b k : ℝ)/scale := by
  have h := gap_bound436 b k
  rw [gap_source 436 (by decide)] at h
  exact h
end
end Section4Integration.HighRange04
