import Section4Integration.HighRange04CountPrefix436
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.HighRange04.Count
open Section4 Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerGapComparison
open Section4Integration.LinearSharpCountInput Section4Integration.Linear80Upper
open Section4Integration.LinearFiniteTable
open Section4Integration.LinearProductionCountTable
noncomputable section
theorem scaled_rosser_of_prefix (top : ℕ) (htop : top ≤ 436) (upper lower : Row)
    (hprefix : countStages cap countScale countData (table cap initialRow initialRow) top = table cap upper lower)
    (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ) * rosserCount (logCost 1) b k (completeOddPrimes 1 top) ≤
      (table cap upper lower b k : ℝ)/(countScale:ℤ) := by
  rw [rosserCount_eq_selectorCount _ _ _ _ (completeOddPrimes_nodup 1 top)
    (fun p hp => (mem_completeOddPrimes 1 top p).mp hp |>.1)]
  have hi : ∀ b (k : Fin (cap+1)), (countRatio:ℝ)^(k:ℕ) ≤
      (table cap initialRow initialRow b k : ℝ)/(countScale:ℤ) := by
    intro b k
    have h := initial_bound (k:ℕ) (by omega)
    simpa only [table, value, ite_self] using h
  have h := countStages_sound (logCost 1) (countRatio:ℝ) countRatio_pos.le
    cap (countScale:ℤ) (by decide) countData (table cap initialRow initialRow)
    hi top (fun j hj htopj => count_inputs_actual j hj (htopj.trans htop)) b k
  rw [hprefix,count_stage_source top htop] at h
  exact h

theorem actual_count422 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ)*rosserCount (logCost 1) b k (completeOddPrimes 1 422) ≤
      (table cap Stage422.upper Stage422.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 422 (by decide) _ _ prefix_422 b k
theorem actual_count426 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ)*rosserCount (logCost 1) b k (completeOddPrimes 1 426) ≤
      (table cap Stage426.upper Stage426.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 426 (by decide) _ _ prefix_426 b k
theorem actual_count432 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ)*rosserCount (logCost 1) b k (completeOddPrimes 1 432) ≤
      (table cap Stage432.upper Stage432.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 432 (by decide) _ _ prefix_432 b k
theorem actual_count436 (b : Bool) (k : Fin (cap+1)) :
    (countRatio:ℝ)^(k:ℕ)*rosserCount (logCost 1) b k (completeOddPrimes 1 436) ≤
      (table cap Stage436.upper Stage436.lower b k : ℝ)/(countScale:ℤ) :=
  scaled_rosser_of_prefix 436 (by decide) _ _ prefix_436 b k
end
end Section4Integration.HighRange04.Count
