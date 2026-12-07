import Section4.RunOneOrdinaryComposition
import Section4.RunOneLower45
import Section4Integration.RunOneCorrections45

/-! A reusable original-source composition on the proved 43..45 window.
The actual upper middle cutoff remains a parameter. All prime squares, the
unit and all proper prime powers remain paid, not silently discarded. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace Section4Integration.RunOneOrdinaryComposition45
open scoped BigOperators Classical
open Section4
open Section4.RunOneOrdinaryComposition (normalizedMiddle)
open Section4.RunOneMiddlePartition
open Section4.PrunedFirstCellSource (firstZ)
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- An actual source inequality, before substituting finite middle certificates. -/
theorem ordinary_lower_minus_middle {N : ℕ} (he : Even N)
    (hlo : 43 ≤ Real.log N) (hhi : Real.log N ≤ 45) (top : ℕ) :
    (9993/10000:ℝ) - normalizedMiddle N top - 117/20000 <
      ordinaryPrimeSum true N firstZ (cutoff top) / normalizingMass true N firstZ := by
  have hN := Section4.nat_pos_of_log_ge_43 hlo
  have hm := normalizingMass_pos true hN firstZ
  have hl := RunOneLower45.normalized_sifted_lower_9993 N hlo hhi
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he firstZ (cutoff top)) hm.le
  rw [sub_div, rawScore_eq_siftedA true he, sub_div, sub_div] at hb
  have hc := Section4Integration.RunOneCorrections45.normalized_all_square_and_deletion_lt
    he hlo hhi
  rw [add_div] at hc
  change (9993/10000:ℝ) ≤ siftedA true N firstZ 1 / normalizingMass true N firstZ at hl
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N firstZ (fun _ => True),
      siftedA true N firstZ (q*q)) / normalizingMass true N firstZ +
      deletionLoss true N / normalizingMass true N firstZ < (117/20000:ℝ) at hc
  change (9993/10000:ℝ) -
      ((∑ q ∈ ChenSections.LowerCounting.sievePrimes N firstZ (fun q => (q:ℝ) ≤ cutoff top),
        siftedA true N firstZ q)/2) / normalizingMass true N firstZ - 117/20000 < _
  linarith

/-- A finite bound on the actual middle sum is the only remaining numeric input. -/
theorem ordinary_lower_of_middle {N top : ℕ} {u : ℝ} (he : Even N)
    (hlo : 43 ≤ Real.log N) (hhi : Real.log N ≤ 45)
    (hu : normalizedMiddle N top ≤ u) :
    (19869/20000:ℝ) - u <
      ordinaryPrimeSum true N firstZ (cutoff top) / normalizingMass true N firstZ := by
  have h := ordinary_lower_minus_middle he hlo hhi top
  linarith

end
end Section4Integration.RunOneOrdinaryComposition45
