import Section4.Next361SiftedRange47
import Section4.Next361Cutoff
import Section4.Next361Middle47
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Ordinary47
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Uniform actual ordinary lower bound with the original source selectors. -/
theorem ordinary_lower_of_middle {N : ℕ} (k y : ℕ) (hk : 246 ≤ k ∧ k ≤ 251)
    (he : Even N) (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16))
    (hs : (44286750000000:ℝ) ≤ Real.sqrt N) (m : ℝ)
    (hwindow : Next361MiddleWindows.windowSum N 47 47 y ≤ m) :
    ((99943167:ℝ)/100000000)-((41063173:ℝ)/10000000000)-m <
      ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((y:ℝ)/8)) /
        normalizingMass true N (Real.exp (47/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (47/8))
  have hl := Next361SiftedRange47.normalized_sifted_lower N k hk hlo hhi hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (47/8)) (Real.exp ((y:ℝ)/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 47 y hN).trans hwindow
  have hc := Next361Cutoff.all_square_deletion_lt_47 he hlo hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (47/8))
      (fun q => (q:ℝ) ≤ Real.exp ((y:ℝ)/8)), siftedA true N (Real.exp (47/8)) q) / 2 /
      normalizingMass true N (Real.exp (47/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (47/8)) (fun _ => True),
      siftedA true N (Real.exp (47/8)) (q*q)) / normalizingMass true N (Real.exp (47/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (47/8)) < ((41063173:ℝ)/10000000000) at hc
  norm_num only [one_div] at hc
  linarith
end
end Section4.Next361Ordinary47
