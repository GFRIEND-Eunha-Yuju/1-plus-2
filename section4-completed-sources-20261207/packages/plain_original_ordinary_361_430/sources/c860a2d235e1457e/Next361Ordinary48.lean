import Section4.Next361Sifted48
import Section4.Next361Cutoff
import Section4.Next361Middle48
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Ordinary48
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Uniform actual ordinary lower bound with the original source selectors. -/
theorem ordinary_lower_of_middle {N : ℕ} (k y : ℕ) (hk : 251 ≤ k ∧ k ≤ 255)
    (he : Even N) (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4))
    (hs : (86686070000000:ℝ) ≤ Real.sqrt N) (m : ℝ)
    (hwindow : Next361MiddleWindows.windowSum N 48 48 y ≤ m) :
    ((49971279:ℝ)/50000000)-((8526669:ℝ)/2000000000)-m <
      ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((y:ℝ)/8)) /
        normalizingMass true N (Real.exp (48/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (48/8))
  have hl := Next361Sifted48.normalized_sifted_lower N k hk hlo hhi hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (48/8)) (Real.exp ((y:ℝ)/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next361MiddleWindows.source_middle_le_window 48 y hN).trans hwindow
  have hc := Next361Cutoff.all_square_deletion_lt_48 he hlo hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (48/8))
      (fun q => (q:ℝ) ≤ Real.exp ((y:ℝ)/8)), siftedA true N (Real.exp (48/8)) q) / 2 /
      normalizingMass true N (Real.exp (48/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (48/8)) (fun _ => True),
      siftedA true N (Real.exp (48/8)) (q*q)) / normalizingMass true N (Real.exp (48/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (48/8)) < ((8526669:ℝ)/2000000000) at hc
  norm_num only [one_div] at hc
  linarith
end
end Section4.Next361Ordinary48
