import Section4.Next321Sifted
import Section4.Next321Cutoff
import Section4.Next321Middle
import Section4.Next321SourceWindows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321Ordinary
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- A single true ordinary bridge for all five y endpoints and the original six K selectors. -/
theorem ordinary_lower_of_middle {N : ℕ} (k y : ℕ) (hk : 241 ≤ k ∧ k ≤ 246)
    (he : Even N) (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63)
    (hs : (22621780000000:ℝ) ≤ Real.sqrt N) (m : ℝ)
    (hwindow : Next318MiddleWindows.windowSum N 46 y ≤ m) :
    (9994/10000:ℝ)-211419/50000000-m <
      ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((y:ℝ)/8)) /
        normalizingMass true N (Real.exp (46/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (46/8))
  have hl := Next321Sifted.normalized_sifted_lower N k hk hlo hhi hs
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (46/8)) (Real.exp ((y:ℝ)/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next321SourceWindows.source_middle_le_window hN y).trans hwindow
  have hc := Next321Cutoff.all_square_deletion_lt he hlo hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (46/8))
      (fun q => (q:ℝ) ≤ Real.exp ((y:ℝ)/8)), siftedA true N (Real.exp (46/8)) q) / 2 /
      normalizingMass true N (Real.exp (46/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (46/8)) (fun _ => True),
      siftedA true N (Real.exp (46/8)) (q*q)) / normalizingMass true N (Real.exp (46/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (46/8)) < (211419/50000000:ℝ) at hc
  norm_num only [one_div] at hc
  linarith
end
end Section4.Next321Ordinary
