import Section4.Next318Middle
import Section4.Next318Cutoff
import Section4.Next318Sifted
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next318Ordinary
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational Next318MiddleWindows Next318MiddleSource
open PlainFoldTableCertificate Next318MiddleNumeric
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Actual ordinary lower bound, with ALL square and unit/prime-power losses paid. -/
theorem ordinary_lower_171 {N : ℕ} (he : Even N)
    (hlo : 123/2 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1971/32))
    (w : ℝ) (hw : (22621780000000:ℝ) ≤ w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    (9994/10000:ℝ)-412397/100000000-(((780210328035822549:ℝ)/1000000000000000000)+844475985921/w+301396458446802/w^2) <
      ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp (171/8)) /
        normalizingMass true N (Real.exp (46/8)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (46/8))
  have hl := Next318Sifted.normalized_sifted_lower N (by linarith) hhi (hw.trans hs)
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (46/8)) (Real.exp (171/8))) hm.le
  rw [sub_div,rawScore_eq_siftedA true he,sub_div,sub_div] at hb
  have hmid := (Next318MiddleWindows.source_middle_le_window hN).trans
    (Next318Middle.middle_window_171 (by linarith) hhi w (by linarith) hs)
  have hc := Next318Cutoff.all_square_deletion_lt he (by linarith) hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (46/8))
      (fun q => (q:ℝ) ≤ Real.exp (171/8)), siftedA true N (Real.exp (46/8)) q) / 2 /
      normalizingMass true N (Real.exp (46/8)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (46/8)) (fun _ => True),
      siftedA true N (Real.exp (46/8)) (q*q)) / normalizingMass true N (Real.exp (46/8)) +
      deletionLoss true N / normalizingMass true N (Real.exp (46/8)) < (412397/100000000:ℝ) at hc
  norm_num only [one_div] at hc
  linarith


/-- Explicit exponential witness, proved from rational log bounds. -/
theorem sqrt_lower (N : ℕ) (hlo : (123/2:ℝ) ≤ Real.log (N:ℝ)) :
    (22621780000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 27 32 6 (123/2) 22621780000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Uniform true ordinary lower bound for the first unchanged z46 strategy segment. -/
theorem ordinary_lower {N : ℕ} (he : Even N)
    (hlo : (123/2:ℝ) ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1971/32)) :
    (177/1000:ℝ) < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp (171/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have h := ordinary_lower_171 he hlo hhi 22621780000000 (by norm_num) (sqrt_lower N hlo)
  exact lt_of_le_of_lt (by norm_num) h
end
end Section4.Next318Ordinary
