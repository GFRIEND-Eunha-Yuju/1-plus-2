import Section4.PlainMiddle167Inputs
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainMiddle167
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open OrdinaryLowerParametric OrdinaryLowerNumerical

/-- Forty-seven accepted windows plus actual166..167 support. -/
theorem middle_window_le {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    windowSum N 44 167 ≤ ((396201736690002139:ℝ)/500000000000000000)+287564856319/w+94597123294005/w^2 := by
  have h1 := PlainMiddle166.middle_window_le hlo hhi w hw hs
  have h2 := PlainMiddle167Inputs.bound_166_167 hlo hhi w hw hs
  rw [window_sum_split N 44 166 167 (by omega) (by omega)]
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2]

theorem source_middle_le {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    middleDebit true N sourceZ (Real.exp (167/8)) / normalizingMass true N sourceZ ≤
      ((396201736690002139:ℝ)/500000000000000000)+287564856319/w+94597123294005/w^2 := by
  exact (PlainMiddle166.source_middle_le_window (positive_N N (by linarith)) 167).trans
    (middle_window_le hlo hhi w hw hs)

/-- No discarded square or deletion term; real ordinary source. -/
theorem ordinary_lower_of_sqrt {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60)
    (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    (9954:ℝ)/10000-(((396201736690002139:ℝ)/500000000000000000)+287564856319/w+94597123294005/w^2) <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have hN := positive_N N (by linarith)
  have hm := normalizingMass_pos true hN (Real.exp (11/2))
  have hl := PlainSifted44.normalized_sifted_lower_9993 N hlo hhi
  have hb := div_le_div_of_nonneg_right
    (ordinaryPrimeSum_ge_raw_sub_deletion true hN he (Real.exp (11/2)) (Real.exp (167/8))) hm.le
  rw [sub_div, rawScore_eq_siftedA true he, sub_div, sub_div] at hb
  have hmid := source_middle_le hlo hhi w hw hs
  have hc := PlainCorrections60.all_square_deletion_lt he hlo hhi
  rw [add_div] at hc
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (11/2))
      (fun q => (q:ℝ) ≤ Real.exp (167/8)), siftedA true N (Real.exp (11/2)) q) / 2 /
      normalizingMass true N (Real.exp (11/2)) ≤ _ at hmid
  change (∑ q ∈ ChenSections.LowerCounting.sievePrimes N (Real.exp (11/2)) (fun _ => True),
      siftedA true N (Real.exp (11/2)) (q*q)) / normalizingMass true N (Real.exp (11/2)) +
      deletionLoss true N / normalizingMass true N (Real.exp (11/2)) < (39:ℝ)/10000 at hc
  linarith
end
end Section4.PlainMiddle167
