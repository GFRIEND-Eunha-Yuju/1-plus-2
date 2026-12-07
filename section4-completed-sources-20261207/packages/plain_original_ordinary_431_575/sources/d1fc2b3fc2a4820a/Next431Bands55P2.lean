import Section4.Next431Ordinary55
import Section4.Next431Middle55P2
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands55P2
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices574..574. -/
theorem band_574_574 (N k : ℕ) (hk : 288 ≤ k ∧ k ≤ 288) (he : Even N)
    (hlo : (18880:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2)) :
    (190789814:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (55/8)) (Real.exp ((202:ℝ)/8)) /
      normalizingMass true N (Real.exp (55/8)) := by
  have hkval : k = 288 := by omega
  subst k
  have hs : (10342051020000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 3 97 2 (18880/256) 10342051020000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle55P2.middle_window_202 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 10342051020000000 (by norm_num) hs
  have hf : Next431Sifted55.sqrtFloor 288 ≤ (10342051020000000:ℝ) := by norm_num [Next431Sifted55.sqrtFloor]
  have h := Next431Ordinary55.ordinary_lower_of_middle 288 202 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted55.lowerBound]) h

/-- Shared height witness for original indices575..575. -/
theorem band_575_575 (N k : ℕ) (hk : 289 ≤ k ∧ k ≤ 289) (he : Even N)
    (hlo : (18944:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2)) :
    (189084650:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (55/8)) (Real.exp ((203:ℝ)/8)) /
      normalizingMass true N (Real.exp (55/8)) := by
  have hkval : k = 289 := by omega
  subst k
  have hs : (11718750000000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 2 20 36 (18944/256) 11718750000000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle55P2.middle_window_203 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 11718750000000000 (by norm_num) hs
  have hf : Next431Sifted55.sqrtFloor 289 ≤ (11718750000000000:ℝ) := by norm_num [Next431Sifted55.sqrtFloor]
  have h := Next431Ordinary55.ordinary_lower_of_middle 289 203 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted55.lowerBound]) h
end
end Section4.Next431Bands55P2
