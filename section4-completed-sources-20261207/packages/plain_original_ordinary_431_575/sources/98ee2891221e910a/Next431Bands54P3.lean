import Section4.Next431Ordinary54
import Section4.Next431Middle54P3
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands54P3
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices570..570. -/
theorem band_570_570 (N k : ℕ) (hk : 284 ≤ k ∧ k ≤ 284) (he : Even N)
    (hlo : (18640:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    (193643559:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (54/8)) (Real.exp ((199:ℝ)/8)) /
      normalizingMass true N (Real.exp (54/8)) := by
  have hkval : k = 284 := by omega
  subst k
  have hs : (6471080470000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 19 61 6 (18640/256) 6471080470000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle54P3.middle_window_199 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 6471080470000000 (by norm_num) hs
  have hf : Next431Sifted54.sqrtFloor 284 ≤ (6471080470000000:ℝ) := by norm_num [Next431Sifted54.sqrtFloor]
  have h := Next431Ordinary54.ordinary_lower_of_middle 284 199 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted54.lowerBound]) h

/-- Shared height witness for original indices571..571. -/
theorem band_571_571 (N k : ℕ) (hk : 285 ≤ k ∧ k ≤ 285) (he : Even N)
    (hlo : (18688:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    (190966491:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (54/8)) (Real.exp ((200:ℝ)/8)) /
      normalizingMass true N (Real.exp (54/8)) := by
  have hkval : k = 285 := by omega
  subst k
  have hs : (7106499600000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 25 3 27 (18688/256) 7106499600000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle54P3.middle_window_200 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 7106499600000000 (by norm_num) hs
  have hf : Next431Sifted54.sqrtFloor 285 ≤ (7106499600000000:ℝ) := by norm_num [Next431Sifted54.sqrtFloor]
  have h := Next431Ordinary54.ordinary_lower_of_middle 285 200 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted54.lowerBound]) h
end
end Section4.Next431Bands54P3
