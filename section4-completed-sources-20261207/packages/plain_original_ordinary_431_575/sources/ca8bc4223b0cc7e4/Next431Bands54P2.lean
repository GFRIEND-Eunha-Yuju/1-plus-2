import Section4.Next431Ordinary54
import Section4.Next431Middle54P2
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands54P2
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices568..568. -/
theorem band_568_568 (N k : ℕ) (hk : 283 ≤ k ∧ k ≤ 283) (he : Even N)
    (hlo : (18544:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    (193524356:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (54/8)) (Real.exp ((198:ℝ)/8)) /
      normalizingMass true N (Real.exp (54/8)) := by
  have hkval : k = 283 := by omega
  subst k
  have hs : (5365227540000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 29 33 11 (18544/256) 5365227540000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle54P2.middle_window_198 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 5365227540000000 (by norm_num) hs
  have hf : Next431Sifted54.sqrtFloor 283 ≤ (5365227540000000:ℝ) := by norm_num [Next431Sifted54.sqrtFloor]
  have h := Next431Ordinary54.ordinary_lower_of_middle 283 198 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted54.lowerBound]) h

/-- Shared height witness for original indices569..569. -/
theorem band_569_569 (N k : ℕ) (hk : 284 ≤ k ∧ k ≤ 284) (he : Even N)
    (hlo : (18592:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    (190853847:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (54/8)) (Real.exp ((199:ℝ)/8)) /
      normalizingMass true N (Real.exp (54/8)) := by
  have hkval : k = 284 := by omega
  subst k
  have hs : (5891090000000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 25 28 16 (18592/256) 5891090000000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle54P2.middle_window_199 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 5891090000000000 (by norm_num) hs
  have hf : Next431Sifted54.sqrtFloor 284 ≤ (5891090000000000:ℝ) := by norm_num [Next431Sifted54.sqrtFloor]
  have h := Next431Ordinary54.ordinary_lower_of_middle 284 199 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted54.lowerBound]) h
end
end Section4.Next431Bands54P2
