import Section4.Next431Ordinary53
import Section4.Next431Middle53P2
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands53P2
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices561..561. -/
theorem band_561_561 (N k : ℕ) (hk : 278 ≤ k ∧ k ≤ 278) (he : Even N)
    (hlo : (18208:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    (190155853:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (53/8)) (Real.exp ((195:ℝ)/8)) /
      normalizingMass true N (Real.exp (53/8)) := by
  have hkval : k = 278 := by omega
  subst k
  have hs : (2783138800000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 8 76 6 (18208/256) 2783138800000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle53P2.middle_window_195 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 2783138800000000 (by norm_num) hs
  have hf : Next431Sifted53.sqrtFloor 278 ≤ (2783138800000000:ℝ) := by norm_num [Next431Sifted53.sqrtFloor]
  have h := Next431Ordinary53.ordinary_lower_of_middle 278 195 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted53.lowerBound]) h

/-- Shared height witness for original indices562..562. -/
theorem band_562_562 (N k : ℕ) (hk : 278 ≤ k ∧ k ≤ 278) (he : Even N)
    (hlo : (18256:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    (193395371:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (53/8)) (Real.exp ((195:ℝ)/8)) /
      normalizingMass true N (Real.exp (53/8)) := by
  have hkval : k = 278 := by omega
  subst k
  have hs : (3056425410000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 14 18 27 (18256/256) 3056425410000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle53P2.middle_window_195 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 3056425410000000 (by norm_num) hs
  have hf : Next431Sifted53.sqrtFloor 278 ≤ (3056425410000000:ℝ) := by norm_num [Next431Sifted53.sqrtFloor]
  have h := Next431Ordinary53.ordinary_lower_of_middle 278 195 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted53.lowerBound]) h

/-- Shared height witness for original indices563..563. -/
theorem band_563_563 (N k : ℕ) (hk : 279 ≤ k ∧ k ≤ 279) (he : Even N)
    (hlo : (18304:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    (190908858:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (53/8)) (Real.exp ((196:ℝ)/8)) /
      normalizingMass true N (Real.exp (53/8)) := by
  have hkval : k = 279 := by omega
  subst k
  have hs : (3357337060000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 8 51 17 (18304/256) 3357337060000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle53P2.middle_window_196 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 3357337060000000 (by norm_num) hs
  have hf : Next431Sifted53.sqrtFloor 279 ≤ (3357337060000000:ℝ) := by norm_num [Next431Sifted53.sqrtFloor]
  have h := Next431Ordinary53.ordinary_lower_of_middle 279 196 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted53.lowerBound]) h

/-- Shared height witness for original indices564..564. -/
theorem band_564_564 (N k : ℕ) (hk : 280 ≤ k ∧ k ≤ 280) (he : Even N)
    (hlo : (18352:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    (193671328:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (53/8)) (Real.exp ((196:ℝ)/8)) /
      normalizingMass true N (Real.exp (53/8)) := by
  have hkval : k = 280 := by omega
  subst k
  have hs : (3687562690000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 39 30 5 (18352/256) 3687562690000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle53P2.middle_window_196 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 3687562690000000 (by norm_num) hs
  have hf : Next431Sifted53.sqrtFloor 280 ≤ (3687562690000000:ℝ) := by norm_num [Next431Sifted53.sqrtFloor]
  have h := Next431Ordinary53.ordinary_lower_of_middle 280 196 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted53.lowerBound]) h
end
end Section4.Next431Bands53P2
