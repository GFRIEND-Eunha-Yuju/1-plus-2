import Section4.Next431Ordinary54
import Section4.Next431Middle54P1
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands54P1
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices565..565. -/
theorem band_565_565 (N k : ℕ) (hk : 281 ≤ k ∧ k ≤ 281) (he : Even N)
    (hlo : (18400:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    (190233183:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (54/8)) (Real.exp ((197:ℝ)/8)) /
      normalizingMass true N (Real.exp (54/8)) := by
  have hkval : k = 281 := by omega
  subst k
  have hs : (4050000000000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 8 26 28 (18400/256) 4050000000000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle54P1.middle_window_197 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 4050000000000000 (by norm_num) hs
  have hf : Next431Sifted54.sqrtFloor 281 ≤ (4050000000000000:ℝ) := by norm_num [Next431Sifted54.sqrtFloor]
  have h := Next431Ordinary54.ordinary_lower_of_middle 281 197 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted54.lowerBound]) h

/-- Shared height witness for original indices566..566. -/
theorem band_566_566 (N k : ℕ) (hk : 281 ≤ k ∧ k ≤ 281) (he : Even N)
    (hlo : (18448:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    (193280675:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (54/8)) (Real.exp ((197:ℝ)/8)) /
      normalizingMass true N (Real.exp (54/8)) := by
  have hkval : k = 281 := by omega
  subst k
  have hs : (4447624020000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 29 58 0 (18448/256) 4447624020000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle54P1.middle_window_197 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 4447624020000000 (by norm_num) hs
  have hf : Next431Sifted54.sqrtFloor 281 ≤ (4447624020000000:ℝ) := by norm_num [Next431Sifted54.sqrtFloor]
  have h := Next431Ordinary54.ordinary_lower_of_middle 281 197 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted54.lowerBound]) h

/-- Shared height witness for original indices567..567. -/
theorem band_567_567 (N k : ℕ) (hk : 282 ≤ k ∧ k ≤ 282) (he : Even N)
    (hlo : (18496:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (293/4)) :
    (190639477:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (54/8)) (Real.exp ((198:ℝ)/8)) /
      normalizingMass true N (Real.exp (54/8)) := by
  have hkval : k = 282 := by omega
  subst k
  have hs : (4884352540000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 35 0 21 (18496/256) 4884352540000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle54P1.middle_window_198 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 4884352540000000 (by norm_num) hs
  have hf : Next431Sifted54.sqrtFloor 282 ≤ (4884352540000000:ℝ) := by norm_num [Next431Sifted54.sqrtFloor]
  have h := Next431Ordinary54.ordinary_lower_of_middle 282 198 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted54.lowerBound]) h
end
end Section4.Next431Bands54P1
