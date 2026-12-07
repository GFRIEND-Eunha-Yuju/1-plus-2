import Section4.Next431Ordinary53
import Section4.Next431Middle53P1
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands53P1
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices558..558. -/
theorem band_558_558 (N k : ℕ) (hk : 276 ≤ k ∧ k ≤ 276) (he : Even N)
    (hlo : (18064:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    (192978440:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (53/8)) (Real.exp ((193:ℝ)/8)) /
      normalizingMass true N (Real.exp (53/8)) := by
  have hkval : k = 276 := by omega
  subst k
  have hs : (2100705000000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 24 15 21 (18064/256) 2100705000000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle53P1.middle_window_193 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 2100705000000000 (by norm_num) hs
  have hf : Next431Sifted53.sqrtFloor 276 ≤ (2100705000000000:ℝ) := by norm_num [Next431Sifted53.sqrtFloor]
  have h := Next431Ordinary53.ordinary_lower_of_middle 276 193 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted53.lowerBound]) h

/-- Shared height witness for original indices559..559. -/
theorem band_559_559 (N k : ℕ) (hk : 276 ≤ k ∧ k ≤ 276) (he : Even N)
    (hlo : (18112:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    (190493897:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (53/8)) (Real.exp ((194:ℝ)/8)) /
      normalizingMass true N (Real.exp (53/8)) := by
  have hkval : k = 276 := by omega
  subst k
  have hs : (2307523920000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 18 48 11 (18112/256) 2307523920000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle53P1.middle_window_194 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 2307523920000000 (by norm_num) hs
  have hf : Next431Sifted53.sqrtFloor 276 ≤ (2307523920000000:ℝ) := by norm_num [Next431Sifted53.sqrtFloor]
  have h := Next431Ordinary53.ordinary_lower_of_middle 276 194 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted53.lowerBound]) h

/-- Shared height witness for original indices560..560. -/
theorem band_560_560 (N k : ℕ) (hk : 277 ≤ k ∧ k ≤ 277) (he : Even N)
    (hlo : (18160:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (575/8)) :
    (193402825:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (53/8)) (Real.exp ((194:ℝ)/8)) /
      normalizingMass true N (Real.exp (53/8)) := by
  have hkval : k = 277 := by omega
  subst k
  have hs : (2533691440000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 14 43 16 (18160/256) 2533691440000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle53P1.middle_window_194 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 2533691440000000 (by norm_num) hs
  have hf : Next431Sifted53.sqrtFloor 277 ≤ (2533691440000000:ℝ) := by norm_num [Next431Sifted53.sqrtFloor]
  have h := Next431Ordinary53.ordinary_lower_of_middle 277 194 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted53.lowerBound]) h
end
end Section4.Next431Bands53P1
