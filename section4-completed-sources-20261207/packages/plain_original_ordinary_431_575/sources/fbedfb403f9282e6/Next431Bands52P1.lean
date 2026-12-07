import Section4.Next431Ordinary52
import Section4.Next431Middle52P1
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands52P1
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices538..538. -/
theorem band_538_538 (N k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270) (he : Even N)
    (hlo : (17712:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (194853942:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((189:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 270 := by omega
  subst k
  have hs : (1056300620000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 20 24 19 (17712/256) 1056300620000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P1.middle_window_189 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1056300620000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 270 ≤ (1056300620000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 270 189 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices539..540. -/
theorem band_539_540 (N k : ℕ) (hk : 271 ≤ k ∧ k ≤ 271) (he : Even N)
    (hlo : (17728:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (190211438:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((190:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 271 := by omega
  subst k
  have hs : (1089891370000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 13 5 32 (17728/256) 1089891370000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P1.middle_window_190 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1089891370000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 271 ≤ (1089891370000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 271 190 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices541..542. -/
theorem band_541_542 (N k : ℕ) (hk : 271 ≤ k ∧ k ≤ 271) (he : Even N)
    (hlo : (17760:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (192326585:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((190:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 271 := by omega
  subst k
  have hs : (1160295680000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 14 57 9 (17760/256) 1160295680000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P1.middle_window_190 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1160295680000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 271 ≤ (1160295680000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 271 190 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices543..543. -/
theorem band_543_543 (N k : ℕ) (hk : 271 ≤ k ∧ k ≤ 271) (he : Even N)
    (hlo : (17792:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (194306150:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((190:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 271 := by omega
  subst k
  have hs : (1234957280000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 27 18 17 (17792/256) 1234957280000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P1.middle_window_190 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1234957280000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 271 ≤ (1234957280000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 271 190 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices544..544. -/
theorem band_544_544 (N k : ℕ) (hk : 272 ≤ k ∧ k ≤ 272) (he : Even N)
    (hlo : (17808:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (195287670:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((190:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 272 := by omega
  subst k
  have hs : (1274019840000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 10 52 14 (17808/256) 1274019840000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P1.middle_window_190 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1274019840000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 272 ≤ (1274019840000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 272 190 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices545..546. -/
theorem band_545_546 (N k : ℕ) (hk : 272 ≤ k ∧ k ≤ 272) (he : Even N)
    (hlo : (17824:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (190522130:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((191:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 272 := by omega
  subst k
  have hs : (1314534130000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 3 33 27 (17824/256) 1314534130000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P1.middle_window_191 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1314534130000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 272 ≤ (1314534130000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 272 191 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices547..547. -/
theorem band_547_547 (N k : ℕ) (hk : 272 ≤ k ∧ k ≤ 272) (he : Even N)
    (hlo : (17856:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (192310049:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((191:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 272 := by omega
  subst k
  have hs : (1399449830000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 4 85 4 (17856/256) 1399449830000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P1.middle_window_191 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1399449830000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 272 ≤ (1399449830000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 272 191 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h
end
end Section4.Next431Bands52P1
