import Section4.Next431Ordinary51
import Section4.Next431Middle51P1
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands51P1
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices517..518. -/
theorem band_517_518 (N k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265) (he : Even N)
    (hlo : (17376:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (180008978:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((188:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 265 := by omega
  subst k
  have hs : (548031700000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 9 14 30 (17376/256) 548031700000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P1.middle_window_188 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 548031700000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 265 ≤ (548031700000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 265 188 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices519..520. -/
theorem band_519_520 (N k : ℕ) (hk : 266 ≤ k ∧ k ≤ 266) (he : Even N)
    (hlo : (17408:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (194131566:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((186:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 266 := by omega
  subst k
  have hs : (583433200000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 10 66 7 (17408/256) 583433200000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P1.middle_window_186 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 583433200000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 266 ≤ (583433200000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 266 186 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices521..521. -/
theorem band_521_521 (N k : ℕ) (hk : 266 ≤ k ∧ k ≤ 266) (he : Even N)
    (hlo : (17440:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (196300587:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((186:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 266 := by omega
  subst k
  have hs : (620975410000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 23 27 15 (17440/256) 620975410000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P1.middle_window_186 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 620975410000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 266 ≤ (620975410000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 266 186 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices522..522. -/
theorem band_522_522 (N k : ℕ) (hk : 266 ≤ k ∧ k ≤ 266) (he : Even N)
    (hlo : (17456:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (191553934:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((187:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 266 := by omega
  subst k
  have hs : (640722650000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 16 8 28 (17456/256) 640722650000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P1.middle_window_187 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 640722650000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 266 ≤ (640722650000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 266 187 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices523..524. -/
theorem band_523_524 (N k : ℕ) (hk : 267 ≤ k ∧ k ≤ 267) (he : Even N)
    (hlo : (17472:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (192592770:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((187:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 267 := by omega
  subst k
  have hs : (660824650000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 26 41 7 (17472/256) 660824650000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P1.middle_window_187 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 660824650000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 267 ≤ (660824650000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 267 187 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices525..526. -/
theorem band_525_526 (N k : ℕ) (hk : 267 ≤ k ∧ k ≤ 267) (he : Even N)
    (hlo : (17504:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (194551174:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((187:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 267 := by omega
  subst k
  have hs : (703687440000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 0 94 2 (17504/256) 703687440000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P1.middle_window_187 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 703687440000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 267 ≤ (703687440000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 267 187 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h
end
end Section4.Next431Bands51P1
