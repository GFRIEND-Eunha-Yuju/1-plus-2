import Section4.Next431Ordinary51
import Section4.Next431Middle51P2
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands51P2
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices527..527. -/
theorem band_527_527 (N k : ℕ) (hk : 268 ≤ k ∧ k ≤ 268) (he : Even N)
    (hlo : (17536:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (196391522:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((187:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 268 := by omega
  subst k
  have hs : (749090830000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 23 2 26 (17536/256) 749090830000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P2.middle_window_187 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 749090830000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 268 ≤ (749090830000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 268 187 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices528..529. -/
theorem band_528_529 (N k : ℕ) (hk : 268 ≤ k ∧ k ≤ 268) (he : Even N)
    (hlo : (17552:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (191703567:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((188:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 268 := by omega
  subst k
  have hs : (772785090000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 6 36 23 (17552/256) 772785090000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P2.middle_window_188 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 772785090000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 268 ≤ (772785090000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 268 188 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices530..530. -/
theorem band_530_530 (N k : ℕ) (hk : 268 ≤ k ∧ k ≤ 268) (he : Even N)
    (hlo : (17584:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (193734470:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((188:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 268 := by omega
  subst k
  have hs : (822705120000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 7 88 0 (17584/256) 822705120000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P2.middle_window_188 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 822705120000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 268 ≤ (822705120000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 268 188 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices531..532. -/
theorem band_531_532 (N k : ℕ) (hk : 269 ≤ k ∧ k ≤ 269) (he : Even N)
    (hlo : (17600:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (194730542:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((188:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 269 := by omega
  subst k
  have hs : (848867440000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 0 69 13 (17600/256) 848867440000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P2.middle_window_188 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 848867440000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 269 ≤ (848867440000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 269 188 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices533..533. -/
theorem band_533_533 (N k : ℕ) (hk : 269 ≤ k ∧ k ≤ 269) (he : Even N)
    (hlo : (17632:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (196572682:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((188:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 269 := by omega
  subst k
  have hs : (903489550000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 13 30 21 (17632/256) 903489550000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P2.middle_window_188 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 903489550000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 269 ≤ (903489550000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 269 188 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices534..534. -/
theorem band_534_534 (N k : ℕ) (hk : 269 ≤ k ∧ k ≤ 269) (he : Even N)
    (hlo : (17648:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (191790247:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((189:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 269 := by omega
  subst k
  have hs : (932361530000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 31 48 1 (17648/256) 932361530000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P2.middle_window_189 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 932361530000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 269 ≤ (932361530000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 269 189 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices535..535. -/
theorem band_535_535 (N k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270) (he : Even N)
    (hlo : (17664:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (192668762:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((189:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 270 := by omega
  subst k
  have hs : (961468300000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 16 44 13 (17664/256) 961468300000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P2.middle_window_189 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 961468300000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 270 ≤ (961468300000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 270 189 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices536..536. -/
theorem band_536_536 (N k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270) (he : Even N)
    (hlo : (17680:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (193521386:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((189:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 270 := by omega
  subst k
  have hs : (992440040000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 7 63 11 (17680/256) 992440040000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P2.middle_window_189 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 992440040000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 270 ≤ (992440040000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 270 189 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h

/-- Shared height witness for original indices537..537. -/
theorem band_537_537 (N k : ℕ) (hk : 270 ≤ k ∧ k ≤ 270) (he : Even N)
    (hlo : (17696:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    (194337149:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (51/8)) (Real.exp ((189:ℝ)/8)) /
      normalizingMass true N (Real.exp (51/8)) := by
  have hkval : k = 270 := by omega
  subst k
  have hs : (1024000000000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 0 44 24 (17696/256) 1024000000000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle51P2.middle_window_189 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1024000000000000 (by norm_num) hs
  have hf : Next431Sifted51.sqrtFloor 270 ≤ (1024000000000000:ℝ) := by norm_num [Next431Sifted51.sqrtFloor]
  have h := Next431Ordinary51.ordinary_lower_of_middle 270 189 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted51.lowerBound]) h
end
end Section4.Next431Bands51P2
