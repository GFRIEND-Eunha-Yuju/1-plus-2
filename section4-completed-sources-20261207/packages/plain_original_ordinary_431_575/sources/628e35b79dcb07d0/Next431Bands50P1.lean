import Section4.Next431Ordinary50
import Section4.Next431Middle50P1
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands50P1
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices487..488. -/
theorem band_487_488 (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) (he : Even N)
    (hlo : (17024:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (180565088:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((184:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 260 := by omega
  subst k
  have hs : (275567590000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 5 23 28 (17024/256) 275567590000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_184 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 275567590000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 260 ≤ (275567590000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 260 184 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices489..491. -/
theorem band_489_491 (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) (he : Even N)
    (hlo : (17040:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (181932384:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((184:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 260 := by omega
  subst k
  have hs : (284259980000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 25 3 23 (17040/256) 284259980000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_184 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 284259980000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 260 ≤ (284259980000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 260 184 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices492..495. -/
theorem band_492_495 (N k : ℕ) (hk : 261 ≤ k ∧ k ≤ 261) (he : Even N)
    (hlo : (17064:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (177864128:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((185:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 261 := by omega
  subst k
  have hs : (297900050000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 17 46 10 (17064/256) 297900050000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_185 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 297900050000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 261 ≤ (297900050000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 261 185 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices496..499. -/
theorem band_496_499 (N k : ℕ) (hk : 261 ≤ k ∧ k ≤ 261) (he : Even N)
    (hlo : (17096:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (180429587:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((185:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 261 := by omega
  subst k
  have hs : (317195830000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 28 45 3 (17096/256) 317195830000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_185 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 317195830000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 261 ≤ (317195830000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 261 185 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices500..500. -/
theorem band_500_500 (N k : ℕ) (hk : 261 ≤ k ∧ k ≤ 261) (he : Even N)
    (hlo : (17128:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (182827251:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((185:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 261 := by omega
  subst k
  have hs : (337634950000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 4 60 13 (17128/256) 337634950000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_185 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 337634950000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 261 ≤ (337634950000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 261 185 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices501..503. -/
theorem band_501_503 (N k : ℕ) (hk : 262 ≤ k ∧ k ≤ 262) (he : Even N)
    (hlo : (17136:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (183442054:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((185:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 262 := by omega
  subst k
  have hs : (342987270000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 13 69 3 (17136/256) 342987270000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_185 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 342987270000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 262 ≤ (342987270000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 262 185 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices504..505. -/
theorem band_504_505 (N k : ℕ) (hk : 262 ≤ k ∧ k ≤ 262) (he : Even N)
    (hlo : (17168:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (179670209:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((186:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 262 := by omega
  subst k
  have hs : (365057490000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 26 30 11 (17168/256) 365057490000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_186 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 365057490000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 262 ≤ (365057490000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 262 186 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices506..508. -/
theorem band_506_508 (N k : ℕ) (hk : 263 ≤ k ∧ k ≤ 263) (he : Even N)
    (hlo : (17200:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (181828518:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((186:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 263 := by omega
  subst k
  have hs : (388580670000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 2 45 21 (17200/256) 388580670000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_186 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 388580670000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 263 ≤ (388580670000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 263 186 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices509..509. -/
theorem band_509_509 (N k : ℕ) (hk : 263 ≤ k ∧ k ≤ 263) (he : Even N)
    (hlo : (17248:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (178852715:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((187:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 263 := by omega
  subst k
  have hs : (426801230000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 33 24 9 (17248/256) 426801230000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_187 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 426801230000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 263 ≤ (426801230000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 263 187 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices510..511. -/
theorem band_510_511 (N k : ℕ) (hk : 264 ≤ k ∧ k ≤ 264) (he : Even N)
    (hlo : (17264:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (179823198:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((187:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 264 := by omega
  subst k
  have hs : (440373670000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 26 5 22 (17264/256) 440373670000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_187 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 440373670000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 264 ≤ (440373670000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 264 187 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices512..513. -/
theorem band_512_513 (N k : ℕ) (hk : 264 ≤ k ∧ k ≤ 264) (he : Even N)
    (hlo : (17296:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (181617114:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((187:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 264 := by omega
  subst k
  have hs : (468750000000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 2 20 32 (17296/256) 468750000000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_187 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 468750000000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 264 ≤ (468750000000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 264 187 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices514..514. -/
theorem band_514_514 (N k : ℕ) (hk : 264 ≤ k ∧ k ≤ 264) (he : Even N)
    (hlo : (17328:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (183306379:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((187:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 264 := by omega
  subst k
  have hs : (499030100000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 3 72 9 (17328/256) 499030100000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_187 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 499030100000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 264 ≤ (499030100000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 264 187 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h

/-- Shared height witness for original indices515..516. -/
theorem band_515_516 (N k : ℕ) (hk : 265 ≤ k ∧ k ≤ 265) (he : Even N)
    (hlo : (17344:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (543/8)) :
    (178263496:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (50/8)) (Real.exp ((188:ℝ)/8)) /
      normalizingMass true N (Real.exp (50/8)) := by
  have hkval : k = 265 := by omega
  subst k
  have hs : (514771290000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 23 52 4 (17344/256) 514771290000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle50P1.middle_window_188 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 514771290000000 (by norm_num) hs
  have hf : Next431Sifted50.sqrtFloor 265 ≤ (514771290000000:ℝ) := by norm_num [Next431Sifted50.sqrtFloor]
  have h := Next431Ordinary50.ordinary_lower_of_middle 265 188 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted50.lowerBound]) h
end
end Section4.Next431Bands50P1
