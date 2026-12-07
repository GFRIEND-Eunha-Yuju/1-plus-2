import Section4.Next431Ordinary49
import Section4.Next431Middle49P1
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands49P1
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices431..432. -/
theorem band_431_432 (N k : ℕ) (hk : 255 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16704:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (177139719:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((181:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 255 := by omega
  subst k
  have hs : (147514960000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 2 84 3 (16704/256) 147514960000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_181 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 147514960000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 255 ≤ (147514960000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 255 181 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices433..435. -/
theorem band_433_435 (N k : ℕ) (hk : 255 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16712:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (177836173:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((181:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 255 := by omega
  subst k
  have hs : (149818160000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 23 2 24 (16712/256) 149818160000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_181 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 149818160000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 255 ≤ (149818160000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 255 181 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices436..438. -/
theorem band_436_438 (N k : ℕ) (hk : 255 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16724:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (178874469:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((181:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 255 := by omega
  subst k
  have hs : (153388570000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 13 69 2 (16724/256) 153388570000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_181 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 153388570000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 255 ≤ (153388570000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 255 181 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices439..442. -/
theorem band_439_442 (N k : ℕ) (hk : 256 ≤ k ∧ k ≤ 256) (he : Even N)
    (hlo : (16736:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (179900551:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((181:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 256 := by omega
  subst k
  have hs : (157007110000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 15 45 11 (16736/256) 157007110000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_181 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 157007110000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 256 ≤ (157007110000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 256 181 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices443..446. -/
theorem band_443_446 (N k : ℕ) (hk : 256 ≤ k ∧ k ≤ 256) (he : Even N)
    (hlo : (16752:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (181212384:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((181:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 256 := by omega
  subst k
  have hs : (162000000000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 8 26 24 (16752/256) 162000000000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_181 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 162000000000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 256 ≤ (162000000000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 256 181 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices447..448. -/
theorem band_447_448 (N k : ℕ) (hk : 256 ≤ k ∧ k ≤ 256) (he : Even N)
    (hlo : (16768:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (182483782:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((181:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 256 := by omega
  subst k
  have hs : (167151650000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 1 7 37 (16768/256) 167151650000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_181 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 167151650000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 256 ≤ (167151650000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 256 181 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices449..450. -/
theorem band_449_450 (N k : ℕ) (hk : 256 ≤ k ∧ k ≤ 256) (he : Even N)
    (hlo : (16784:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (177576351:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((182:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 256 := by omega
  subst k
  have hs : (172464800000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 9 78 1 (16784/256) 172464800000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_182 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 172464800000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 256 ≤ (172464800000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 256 182 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices451..453. -/
theorem band_451_453 (N k : ℕ) (hk : 257 ≤ k ∧ k ≤ 257) (he : Even N)
    (hlo : (16800:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (178819158:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((182:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 257 := by omega
  subst k
  have hs : (177934220000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 39 5 12 (16800/256) 177934220000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_182 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 177934220000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 257 ≤ (177934220000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 257 182 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices454..456. -/
theorem band_454_456 (N k : ℕ) (hk : 257 ≤ k ∧ k ≤ 257) (he : Even N)
    (hlo : (16824:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (180562342:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((182:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 257 := by omega
  subst k
  have hs : (186444170000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 6 11 32 (16824/256) 186444170000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_182 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 186444170000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 257 ≤ (186444170000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 257 182 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices457..459. -/
theorem band_457_459 (N k : ℕ) (hk : 257 ≤ k ∧ k ≤ 257) (he : Even N)
    (hlo : (16848:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (182236927:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((182:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 257 := by omega
  subst k
  have hs : (195422730000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 8 1 35 (16848/256) 195422730000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_182 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 195422730000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 257 ≤ (195422730000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 257 182 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices460..460. -/
theorem band_460_460 (N k : ℕ) (hk : 258 ≤ k ∧ k ≤ 258) (he : Even N)
    (hlo : (16872:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (183861536:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((182:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 258 := by omega
  subst k
  have hs : (204800000000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 0 44 22 (16872/256) 204800000000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_182 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 204800000000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 258 ≤ (204800000000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 258 182 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices461..463. -/
theorem band_461_463 (N k : ℕ) (hk : 258 ≤ k ∧ k ≤ 258) (he : Even N)
    (hlo : (16880:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (178298477:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((183:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 258 := by omega
  subst k
  have hs : (207963400000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 11 15 27 (16880/256) 207963400000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_183 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 207963400000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 258 ≤ (207963400000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 258 183 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices464..466. -/
theorem band_464_466 (N k : ℕ) (hk : 258 ≤ k ∧ k ≤ 258) (he : Even N)
    (hlo : (16904:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (179827965:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((183:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 258 := by omega
  subst k
  have hs : (217978270000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 13 5 30 (16904/256) 217978270000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_183 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 217978270000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 258 ≤ (217978270000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 258 183 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices467..467. -/
theorem band_467_467 (N k : ℕ) (hk : 258 ≤ k ∧ k ≤ 258) (he : Even N)
    (hlo : (16928:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (181282199:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((183:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 258 := by omega
  subst k
  have hs : (228437850000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 5 48 17 (16928/256) 228437850000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_183 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 228437850000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 258 ≤ (228437850000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 258 183 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices468..469. -/
theorem band_468_469 (N k : ℕ) (hk : 259 ≤ k ∧ k ≤ 259) (he : Even N)
    (hlo : (16936:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (181783310:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((183:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 259 := by omega
  subst k
  have hs : (232059130000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 14 57 7 (16936/256) 232059130000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_183 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 232059130000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 259 ≤ (232059130000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 259 183 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices470..472. -/
theorem band_470_472 (N k : ℕ) (hk : 259 ≤ k ∧ k ≤ 259) (he : Even N)
    (hlo : (16952:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (182702783:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((183:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 259 := by omega
  subst k
  have hs : (239438700000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 7 38 20 (16952/256) 239438700000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_183 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 239438700000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 259 ≤ (239438700000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 259 183 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices473..473. -/
theorem band_473_473 (N k : ℕ) (hk : 259 ≤ k ∧ k ≤ 259) (he : Even N)
    (hlo : (16968:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (183593918:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((183:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 259 := by omega
  subst k
  have hs : (247052940000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 0 19 33 (16968/256) 247052940000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_183 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 247052940000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 259 ≤ (247052940000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 259 183 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices474..477. -/
theorem band_474_477 (N k : ℕ) (hk : 259 ≤ k ∧ k ≤ 259) (he : Even N)
    (hlo : (16972:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (177806478:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((184:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 259 := by omega
  subst k
  have hs : (248972440000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 18 23 19 (16972/256) 248972440000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_184 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 248972440000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 259 ≤ (248972440000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 259 184 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices478..480. -/
theorem band_478_480 (N k : ℕ) (hk : 259 ≤ k ∧ k ≤ 259) (he : Even N)
    (hlo : (16988:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (178681360:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((184:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 259 := by omega
  subst k
  have hs : (256889850000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 11 4 32 (16988/256) 256889850000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_184 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 256889850000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 259 ≤ (256889850000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 259 184 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices481..482. -/
theorem band_481_482 (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) (he : Even N)
    (hlo : (17000:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (179337613:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((184:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 260 := by omega
  subst k
  have hs : (262906820000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 3 33 25 (17000/256) 262906820000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_184 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 262906820000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 260 ≤ (262906820000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 260 184 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices483..484. -/
theorem band_483_484 (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) (he : Even N)
    (hlo : (17008:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (179757107:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((184:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 260 := by omega
  subst k
  have hs : (267074520000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 12 42 15 (17008/256) 267074520000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_184 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 267074520000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 260 ≤ (267074520000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 260 184 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices485..485. -/
theorem band_485_485 (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) (he : Even N)
    (hlo : (17016:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (180170056:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((184:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 260 := by omega
  subst k
  have hs : (271308290000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 21 51 5 (17016/256) 271308290000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_184 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 271308290000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 260 ≤ (271308290000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 260 184 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h

/-- Shared height witness for original indices486..486. -/
theorem band_486_486 (N k : ℕ) (hk : 260 ≤ k ∧ k ≤ 260) (he : Even N)
    (hlo : (17020:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (133/2)) :
    (180375142:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (49/8)) (Real.exp ((184:ℝ)/8)) /
      normalizingMass true N (Real.exp (49/8)) := by
  have hkval : k = 260 := by omega
  subst k
  have hs : (273461220000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 49 2 7 (17020/256) 273461220000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle49P1.middle_window_184 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 273461220000000 (by norm_num) hs
  have hf : Next431Sifted49.sqrtFloor 260 ≤ (273461220000000:ℝ) := by norm_num [Next431Sifted49.sqrtFloor]
  have h := Next431Ordinary49.ordinary_lower_of_middle 260 184 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted49.lowerBound]) h
end
end Section4.Next431Bands49P1
