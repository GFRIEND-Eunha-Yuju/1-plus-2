import Section4.Next431Ordinary52
import Section4.Next431Middle52P2
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands52P2
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices548..548. -/
theorem band_548_548 (N k : ℕ) (hk : 273 ≤ k ∧ k ≤ 273) (he : Even N)
    (hlo : (17872:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (193163472:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((191:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 273 := by omega
  subst k
  have hs : (1443830910000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 34 12 15 (17872/256) 1443830910000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P2.middle_window_191 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1443830910000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 273 ≤ (1443830910000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 273 191 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices549..549. -/
theorem band_549_549 (N k : ℕ) (hk : 273 ≤ k ∧ k ≤ 273) (he : Even N)
    (hlo : (17888:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (194240669:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((191:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 273 := by omega
  subst k
  have hs : (1489500280000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 17 46 12 (17888/256) 1489500280000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P2.middle_window_191 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1489500280000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 273 ≤ (1489500280000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 273 191 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices550..550. -/
theorem band_550_550 (N k : ℕ) (hk : 273 ≤ k ∧ k ≤ 273) (he : Even N)
    (hlo : (17904:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (195290267:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((191:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 273 := by omega
  subst k
  have hs : (1536866940000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 10 27 25 (17904/256) 1536866940000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P2.middle_window_191 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1536866940000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 273 ≤ (1536866940000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 273 191 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices551..551. -/
theorem band_551_551 (N k : ℕ) (hk : 273 ≤ k ∧ k ≤ 273) (he : Even N)
    (hlo : (17920:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (190690055:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((192:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 273 := by omega
  subst k
  have hs : (1585979170000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 28 45 5 (17920/256) 1585979170000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P2.middle_window_192 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1585979170000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 273 ≤ (1585979170000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 273 192 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices552..552. -/
theorem band_552_552 (N k : ℕ) (hk : 274 ≤ k ∧ k ≤ 274) (he : Even N)
    (hlo : (17936:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (191716385:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((192:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 274 := by omega
  subst k
  have hs : (1636144790000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 11 79 2 (17936/256) 1636144790000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P2.middle_window_192 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1636144790000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 274 ≤ (1636144790000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 274 192 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices553..553. -/
theorem band_553_553 (N k : ℕ) (hk : 274 ≤ k ∧ k ≤ 274) (he : Even N)
    (hlo : (17952:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (192687720:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((192:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 274 := by omega
  subst k
  have hs : (1688174790000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 4 60 15 (17952/256) 1688174790000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P2.middle_window_192 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1688174790000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 274 ≤ (1688174790000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 274 192 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices554..554. -/
theorem band_554_554 (N k : ℕ) (hk : 274 ≤ k ∧ k ≤ 274) (he : Even N)
    (hlo : (17968:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (193621749:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((192:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 274 := by omega
  subst k
  have hs : (1741425860000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 24 40 10 (17968/256) 1741425860000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P2.middle_window_192 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1741425860000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 274 ≤ (1741425860000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 274 192 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices555..555. -/
theorem band_555_555 (N k : ℕ) (hk : 274 ≤ k ∧ k ≤ 274) (he : Even N)
    (hlo : (17984:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (194534361:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((192:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 274 := by omega
  subst k
  have hs : (1796803840000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 17 21 23 (17984/256) 1796803840000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P2.middle_window_192 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1796803840000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 274 ≤ (1796803840000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 274 192 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices556..556. -/
theorem band_556_556 (N k : ℕ) (hk : 275 ≤ k ∧ k ≤ 275) (he : Even N)
    (hlo : (18000:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (195451001:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((192:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 275 := by omega
  subst k
  have hs : (1854222640000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 35 39 3 (18000/256) 1854222640000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P2.middle_window_192 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1854222640000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 275 ≤ (1854222640000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 275 192 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h

/-- Shared height witness for original indices557..557. -/
theorem band_557_557 (N k : ℕ) (hk : 275 ≤ k ∧ k ≤ 275) (he : Even N)
    (hlo : (18016:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (190741065:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (52/8)) (Real.exp ((193:ℝ)/8)) /
      normalizingMass true N (Real.exp (52/8)) := by
  have hkval : k = 275 := by omega
  subst k
  have hs : (1912872980000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 18 73 0 (18016/256) 1912872980000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle52P2.middle_window_193 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 1912872980000000 (by norm_num) hs
  have hf : Next431Sifted52.sqrtFloor 275 ≤ (1912872980000000:ℝ) := by norm_num [Next431Sifted52.sqrtFloor]
  have h := Next431Ordinary52.ordinary_lower_of_middle 275 193 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted52.lowerBound]) h
end
end Section4.Next431Bands52P2
