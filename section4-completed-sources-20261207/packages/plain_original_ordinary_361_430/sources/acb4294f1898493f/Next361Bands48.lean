import Section4.Next361Ordinary48
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Bands48
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- One height witness for original source indices 385..386. -/
theorem band_385_386 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16432:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (172161529:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((179:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (86686070000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 7 49 14 (16432/256) 86686070000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_179 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 86686070000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 179 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 86686070000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 387..388. -/
theorem band_387_388 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16464:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (174906263:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((179:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (92300950000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 18 48 7 (16464/256) 92300950000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_179 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 92300950000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 179 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 92300950000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 389..389. -/
theorem band_389_389 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16496:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (177478026:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((179:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (98264700000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 4 10 33 (16496/256) 98264700000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_179 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 98264700000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 179 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 98264700000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 390..391. -/
theorem band_390_391 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16512:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (172404355:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((180:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (101347650000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 14 43 12 (16512/256) 101347650000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_180 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 101347650000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 180 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 101347650000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 392..393. -/
theorem band_392_393 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16544:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (174803750:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((180:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (107912210000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 25 42 5 (16544/256) 107912210000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_180 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 107912210000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 180 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 107912210000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 394..395. -/
theorem band_394_395 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16576:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (177051933:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((180:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (114884630000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 11 4 31 (16576/256) 114884630000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_180 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 114884630000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 180 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 114884630000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 396..397. -/
theorem band_396_397 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16608:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (172939260:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((181:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (122295570000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 49 2 6 (16608/256) 122295570000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_181 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 122295570000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 181 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 122295570000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 398..398. -/
theorem band_398_398 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16640:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (174949404:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((181:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (130175920000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 25 17 16 (16640/256) 130175920000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_181 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 130175920000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 181 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 130175920000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 399..414. -/
theorem band_399_414 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16656:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (169701389:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((182:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (134293480000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 8 51 13 (16656/256) 134293480000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_182 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 134293480000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 182 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 134293480000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 415..422. -/
theorem band_415_422 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16672:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (176837863:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((181:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (138564060000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 1 32 26 (16672/256) 138564060000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_181 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 138564060000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 181 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 138564060000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 423..430. -/
theorem band_423_430 (N k : ℕ) (hk : 251 ≤ k ∧ k ≤ 255) (he : Even N)
    (hlo : (16688:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (171561892:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (48/8)) (Real.exp ((182:ℝ)/8)) /
      normalizingMass true N (Real.exp (48/8)) := by
  have hs : (142934870000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 21 12 21 (16688/256) 142934870000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle48.middle_window_182 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 142934870000000 (by norm_num) hs
  have h := Next361Ordinary48.ordinary_lower_of_middle k 182 hk he (by linarith) hhi
    (le_trans (by norm_num : (86686070000000:ℝ) ≤ 142934870000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h
end
end Section4.Next361Bands48
