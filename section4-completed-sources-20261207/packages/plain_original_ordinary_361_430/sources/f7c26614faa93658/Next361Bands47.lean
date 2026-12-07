import Section4.Next361Ordinary47
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Bands47
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- One height witness for original source indices 361..363. -/
theorem band_361_363 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16088:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (174255475:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((175:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (44286750000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 22 14 18 (16088/256) 44286750000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_175 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 44286750000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 175 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 44286750000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 364..366. -/
theorem band_364_366 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16112:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (176399617:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((175:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (46419460000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 24 4 21 (16112/256) 46419460000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_175 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 46419460000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 175 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 46419460000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 367..368. -/
theorem band_367_368 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16144:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (172606665:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((176:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (49410580000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 0 19 31 (16144/256) 49410580000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_176 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 49410580000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 176 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 49410580000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 369..370. -/
theorem band_369_370 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16176:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (175204529:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((176:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (52597940000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 38 17 6 (16176/256) 52597940000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_176 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 52597940000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 176 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 52597940000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 371..372. -/
theorem band_371_372 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16208:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (177642461:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((176:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (55987200000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 14 32 16 (16208/256) 55987200000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_176 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 55987200000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 176 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 55987200000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 373..375. -/
theorem band_373_375 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16240:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (173573464:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((177:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (59580010000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 17 46 8 (16240/256) 59580010000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_177 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 59580010000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 177 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 59580010000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 376..377. -/
theorem band_376_377 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16288:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (176822391:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((177:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (65456550000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 21 26 14 (16288/256) 65456550000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_177 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 65456550000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 177 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 65456550000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 378..378. -/
theorem band_378_378 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16320:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (178808728:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((177:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (69657030000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 24 40 6 (16320/256) 69657030000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_177 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 69657030000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 177 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 69657030000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 379..380. -/
theorem band_379_380 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16336:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (173494890:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((178:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (71894820000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 52 5 2 (16336/256) 71894820000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_178 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 71894820000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 178 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 71894820000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 381..382. -/
theorem band_381_382 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16368:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (175346459:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((178:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (76527500000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 28 20 12 (16368/256) 76527500000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_178 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 76527500000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 178 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 76527500000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 383..383. -/
theorem band_383_383 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16400:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (177085942:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((178:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (81458700000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 4 35 22 (16400/256) 81458700000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_178 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 81458700000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 178 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 81458700000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- One height witness for original source indices 384..384. -/
theorem band_384_384 (N k : ℕ) (hk : 246 ≤ k ∧ k ≤ 251) (he : Even N)
    (hlo : (16416:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (171621209:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (47/8)) (Real.exp ((179:ℝ)/8)) /
      normalizingMass true N (Real.exp (47/8)) := by
  have hs : (84028200000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 24 15 17 (16416/256) 84028200000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next361Middle47.middle_window_179 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 84028200000000 (by norm_num) hs
  have h := Next361Ordinary47.ordinary_lower_of_middle k 179 hk he (by linarith) hhi
    (le_trans (by norm_num : (44286750000000:ℝ) ≤ 84028200000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h
end
end Section4.Next361Bands47
