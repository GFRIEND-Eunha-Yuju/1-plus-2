import Section4.Next321Ordinary
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321Bands
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness and numerical endpoint for original indices 321..321. -/
theorem band_321_321 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (15768:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (178450253:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((171:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (23697800000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 21 37 8 (15768/256) 23697800000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_171 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 23697800000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 171 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 23697800000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 322..325. -/
theorem band_322_325 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (15776:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (172542421:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((172:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (24079460000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 3 47 16 (15776/256) 24079460000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_172 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 24079460000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 172 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 24079460000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 326..329. -/
theorem band_326_329 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (15808:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (175261477:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((172:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (25628900000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 16 8 24 (15808/256) 25628900000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_172 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 25628900000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 172 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 25628900000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 330..332. -/
theorem band_330_332 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (15840:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (177825502:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((172:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (27284470000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 17 60 1 (15840/256) 27284470000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_172 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 27284470000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 172 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 27284470000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 333..337. -/
theorem band_333_337 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (15864:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (173105176:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((173:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (28598400000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 19 50 4 (15864/256) 28598400000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_173 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 28598400000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 173 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 28598400000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 338..342. -/
theorem band_338_342 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (15904:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (176009396:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((173:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (30921150000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 41 20 2 (15904/256) 30921150000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_173 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 30921150000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 173 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 30921150000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 343..344. -/
theorem band_343_344 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (15944:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (178693256:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((173:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (33430330000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 1 7 35 (15944/256) 33430330000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_173 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 33430330000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 173 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 33430330000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 345..348. -/
theorem band_345_348 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (15960:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (173233347:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((174:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (34479170000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 11 40 14 (15960/256) 34479170000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_174 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 34479170000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 174 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 34479170000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 349..351. -/
theorem band_349_351 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (15992:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (175212454:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((174:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (36712480000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 22 39 7 (15992/256) 36712480000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_174 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 36712480000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 174 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 36712480000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 352..354. -/
theorem band_352_354 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (16016:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (176616261:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((174:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (38480430000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 24 29 10 (16016/256) 38480430000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_174 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 38480430000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 174 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 38480430000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 355..355. -/
theorem band_355_355 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (16040:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (177939882:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((174:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (40310780000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 18 34 12 (16040/256) 40310780000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_174 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 40310780000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 174 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 40310780000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 356..357. -/
theorem band_356_357 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (16048:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (171973227:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((175:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (40960000000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 0 44 20 (16048/256) 40960000000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_175 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 40960000000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 175 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 40960000000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 358..359. -/
theorem band_358_359 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (16064:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (172824243:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((175:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (42252020000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 20 24 15 (16064/256) 42252020000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_175 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 42252020000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 175 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 42252020000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h

/-- Shared height witness and numerical endpoint for original indices 360..360. -/
theorem band_360_360 (N k : ℕ) (hk : 241 ≤ k ∧ k ≤ 246) (he : Even N)
    (hlo : (16080:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 63) :
    (173655748:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (46/8)) (Real.exp ((175:ℝ)/8)) /
      normalizingMass true N (Real.exp (46/8)) := by
  have hs : (43595650000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 13 5 28 (16080/256) 43595650000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next321Middle.middle_window_175 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 43595650000000 (by norm_num) hs
  have h := Next321Ordinary.ordinary_lower_of_middle k 175 hk he (by linarith) hhi
    (le_trans (by norm_num : (22621780000000:ℝ) ≤ 43595650000000) hs) _ hm
  exact lt_of_le_of_lt (by norm_num) h
end
end Section4.Next321Bands
