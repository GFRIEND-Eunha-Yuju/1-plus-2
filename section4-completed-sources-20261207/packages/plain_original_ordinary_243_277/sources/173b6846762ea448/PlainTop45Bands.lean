import Section4.PlainTop45OrdinaryWindows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainTop45Bands
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational PlainMiddleWindows45 PlainMiddleSource45
open PlainMiddleScaled45 PlainRows45Values PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

theorem sqrt_lower_band0 (N : ℕ) (hlo : 15402/256 ≤ Real.log (N:ℝ)) :
    (11598310000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 16 15 20 (15402/256) 11598310000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Shared numerical domain, not a modification of any printed budget. -/
theorem ordinary_lower_band0 {N : ℕ} (he : Even N)
    (hlo : 15402/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (180464517:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have h := PlainTop45OrdinaryWindows.ordinary_lower_167 he (by linarith) hhi 11598310000000
    (by norm_num) (sqrt_lower_band0 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band1 (N : ℕ) (hlo : 15406/256 ≤ Real.log (N:ℝ)) :
    (11688430000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 34 19 6 (15406/256) 11688430000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Shared numerical domain, not a modification of any printed budget. -/
theorem ordinary_lower_band1 {N : ℕ} (he : Even N)
    (hlo : 15406/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (174004956:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (168/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have h := PlainTop45OrdinaryWindows.ordinary_lower_168 he (by linarith) hhi 11688430000000
    (by norm_num) (sqrt_lower_band1 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band2 (N : ℕ) (hlo : 15456/256 ≤ Real.log (N:ℝ)) :
    (12887020000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 12 17 22 (15456/256) 12887020000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Shared numerical domain, not a modification of any printed budget. -/
theorem ordinary_lower_band2 {N : ℕ} (he : Even N)
    (hlo : 15456/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (177475578:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (168/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have h := PlainTop45OrdinaryWindows.ordinary_lower_168 he (by linarith) hhi 12887020000000
    (by norm_num) (sqrt_lower_band2 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band3 (N : ℕ) (hlo : 15496/256 ≤ Real.log (N:ℝ)) :
    (13931400000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 24 40 4 (15496/256) 13931400000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Shared numerical domain, not a modification of any printed budget. -/
theorem ordinary_lower_band3 {N : ℕ} (he : Even N)
    (hlo : 15496/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (173339466:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (169/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have h := PlainTop45OrdinaryWindows.ordinary_lower_169 he (by linarith) hhi 13931400000000
    (by norm_num) (sqrt_lower_band3 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band4 (N : ℕ) (hlo : 15536/256 ≤ Real.log (N:ℝ)) :
    (15066650000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 19 11 20 (15536/256) 15066650000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Shared numerical domain, not a modification of any printed budget. -/
theorem ordinary_lower_band4 {N : ℕ} (he : Even N)
    (hlo : 15536/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (175744334:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (169/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have h := PlainTop45OrdinaryWindows.ordinary_lower_169 he (by linarith) hhi 15066650000000
    (by norm_num) (sqrt_lower_band4 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band5 (N : ℕ) (hlo : 15568/256 ≤ Real.log (N:ℝ)) :
    (16033510000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 22 25 12 (15568/256) 16033510000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Shared numerical domain, not a modification of any printed budget. -/
theorem ordinary_lower_band5 {N : ℕ} (he : Even N)
    (hlo : 15568/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (177523964:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (169/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have h := PlainTop45OrdinaryWindows.ordinary_lower_169 he (by linarith) hhi 16033510000000
    (by norm_num) (sqrt_lower_band5 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band6 (N : ℕ) (hlo : 15592/256 ≤ Real.log (N:ℝ)) :
    (16805640000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 24 15 15 (15592/256) 16805640000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Shared numerical domain, not a modification of any printed budget. -/
theorem ordinary_lower_band6 {N : ℕ} (he : Even N)
    (hlo : 15592/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (172200655:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (170/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have h := PlainTop45OrdinaryWindows.ordinary_lower_170 he (by linarith) hhi 16805640000000
    (by norm_num) (sqrt_lower_band6 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band7 (N : ℕ) (hlo : 15608/256 ≤ Real.log (N:ℝ)) :
    (17337210000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 7 49 12 (15608/256) 17337210000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Shared numerical domain, not a modification of any printed budget. -/
theorem ordinary_lower_band7 {N : ℕ} (he : Even N)
    (hlo : 15608/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 61) :
    (173029387:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (45/8)) (Real.exp (170/8)) /
        normalizingMass true N (Real.exp (45/8)) := by
  have h := PlainTop45OrdinaryWindows.ordinary_lower_170 he (by linarith) hhi 17337210000000
    (by norm_num) (sqrt_lower_band7 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

end
end Section4.PlainTop45Bands
