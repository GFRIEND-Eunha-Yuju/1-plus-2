import Section4.PlainMiddle167
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.PlainOrdinary167Bands
open scoped BigOperators Classical
open PlainMiddleWindows PlainMiddleNumeric PlainMiddleSource PlainMiddleCertificate
open PlainPsiWindowRational PlainFoldTableCertificate
noncomputable section

theorem sqrt_lower_band0 (N : ℕ) (hlo : 15316/256 ≤ Real.log (N:ℝ)) :
    (9772000000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary166Bands.sqrt_lower_from_powers N 33 34 (15316/256) 9772000000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Shared interval bound, independent of printed cell targets. -/
theorem ordinary_lower_band0 {N : ℕ} (he : Even N)
    (hlo : 15316/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    (173568000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle167.ordinary_lower_of_sqrt he (by linarith) hhi 9772000000000
    (by norm_num) (sqrt_lower_band0 N hlo)
  exact lt_of_le_of_lt (by norm_num) h

theorem sqrt_lower_band1 (N : ℕ) (hlo : 15344/256 ≤ Real.log (N:ℝ)) :
    (10295000000000:ℝ) ≤ Real.sqrt N := by
  exact PlainOrdinary166Bands.sqrt_lower_from_powers N 23 50 (15344/256) 10295000000000 hlo
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Shared interval bound, independent of printed cell targets. -/
theorem ordinary_lower_band1 {N : ℕ} (he : Even N)
    (hlo : 15344/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ 60) :
    (175063000:ℝ)/1000000000 <
      ordinaryPrimeSum true N (Real.exp (11/2)) (Real.exp (167/8)) /
        normalizingMass true N (Real.exp (11/2)) := by
  have h := PlainMiddle167.ordinary_lower_of_sqrt he (by linarith) hhi 10295000000000
    (by norm_num) (sqrt_lower_band1 N hlo)
  exact lt_of_le_of_lt (by norm_num) h
end
end Section4.PlainOrdinary167Bands
