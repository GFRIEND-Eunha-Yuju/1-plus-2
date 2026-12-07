import Section4.Next431Ordinary55
import Section4.Next431Middle55P1
import Section4.PlainOrdinary167Upper61Bands
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Bands55P1
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Shared height witness for original indices572..572. -/
theorem band_572_572 (N k : ℕ) (hk : 286 ≤ k ∧ k ≤ 286) (he : Even N)
    (hlo : (18752:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2)) :
    (194118498:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (55/8)) (Real.exp ((200:ℝ)/8)) /
      normalizingMass true N (Real.exp (55/8)) := by
  have hkval : k = 286 := by omega
  subst k
  have hs : (8054388170000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 12 17 30 (18752/256) 8054388170000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle55P1.middle_window_200 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 8054388170000000 (by norm_num) hs
  have hf : Next431Sifted55.sqrtFloor 286 ≤ (8054388170000000:ℝ) := by norm_num [Next431Sifted55.sqrtFloor]
  have h := Next431Ordinary55.ordinary_lower_of_middle 286 200 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted55.lowerBound]) h

/-- Shared height witness for original indices573..573. -/
theorem band_573_573 (N k : ℕ) (hk : 287 ≤ k ∧ k ≤ 287) (he : Even N)
    (hlo : (18816:ℝ)/256 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (149/2)) :
    (192480200:ℝ)/1000000000 < ordinaryPrimeSum true N (Real.exp (55/8)) (Real.exp ((201:ℝ)/8)) /
      normalizingMass true N (Real.exp (55/8)) := by
  have hkval : k = 287 := by omega
  subst k
  have hs : (9126437390000000:ℝ) ≤ Real.sqrt N :=
    PlainOrdinary167Upper61Bands.sqrt_lower_from_three_powers N 26 30 15 (18816/256) 9126437390000000 hlo
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := Next431Middle55P1.middle_window_201 (by linarith : 237/4 ≤ Real.log (N:ℝ)) hhi 9126437390000000 (by norm_num) hs
  have hf : Next431Sifted55.sqrtFloor 287 ≤ (9126437390000000:ℝ) := by norm_num [Next431Sifted55.sqrtFloor]
  have h := Next431Ordinary55.ordinary_lower_of_middle 287 201 (by omega) he (by linarith) hhi
    (hf.trans hs) _ hm
  exact lt_of_le_of_lt (by norm_num [Next431Sifted55.lowerBound]) h
end
end Section4.Next431Bands55P1
