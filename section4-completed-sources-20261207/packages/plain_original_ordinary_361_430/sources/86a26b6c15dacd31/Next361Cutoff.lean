import Section4.Next361Euler
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Cutoff
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
theorem all_square_deletion_lt_47 {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1027/16)) :
    (squareDebit true N (Real.exp (47/8)) + deletionLoss true N) /
      normalizingMass true N (Real.exp (47/8)) < ((41063173:ℝ)/10000000000) := by
  have h := Next361Euler.correction47 (H:=(1027/16)) (by norm_num) he hlo hhi
  exact lt_of_lt_of_le h (by norm_num [Next361Corrections.payment, Next361SquareCutoff.rowBudget,
    Next361Euler.survival, Next361Euler.newPrimes47, Next361Euler.newPrimes48,
    PlainPrimeBinData.primes_48, PlainPrimeBinData.primes_47, PlainPrimeBinData.primes_46,
    PlainPrimeBinData.primes_45, RosserDensityGap.eulerVolume])

theorem all_square_deletion_lt_48 {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (261/4)) :
    (squareDebit true N (Real.exp (48/8)) + deletionLoss true N) /
      normalizingMass true N (Real.exp (48/8)) < ((8526669:ℝ)/2000000000) := by
  have h := Next361Euler.correction48 (H:=(261/4)) (by norm_num) he hlo hhi
  exact lt_of_lt_of_le h (by norm_num [Next361Corrections.payment, Next361SquareCutoff.rowBudget,
    Next361Euler.survival, Next361Euler.newPrimes47, Next361Euler.newPrimes48,
    PlainPrimeBinData.primes_48, PlainPrimeBinData.primes_47, PlainPrimeBinData.primes_46,
    PlainPrimeBinData.primes_45, RosserDensityGap.eulerVolume])

end
end Section4.Next361Cutoff
