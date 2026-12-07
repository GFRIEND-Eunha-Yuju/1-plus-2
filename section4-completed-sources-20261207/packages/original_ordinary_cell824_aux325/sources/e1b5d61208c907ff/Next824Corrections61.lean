import Section4.Next785Cutoff61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next824Corrections61
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Same source debit and cutoff; only certified height is specialized to original824. -/
theorem all_square_deletion_lt {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (2623/32)) :
    (squareDebit true N (Real.exp (61/8)) + deletionLoss true N) /
      normalizingMass true N (Real.exp (61/8)) < ((1493977:ℝ)/500000000) := by
  have h := Next785Corrections.all_square_deletion_lt (H:=(2623/32)) (z:=61)
    (by norm_num) (by norm_num) he hlo hhi Next785Cutoff61.survival_pos (Next785Cutoff61.product_lower N)
  exact lt_of_lt_of_le h (by norm_num (config := { maxSteps := 2000000 }) [Next785Corrections.payment, Next785TailHeight.coefficient, Next785Wheel.tailBound, Next576SquareFinite.rowBudget,
    Next361Euler.survival, Next785Cutoff61.newPrimes, PlainPrimeBinData.primes_61, PlainPrimeBinData.primes_60, PlainPrimeBinData.primes_59, PlainPrimeBinData.primes_58, PlainPrimeBinData.primes_57, PlainPrimeBinData.primes_56, PlainPrimeBinData.primes_55, PlainPrimeBinData.primes_54, PlainPrimeBinData.primes_53, PlainPrimeBinData.primes_52, PlainPrimeBinData.primes_51, PlainPrimeBinData.primes_50, PlainPrimeBinData.primes_49, PlainPrimeBinData.primes_48, PlainPrimeBinData.primes_47, PlainPrimeBinData.primes_46, PlainPrimeBinData.primes_45, RosserDensityGap.eulerVolume])

end
end Section4.Next824Corrections61
