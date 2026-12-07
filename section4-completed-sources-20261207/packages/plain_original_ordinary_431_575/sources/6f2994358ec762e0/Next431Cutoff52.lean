import Section4.Next361Euler
import Section4.Next361PrimeTable52
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Cutoff52
open scoped BigOperators Classical
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open RosserLogBins RosserDensityGap PlainPrimeBinData

def newPrimes : List ℕ := primes_52 ++ primes_51 ++ primes_50 ++ primes_49 ++ primes_48 ++ primes_47 ++ primes_46 ++ primes_45

theorem product_lower (N : ℕ) : Next361Euler.survival newPrimes *
    eulerProduct N (Real.exp (11/2)) ≤ eulerProduct N (Real.exp (52/8)) := by
  have hlist : completePrimes N (1/8) 52 =
      newPrimes.filter (fun p => decide (¬p ∣ N)) ++ completePrimes N (1/8) 44 := by
    rw [Next361PrimeTable52.complete_append, Next361PrimeTable51.complete_append, Next361PrimeTable50.complete_append, Next361PrimeTable49.complete_append, Next361PrimeTable48.complete_append, Next361PrimeTable47.complete_append, Next318PrimeTable.complete_append, PlainPrimeTable45.complete_append]
    simp only [newPrimes, List.filter_append, List.append_assoc]
  have h := Next361Euler.product_lower N 52 newPrimes (by decide +kernel) hlist
  norm_num only [Nat.cast_ofNat, show (1/8:ℝ)*52=52/8 by norm_num] at h
  simpa only [show (52/8:ℝ) = (13/2) by norm_num] using h

theorem survival_pos : 0 < Next361Euler.survival newPrimes := by
  norm_num [Next361Euler.survival, newPrimes, PlainPrimeBinData.primes_52, PlainPrimeBinData.primes_51, PlainPrimeBinData.primes_50, PlainPrimeBinData.primes_49, PlainPrimeBinData.primes_48, PlainPrimeBinData.primes_47, PlainPrimeBinData.primes_46, PlainPrimeBinData.primes_45, eulerVolume]

theorem all_square_deletion_lt {N : ℕ} (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ (1129/16)) :
    (squareDebit true N (Real.exp (52/8)) + deletionLoss true N) /
      normalizingMass true N (Real.exp (52/8)) < ((3583569:ℝ)/1000000000) := by
  have h := Next361Corrections.all_square_deletion_lt (H:=(1129/16)) (t:=(52/8))
    (by norm_num) (by norm_num) he hlo hhi survival_pos (product_lower N)
  exact lt_of_lt_of_le h (by norm_num [Next361Corrections.payment, Next361SquareCutoff.rowBudget,
    Next361Euler.survival, newPrimes, PlainPrimeBinData.primes_52, PlainPrimeBinData.primes_51, PlainPrimeBinData.primes_50, PlainPrimeBinData.primes_49, PlainPrimeBinData.primes_48, PlainPrimeBinData.primes_47, PlainPrimeBinData.primes_46, PlainPrimeBinData.primes_45, eulerVolume])
end
end Section4.Next431Cutoff52
