import Section4.PlainNumeric45
import Section4.Next361PrimeTable51
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65596
namespace Section4.Next431Numeric51
open scoped BigOperators Classical
open RosserLogBins RosserArithmetic OrdinaryLowerParametric OrdinaryLowerNumerical
open PlainActualAmplitude44 PlainFold44 RemovedPrimePowers PlainNumeric60
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open PlainNumeric45
lemma omega_outer_prod_le (N r : ℕ) (hr : r.Prime) :
    omega (r*(completePrimes N (1/8) 51).prod) ≤ 106 := by
  have hp := complete_prime N (1/8) 51
  have hprod : 0 < (completePrimes N (1/8) 51).prod :=
    List.prod_pos (fun p h => (hp p h).pos)
  have ho := omega_prime_prod_le_length _ hp
  have h := omega_mul_le hr.pos hprod
  have hone : omega r = 1 := by simp [omega, hr.primeFactors]
  rw [hone] at h
  have hl := Next361PrimeTable51.complete_length N
  omega

lemma omega_N_le_101 (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) : (omega N : ℝ) ≤ 101 := by
  have hn := positive_N N (by linarith)
  have h := omega_mul_log_two_le hn
  have h2 : (69/100:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hw : (0:ℝ) ≤ omega N := by positivity
  nlinarith

lemma input_loss_le_3581 (N r : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (hr : r.Prime) :
    PlainSignedSource.inputLoss N (r*(completePrimes N (1/8) 51).prod) ≤ 3581 := by
  have hn := positive_N N (by linarith)
  have hp : 0 < (completePrimes N (1/8) 51).prod :=
    List.prod_pos (fun p h => (complete_prime N (1/8) 51 p h).pos)
  have hm := omega_mul_le hn (Nat.mul_pos hr.pos hp)
  have ho := Next431Numeric51.omega_outer_prod_le N r hr
  have hn87 := omega_N_le_101 N hlo hhi
  have hm' : (omega (N*(r*(completePrimes N (1/8) 51).prod)) : ℝ) ≤ 207 := by
    have hmR : (omega (N*(r*(completePrimes N (1/8) 51).prod)):ℝ) ≤
        (omega N:ℝ) + omega (r*(completePrimes N (1/8) 51).prod) := by exact_mod_cast hm
    have hoR : (omega (r*(completePrimes N (1/8) 51).prod):ℝ) ≤ 106 := by exact_mod_cast ho
    linarith
  have hx := mul_le_mul hhi hm' (by positivity) (by norm_num : (0:ℝ) ≤ (1107/16))
  norm_num [PlainSignedSource.inputLoss, shapeCap]
  linarith

lemma external_deletion_le_1834 (N r : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (hr : r.Prime) :
    shapeCap true * (Real.log N * (omega (r*(completePrimes N (1/8) 51).prod):ℝ)) ≤ 1834 := by
  have ho : (omega (r*(completePrimes N (1/8) 51).prod):ℝ) ≤ 106 := by
    exact_mod_cast Next431Numeric51.omega_outer_prod_le N r hr
  have h := mul_le_mul hhi ho (by positivity) (by norm_num : (0:ℝ) ≤ (1107/16))
  norm_num [shapeCap]
  linarith


lemma restriction_le (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) :
    restrictionLoss N (completePrimes N (1/8) 51) ≤ 3581 := by
  have hn := positive_N N (by linarith)
  have hp := List.prod_pos (fun p hp => (complete_prime N (1/8) 51 p hp).pos)
  have hm := omega_mul_le hn hp
  have ho := omega_prime_prod_le_length _ (complete_prime N (1/8) 51)
  have hl := Next361PrimeTable51.complete_length N
  have hnat : omega (N*(completePrimes N (1/8) 51).prod) ≤ omega N + 105 := by omega
  have hw : (omega (N*(completePrimes N (1/8) 51).prod):ℝ) ≤ 206 := by
    have hh : (omega (N*(completePrimes N (1/8) 51).prod):ℝ) ≤ (omega N:ℝ)+105 := by exact_mod_cast hnat
    linarith [omega_N_le_101 N hlo hhi]
  have hm := mul_le_mul hhi hw (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ (1107/16))
  norm_num [restrictionLoss,shapeCap]
  linarith

lemma volume_lower (N : ℕ) : (231929/2000000:ℝ) ≤ eulerProduct N (Real.exp (51/8)) := by
  have ht : oddPrimesUpTo (Real.exp (51/8)) = Next361PrimeTable51.primes.toFinset := by
    rw [← Next361PrimeTable51.complete_table]
    ext p
    simp only [List.mem_toFinset, mem_completeOddPrimes, mem_oddPrimesUpTo]
    norm_num
  have he := allOddPrimeProduct_le_eulerProduct N (Real.exp (51/8))
  change (∏ p ∈ oddPrimesUpTo (Real.exp (51/8)), sieveFactor p) ≤ _ at he
  rw [ht] at he
  have hv : (231929/2000000:ℝ) ≤ ∏ p ∈ Next361PrimeTable51.primes.toFinset, sieveFactor p := by
    norm_num [Next361PrimeTable51.primes,PlainPrimeBinData.primes_51,Next361PrimeTable50.primes,PlainPrimeBinData.primes_50,Next361PrimeTable49.primes,PlainPrimeBinData.primes_49,Next361PrimeTable48.primes,PlainPrimeBinData.primes_48,Next361PrimeTable47.primes,PlainPrimeBinData.primes_47,Next318PrimeTable.primes,PlainPrimeBinData.primes_46,PlainPrimeTable45.primes,PlainPrimeBinData.primes_45,PlainFold44.primes,sieveFactor]
  exact hv.trans he

end
end Section4.Next431Numeric51
