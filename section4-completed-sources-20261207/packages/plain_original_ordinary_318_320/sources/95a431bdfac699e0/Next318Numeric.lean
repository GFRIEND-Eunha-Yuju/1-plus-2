import Section4.PlainNumeric45
import Section4.Next318PrimeTable
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65596
namespace Section4.Next318Numeric
open scoped BigOperators Classical
open RosserLogBins RosserArithmetic OrdinaryLowerParametric OrdinaryLowerNumerical
open PlainActualAmplitude44 PlainFold44 RemovedPrimePowers PlainNumeric60
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open PlainNumeric45
lemma omega_outer_prod_le (N r : ℕ) (hr : r.Prime) :
    omega (r*(completePrimes N (1/8) 46).prod) ≤ 65 := by
  have hp := complete_prime N (1/8) 46
  have hprod : 0 < (completePrimes N (1/8) 46).prod :=
    List.prod_pos (fun p h => (hp p h).pos)
  have ho := omega_prime_prod_le_length _ hp
  have h := omega_mul_le hr.pos hprod
  have hone : omega r = 1 := by simp [omega, hr.primeFactors]
  rw [hone] at h
  have hl := Next318PrimeTable.complete_length N
  omega

lemma omega_N_le_90 (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) : (omega N : ℝ) ≤ 90 := by
  have hn := positive_N N (by linarith)
  have h := omega_mul_log_two_le hn
  have h2 : (69/100:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hw : (0:ℝ) ≤ omega N := by positivity
  nlinarith

lemma input_loss_le_2387 (N r : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (hr : r.Prime) :
    PlainSignedSource.inputLoss N (r*(completePrimes N (1/8) 46).prod) ≤ 2387 := by
  have hn := positive_N N (by linarith)
  have hp : 0 < (completePrimes N (1/8) 46).prod :=
    List.prod_pos (fun p h => (complete_prime N (1/8) 46 p h).pos)
  have hm := omega_mul_le hn (Nat.mul_pos hr.pos hp)
  have ho := Next318Numeric.omega_outer_prod_le N r hr
  have hn87 := omega_N_le_90 N hlo hhi
  have hm' : (omega (N*(r*(completePrimes N (1/8) 46).prod)) : ℝ) ≤ 155 := by
    have hmR : (omega (N*(r*(completePrimes N (1/8) 46).prod)):ℝ) ≤
        (omega N:ℝ) + omega (r*(completePrimes N (1/8) 46).prod) := by exact_mod_cast hm
    have hoR : (omega (r*(completePrimes N (1/8) 46).prod):ℝ) ≤ 65 := by exact_mod_cast ho
    linarith
  have hx := mul_le_mul hhi hm' (by positivity) (by norm_num : (0:ℝ) ≤ (1971/32))
  norm_num [PlainSignedSource.inputLoss, shapeCap]
  linarith

lemma external_deletion_le_1001 (N r : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) (hr : r.Prime) :
    shapeCap true * (Real.log N * (omega (r*(completePrimes N (1/8) 46).prod):ℝ)) ≤ 1001 := by
  have ho : (omega (r*(completePrimes N (1/8) 46).prod):ℝ) ≤ 65 := by
    exact_mod_cast Next318Numeric.omega_outer_prod_le N r hr
  have h := mul_le_mul hhi ho (by positivity) (by norm_num : (0:ℝ) ≤ (1971/32))
  norm_num [shapeCap]
  linarith


lemma restriction_le (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1971/32)) :
    restrictionLoss N (completePrimes N (1/8) 46) ≤ 2387 := by
  have hn := positive_N N (by linarith)
  have hp := List.prod_pos (fun p hp => (complete_prime N (1/8) 46 p hp).pos)
  have hm := omega_mul_le hn hp
  have ho := omega_prime_prod_le_length _ (complete_prime N (1/8) 46)
  have hl := Next318PrimeTable.complete_length N
  have hnat : omega (N*(completePrimes N (1/8) 46).prod) ≤ omega N + 64 := by omega
  have hw : (omega (N*(completePrimes N (1/8) 46).prod):ℝ) ≤ 154 := by
    have hh : (omega (N*(completePrimes N (1/8) 46).prod):ℝ) ≤ (omega N:ℝ)+64 := by exact_mod_cast hnat
    linarith [omega_N_le_90 N hlo hhi]
  have hm := mul_le_mul hhi hw (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ (1971/32))
  norm_num [restrictionLoss,shapeCap]
  linarith

lemma volume_lower (N : ℕ) : (25499/200000:ℝ) ≤ eulerProduct N (Real.exp (46/8)) := by
  have ht : oddPrimesUpTo (Real.exp (46/8)) = Next318PrimeTable.primes.toFinset := by
    rw [← Next318PrimeTable.complete_table]
    ext p
    simp only [List.mem_toFinset, mem_completeOddPrimes, mem_oddPrimesUpTo]
    norm_num
  have he := allOddPrimeProduct_le_eulerProduct N (Real.exp (46/8))
  change (∏ p ∈ oddPrimesUpTo (Real.exp (46/8)), sieveFactor p) ≤ _ at he
  rw [ht] at he
  have hv : (25499/200000:ℝ) ≤ ∏ p ∈ Next318PrimeTable.primes.toFinset, sieveFactor p := by
    norm_num [Next318PrimeTable.primes,PlainPrimeBinData.primes_46,PlainPrimeTable45.primes,PlainPrimeBinData.primes_45,PlainFold44.primes,sieveFactor]
  exact hv.trans he

end
end Section4.Next318Numeric
