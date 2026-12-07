import Section4.PlainNumeric61
import Section4.PlainPrimeTable45
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65596
namespace Section4.PlainNumeric45
open scoped BigOperators Classical
open RosserLogBins RosserArithmetic OrdinaryLowerParametric OrdinaryLowerNumerical
open PlainActualAmplitude44 PlainFold44 RemovedPrimePowers PlainNumeric60
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open PlainNumeric61
lemma omega_outer_prod_le (N r : ℕ) (hr : r.Prime) :
    omega (r*(completePrimes N (1/8) 45).prod) ≤ 59 := by
  have hp := complete_prime N (1/8) 45
  have hprod : 0 < (completePrimes N (1/8) 45).prod :=
    List.prod_pos (fun p h => (hp p h).pos)
  have ho := omega_prime_prod_le_length _ hp
  have h := omega_mul_le hr.pos hprod
  have hone : omega r = 1 := by simp [omega, hr.primeFactors]
  rw [hone] at h
  have hl := PlainPrimeTable45.complete_length N
  omega

lemma input_loss_le_2257 (N r : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (hr : r.Prime) :
    PlainSignedSource.inputLoss N (r*(completePrimes N (1/8) 45).prod) ≤ 2257 := by
  have hn := positive_N N (by linarith)
  have hp : 0 < (completePrimes N (1/8) 45).prod :=
    List.prod_pos (fun p h => (complete_prime N (1/8) 45 p h).pos)
  have hm := omega_mul_le hn (Nat.mul_pos hr.pos hp)
  have ho := PlainNumeric45.omega_outer_prod_le N r hr
  have hn87 := omega_N_le_89 N hlo hhi
  have hm' : (omega (N*(r*(completePrimes N (1/8) 45).prod)) : ℝ) ≤ 148 := by
    have hmR : (omega (N*(r*(completePrimes N (1/8) 45).prod)):ℝ) ≤
        (omega N:ℝ) + omega (r*(completePrimes N (1/8) 45).prod) := by exact_mod_cast hm
    have hoR : (omega (r*(completePrimes N (1/8) 45).prod):ℝ) ≤ 59 := by exact_mod_cast ho
    linarith
  have hx := mul_le_mul hhi hm' (by positivity) (by norm_num : (0:ℝ) ≤ 61)
  norm_num [PlainSignedSource.inputLoss, shapeCap]
  linarith

lemma external_deletion_le_900 (N r : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) (hr : r.Prime) :
    shapeCap true * (Real.log N * (omega (r*(completePrimes N (1/8) 45).prod):ℝ)) ≤ 900 := by
  have ho : (omega (r*(completePrimes N (1/8) 45).prod):ℝ) ≤ 59 := by
    exact_mod_cast PlainNumeric45.omega_outer_prod_le N r hr
  have h := mul_le_mul hhi ho (by positivity) (by norm_num : (0:ℝ) ≤ 61)
  norm_num [shapeCap]
  linarith


lemma restriction_le (N : ℕ) (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 61) :
    restrictionLoss N (completePrimes N (1/8) 45) ≤ 2257 := by
  have hn := positive_N N (by linarith)
  have hp := List.prod_pos (fun p hp => (complete_prime N (1/8) 45 p hp).pos)
  have hm := omega_mul_le hn hp
  have ho := omega_prime_prod_le_length _ (complete_prime N (1/8) 45)
  have hl := PlainPrimeTable45.complete_length N
  have hnat : omega (N*(completePrimes N (1/8) 45).prod) ≤ omega N + 58 := by omega
  have hw : (omega (N*(completePrimes N (1/8) 45).prod):ℝ) ≤ 147 := by
    have hh : (omega (N*(completePrimes N (1/8) 45).prod):ℝ) ≤ (omega N:ℝ)+58 := by exact_mod_cast hnat
    linarith [omega_N_le_89 N hlo hhi]
  have hm := mul_le_mul hhi hw (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 61)
  norm_num [restrictionLoss,shapeCap]
  linarith

lemma volume_lower (N : ℕ) : (130107/1000000:ℝ) ≤ eulerProduct N (Real.exp (45/8)) := by
  have ht : oddPrimesUpTo (Real.exp (45/8)) = PlainPrimeTable45.primes.toFinset := by
    rw [← PlainPrimeTable45.complete_table]
    ext p
    simp only [List.mem_toFinset, mem_completeOddPrimes, mem_oddPrimesUpTo]
    norm_num
  have he := allOddPrimeProduct_le_eulerProduct N (Real.exp (45/8))
  change (∏ p ∈ oddPrimesUpTo (Real.exp (45/8)), sieveFactor p) ≤ _ at he
  rw [ht] at he
  have hv : (130107/1000000:ℝ) ≤ ∏ p ∈ PlainPrimeTable45.primes.toFinset, sieveFactor p := by
    norm_num [PlainPrimeTable45.primes,PlainPrimeBinData.primes_45,PlainFold44.primes,sieveFactor]
  exact hv.trans he

lemma table_product_log (N : ℕ) : Real.log ((completePrimes N (1/8) 45).prod : ℝ) ≤ 327 := by
  have hs : (completePrimes N (1/8) 45).Sublist PlainPrimeTable45.primes := by
    rw [PlainPrimeTable45.filtered_table]; exact List.filter_sublist
  have hl := PlainPrimeTable45.complete_length N
  have hp : ∀ p ∈ completePrimes N (1/8) 45, p ≤ 277 := by
    intro p hp
    have : ∀ p ∈ PlainPrimeTable45.primes, p ≤ 277 := by decide +kernel
    exact this p (hs.subset hp)
  have hb : (completePrimes N (1/8) 45).prod ≤ 277^58 :=
    (List.prod_le_pow_length _ 277 hp).trans (Nat.pow_le_pow_right (by decide) hl)
  have hpos := List.prod_pos (fun p hp => (complete_prime N (1/8) 45 p hp).pos)
  have he : Real.log (277:ℝ) ≤ 45/8 := by
    have hm : 277 ∈ completeOddPrimes (1/8) 45 := by rw [PlainPrimeTable45.complete_table]; decide +kernel
    have hx := ((mem_completeOddPrimes (1/8) 45 277).mp hm).2.2
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by convert hx using 1 <;> norm_num)
  have h := Real.log_le_log (Nat.cast_pos.mpr hpos)
    (show ((completePrimes N (1/8) 45).prod:ℝ) ≤ 277^58 by exact_mod_cast hb)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith
end
end Section4.PlainNumeric45
