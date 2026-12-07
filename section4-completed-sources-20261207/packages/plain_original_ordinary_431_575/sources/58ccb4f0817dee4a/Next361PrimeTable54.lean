import Section4.Next361Bins49To55
import Section4.Next361PrimeTable53

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next361PrimeTable54
open scoped BigOperators Classical
open RosserLogBins RosserArithmetic RosserDensityGap
open PlainPrimeBinData PlainFiniteBinCertificate
noncomputable section

def primes : List ℕ := primes_54 ++ Next361PrimeTable53.primes

theorem nodup : primes.Nodup := by decide +kernel
theorem decreasing : primes.Pairwise (· > ·) := by decide +kernel
theorem prime_table : ∀ p ∈ primes, Nat.Prime p ∧ 3 ≤ p := by
  intro p hp
  change p ∈ primes_54 ++ Next361PrimeTable53.primes at hp
  rcases List.mem_append.mp hp with hp | hp
  · rw [← interval_54, mem_intervalPrimes] at hp
    exact ⟨hp.1, hp.2.1⟩
  · exact Next361PrimeTable53.prime_table p hp
theorem length : primes.length = 146 := by decide +kernel

theorem complete_table : completeOddPrimes (1/8) 54 = primes := by
  apply (completeOddPrimes_decreasing (1/8) 54).eq_of_mem_iff decreasing
  intro p
  rw [mem_completeOddPrimes]
  change (p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ Real.exp ((1/8)*54)) ↔
    p ∈ primes_54 ++ Next361PrimeTable53.primes
  rw [List.mem_append, ← interval_54, mem_intervalPrimes,
    ← Next361PrimeTable53.complete_table, mem_completeOddPrimes]
  simp only [Nat.cast_ofNat]
  rw [← Nat.le_floor_iff (Real.exp_pos _).le, floor_54]
  rw [← Nat.le_floor_iff (Real.exp_pos _).le, floor_53]
  by_cases hp : p.Prime <;> simp only [hp, true_and, false_and, false_or, or_false] <;> omega

theorem filtered_table (N : ℕ) : completePrimes N (1/8) 54 =
    primes.filter (fun p => p.Coprime N) := by
  rw [completePrimes, complete_table]
  apply List.filter_congr
  intro p hp
  exact decide_eq_decide.mpr (prime_table p hp).1.coprime_iff_not_dvd.symm

theorem complete_append (N : ℕ) : completePrimes N (1/8) 54 =
    (primes_54.filter (fun p => decide (¬p ∣ N))) ++ completePrimes N (1/8) 53 := by
  simp only [completePrimes, complete_table, primes, List.filter_append,
    Next361PrimeTable53.complete_table]

theorem new_cost (p : ℕ) (hp : p ∈ primes_54) : logCost (1/8) p = 54 := by
  have hm : p ∈ oddBin (1/8) 54 54 := by rwa [actual_bin_54 54 le_rfl]
  exact beq_iff_eq.mp (List.mem_filter.mp hm).2

theorem complete_length (N : ℕ) : (completePrimes N (1/8) 54).length ≤ 146 := by
  rw [filtered_table]
  exact (List.length_filter_le _ _).trans (by rw [length])

/-- List density normalization agrees with the true source Euler product. -/
theorem volume_eq_product (N : ℕ) (top : ℕ) :
    eulerVolume (fun p : ℕ => 1/((p:ℝ)-1)) (completePrimes N (1/8) top) =
      eulerProduct N (Real.exp ((1/8:ℝ)*top)) := by
  rw [eulerVolume_eq_finset_prod _ (completePrimes_nodup N (1/8) top),
    completePrimes_toFinset]
  rfl

end
end Section4.Next361PrimeTable54

#print axioms Section4.Next361PrimeTable54.complete_table
