import Section4.Next361Bins49To55
import Section4.Next361PrimeTable49

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next361PrimeTable50
open scoped BigOperators Classical
open RosserLogBins RosserArithmetic RosserDensityGap
open PlainPrimeBinData PlainFiniteBinCertificate
noncomputable section

def primes : List ℕ := primes_50 ++ Next361PrimeTable49.primes

theorem nodup : primes.Nodup := by decide +kernel
theorem decreasing : primes.Pairwise (· > ·) := by decide +kernel
theorem prime_table : ∀ p ∈ primes, Nat.Prime p ∧ 3 ≤ p := by decide +kernel
theorem length : primes.length = 96 := by decide +kernel

theorem complete_table : completeOddPrimes (1/8) 50 = primes := by
  apply (completeOddPrimes_decreasing (1/8) 50).eq_of_mem_iff decreasing
  intro p
  rw [mem_completeOddPrimes]
  have hf : ⌊Real.exp ((1/8:ℝ)*50)⌋₊ = 518 := by
    simpa only [Nat.cast_ofNat] using floor_50
  have hclass : ∀ q : Fin 519, (q:ℕ) ∈ primes ↔ (q:ℕ).Prime ∧ 3 ≤ (q:ℕ) := by
    decide +kernel
  constructor
  · rintro ⟨hp,h3,hb⟩
    have hn : p ≤ 518 := by simpa only [Nat.cast_ofNat, hf] using Nat.le_floor hb
    exact (hclass ⟨p,by omega⟩).mpr ⟨hp,h3⟩
  · intro hp
    have hbound : ∀ q ∈ primes, q ≤ 518 := by decide +kernel
    have hn := hbound p hp
    obtain ⟨hq,h3⟩ := (hclass ⟨p,by omega⟩).mp hp
    refine ⟨hq,h3,?_⟩
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp (by simpa only [Nat.cast_ofNat, hf] using hn)

theorem filtered_table (N : ℕ) : completePrimes N (1/8) 50 =
    primes.filter (fun p => p.Coprime N) := by
  rw [completePrimes, complete_table]
  apply List.filter_congr
  intro p hp
  exact decide_eq_decide.mpr (prime_table p hp).1.coprime_iff_not_dvd.symm

theorem complete_append (N : ℕ) : completePrimes N (1/8) 50 =
    (primes_50.filter (fun p => decide (¬p ∣ N))) ++ completePrimes N (1/8) 49 := by
  simp only [completePrimes, complete_table, primes, List.filter_append,
    Next361PrimeTable49.complete_table]

theorem new_cost (p : ℕ) (hp : p ∈ primes_50) : logCost (1/8) p = 50 := by
  have hm : p ∈ oddBin (1/8) 50 50 := by rwa [actual_bin_50 50 le_rfl]
  exact beq_iff_eq.mp (List.mem_filter.mp hm).2

theorem complete_length (N : ℕ) : (completePrimes N (1/8) 50).length ≤ 96 := by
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
end Section4.Next361PrimeTable50

#print axioms Section4.Next361PrimeTable50.complete_table
