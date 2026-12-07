import Section4.PlainPrimeTable45

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next318PrimeTable
open scoped BigOperators Classical
open RosserLogBins RosserArithmetic RosserDensityGap
open PlainPrimeBinData PlainFiniteBinCertificate
noncomputable section

def primes : List ℕ := primes_46 ++ PlainPrimeTable45.primes

theorem nodup : primes.Nodup := by decide +kernel
theorem decreasing : primes.Pairwise (· > ·) := by decide +kernel
theorem prime_table : ∀ p ∈ primes, Nat.Prime p ∧ 3 ≤ p := by decide +kernel
theorem length : primes.length = 64 := by decide +kernel

theorem complete_table : completeOddPrimes (1/8) 46 = primes := by
  apply (completeOddPrimes_decreasing (1/8) 46).eq_of_mem_iff decreasing
  intro p
  rw [mem_completeOddPrimes]
  have hf : ⌊Real.exp ((1/8:ℝ)*46)⌋₊ = 314 := by
    simpa only [Nat.cast_ofNat] using floor_46
  have hclass : ∀ q : Fin 315, (q:ℕ) ∈ primes ↔ (q:ℕ).Prime ∧ 3 ≤ (q:ℕ) := by
    decide +kernel
  constructor
  · rintro ⟨hp,h3,hb⟩
    have hn : p ≤ 314 := by simpa only [Nat.cast_ofNat, hf] using Nat.le_floor hb
    exact (hclass ⟨p,by omega⟩).mpr ⟨hp,h3⟩
  · intro hp
    have hbound : ∀ q ∈ primes, q ≤ 314 := by decide +kernel
    have hn := hbound p hp
    obtain ⟨hq,h3⟩ := (hclass ⟨p,by omega⟩).mp hp
    refine ⟨hq,h3,?_⟩
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp (by simpa only [Nat.cast_ofNat, hf] using hn)

theorem filtered_table (N : ℕ) : completePrimes N (1/8) 46 =
    primes.filter (fun p => p.Coprime N) := by
  rw [completePrimes, complete_table]
  apply List.filter_congr
  intro p hp
  exact decide_eq_decide.mpr (prime_table p hp).1.coprime_iff_not_dvd.symm

theorem complete_append (N : ℕ) : completePrimes N (1/8) 46 =
    (primes_46.filter (fun p => decide (¬p ∣ N))) ++ completePrimes N (1/8) 45 := by
  simp only [completePrimes, complete_table, primes, List.filter_append,
    PlainPrimeTable45.complete_table]

theorem new_cost (p : ℕ) (hp : p ∈ primes_46) : logCost (1/8) p = 46 := by
  have hm : p ∈ oddBin (1/8) 46 46 := by rwa [actual_bin_46 46 le_rfl]
  exact beq_iff_eq.mp (List.mem_filter.mp hm).2

theorem complete_length (N : ℕ) : (completePrimes N (1/8) 46).length ≤ 64 := by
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
end Section4.Next318PrimeTable
