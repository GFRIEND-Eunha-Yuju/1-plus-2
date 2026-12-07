import Section4.Next361Numeric47
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361TableLog47
open RosserLogBins OrdinaryLowerParametric
noncomputable section
lemma table_product_log (N : ℕ) : Real.log ((completePrimes N (1/8) 47).prod : ℝ) ≤ (47*70/8) := by
  have hs : (completePrimes N (1/8) 47).Sublist Next361PrimeTable47.primes := by
    rw [Next361PrimeTable47.filtered_table]; exact List.filter_sublist
  have hl := Next361PrimeTable47.complete_length N
  have hp : ∀ p ∈ completePrimes N (1/8) 47, p ≤ 353 := by
    intro p hp
    have : ∀ p ∈ Next361PrimeTable47.primes, p ≤ 353 := by decide +kernel
    exact this p (hs.subset hp)
  have hb : (completePrimes N (1/8) 47).prod ≤ 353^70 :=
    (List.prod_le_pow_length _ 353 hp).trans (Nat.pow_le_pow_right (by decide) hl)
  have hpos := List.prod_pos (fun p hp => (complete_prime N (1/8) 47 p hp).pos)
  have he : Real.log (353:ℝ) ≤ 47/8 := by
    have hm : 353 ∈ completeOddPrimes (1/8) 47 := by rw [Next361PrimeTable47.complete_table]; decide +kernel
    have hx := ((mem_completeOddPrimes (1/8) 47 353).mp hm).2.2
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by convert hx using 1 <;> norm_num)
  have h := Real.log_le_log (Nat.cast_pos.mpr hpos)
    (show ((completePrimes N (1/8) 47).prod:ℝ) ≤ 353^70 by exact_mod_cast hb)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith
end
end Section4.Next361TableLog47
