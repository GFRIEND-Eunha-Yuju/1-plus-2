import Section4.Next361Numeric48
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361TableLog48
open RosserLogBins OrdinaryLowerParametric
noncomputable section
lemma table_product_log (N : ℕ) : Real.log ((completePrimes N (1/8) 48).prod : ℝ) ≤ (48*78/8) := by
  have hs : (completePrimes N (1/8) 48).Sublist Next361PrimeTable48.primes := by
    rw [Next361PrimeTable48.filtered_table]; exact List.filter_sublist
  have hl := Next361PrimeTable48.complete_length N
  have hp : ∀ p ∈ completePrimes N (1/8) 48, p ≤ 401 := by
    intro p hp
    have : ∀ p ∈ Next361PrimeTable48.primes, p ≤ 401 := by decide +kernel
    exact this p (hs.subset hp)
  have hb : (completePrimes N (1/8) 48).prod ≤ 401^78 :=
    (List.prod_le_pow_length _ 401 hp).trans (Nat.pow_le_pow_right (by decide) hl)
  have hpos := List.prod_pos (fun p hp => (complete_prime N (1/8) 48 p hp).pos)
  have he : Real.log (401:ℝ) ≤ 48/8 := by
    have hm : 401 ∈ completeOddPrimes (1/8) 48 := by rw [Next361PrimeTable48.complete_table]; decide +kernel
    have hx := ((mem_completeOddPrimes (1/8) 48 401).mp hm).2.2
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by convert hx using 1 <;> norm_num)
  have h := Real.log_le_log (Nat.cast_pos.mpr hpos)
    (show ((completePrimes N (1/8) 48).prod:ℝ) ≤ 401^78 by exact_mod_cast hb)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith
end
end Section4.Next361TableLog48
