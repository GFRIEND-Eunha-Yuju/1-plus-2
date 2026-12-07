import Section4.Next318Numeric
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next318TableLog
open RosserLogBins OrdinaryLowerParametric
noncomputable section
lemma table_product_log (N : ℕ) : Real.log ((completePrimes N (1/8) 46).prod : ℝ) ≤ 368 := by
  have hs : (completePrimes N (1/8) 46).Sublist Next318PrimeTable.primes := by
    rw [Next318PrimeTable.filtered_table]; exact List.filter_sublist
  have hl := Next318PrimeTable.complete_length N
  have hp : ∀ p ∈ completePrimes N (1/8) 46, p ≤ 313 := by
    intro p hp
    have : ∀ p ∈ Next318PrimeTable.primes, p ≤ 313 := by decide +kernel
    exact this p (hs.subset hp)
  have hb : (completePrimes N (1/8) 46).prod ≤ 313^64 :=
    (List.prod_le_pow_length _ 313 hp).trans (Nat.pow_le_pow_right (by decide) hl)
  have hpos := List.prod_pos (fun p hp => (complete_prime N (1/8) 46 p hp).pos)
  have he : Real.log (313:ℝ) ≤ 46/8 := by
    have hm : 313 ∈ completeOddPrimes (1/8) 46 := by rw [Next318PrimeTable.complete_table]; decide +kernel
    have hx := ((mem_completeOddPrimes (1/8) 46 313).mp hm).2.2
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by convert hx using 1 <;> norm_num)
  have h := Real.log_le_log (Nat.cast_pos.mpr hpos)
    (show ((completePrimes N (1/8) 46).prod:ℝ) ≤ 313^64 by exact_mod_cast hb)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith
end
end Section4.Next318TableLog
