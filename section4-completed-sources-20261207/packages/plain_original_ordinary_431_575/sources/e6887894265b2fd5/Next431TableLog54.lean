import Section4.Next431Numeric54
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431TableLog54
open RosserLogBins OrdinaryLowerParametric
noncomputable section
/-- The exact finite product discharges the unchanged conductor cutoff. -/
lemma table_product_log (N : ℕ) : Real.log ((completePrimes N (1/8) 54).prod : ℝ) ≤ (203092124033/250000000:ℝ) := by
  have hs : (completePrimes N (1/8) 54).Sublist Next361PrimeTable54.primes := by
    rw [Next361PrimeTable54.filtered_table]; exact List.filter_sublist
  have hfull : 0 < Next361PrimeTable54.primes.prod := by decide +kernel
  have hexact : Next361PrimeTable54.primes.prod ≤ 2^1172 := by decide +kernel
  have hb : (completePrimes N (1/8) 54).prod ≤ 2^1172 :=
    (Nat.le_of_dvd hfull hs.prod_dvd_prod).trans hexact
  have hpos := List.prod_pos (fun p hp => (complete_prime N (1/8) 54 p hp).pos)
  have h := Real.log_le_log (Nat.cast_pos.mpr hpos)
    (show ((completePrimes N (1/8) 54).prod:ℝ) ≤ 2^1172 by exact_mod_cast hb)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have htwo := Real.log_two_lt_d9
  linarith
end
end Section4.Next431TableLog54
