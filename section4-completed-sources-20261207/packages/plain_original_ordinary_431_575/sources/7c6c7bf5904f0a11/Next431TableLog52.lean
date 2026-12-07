import Section4.Next431Numeric52
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431TableLog52
open RosserLogBins OrdinaryLowerParametric
noncomputable section
/-- The exact finite product discharges the unchanged conductor cutoff. -/
lemma table_product_log (N : ℕ) : Real.log ((completePrimes N (1/8) 52).prod : ℝ) ≤ (639774848063/1000000000:ℝ) := by
  have hs : (completePrimes N (1/8) 52).Sublist Next361PrimeTable52.primes := by
    rw [Next361PrimeTable52.filtered_table]; exact List.filter_sublist
  have hfull : 0 < Next361PrimeTable52.primes.prod := by decide +kernel
  have hexact : Next361PrimeTable52.primes.prod ≤ 2^923 := by decide +kernel
  have hb : (completePrimes N (1/8) 52).prod ≤ 2^923 :=
    (Nat.le_of_dvd hfull hs.prod_dvd_prod).trans hexact
  have hpos := List.prod_pos (fun p hp => (complete_prime N (1/8) 52 p hp).pos)
  have h := Real.log_le_log (Nat.cast_pos.mpr hpos)
    (show ((completePrimes N (1/8) 52).prod:ℝ) ≤ 2^923 by exact_mod_cast hb)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have htwo := Real.log_two_lt_d9
  linarith
end
end Section4.Next431TableLog52
