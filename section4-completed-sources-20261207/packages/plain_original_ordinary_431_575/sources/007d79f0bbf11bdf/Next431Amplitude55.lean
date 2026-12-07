import Section4.Next431HeadBlock40
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
namespace Section4.Next431Amplitude55
open scoped BigOperators Classical
open RosserLogBins RosserArithmetic OrdinaryLowerSelection
open PrunedConductorRounding PrunedDeletion PrunedPrimitiveMoment
open PlainFoldTableCertificate PlainHeadFold
noncomputable section
abbrev upper := Next431Head.upper_157
abbrev lower := Next431Head.lower_157
lemma full_table : Next431Head.primes_157 ++ PlainHead13.headPrimes = Next361PrimeTable55.primes := by decide +kernel
lemma full_bound (b : Bool) (k : ℕ) (hk : k ≤ 320)
    (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    weightedAmplitude (selectedTerms (logCost (1/8)) b k Next361PrimeTable55.primes)
      (primitiveWeight a t) ≤
      (a*(rowsValue upper lower b k).1 + t*((rowsValue upper lower b k).2:ℝ)/16)/5760 := by
  have hn : (Next431Head.primes_157 ++ PlainHead13.headPrimes).Nodup := by rw [full_table]; exact Next361PrimeTable55.nodup
  have hp : PrimeTable (Next431Head.primes_157 ++ PlainHead13.headPrimes) := by
    rw [full_table]; exact fun p h => (Next361PrimeTable55.prime_table p h).1
  have ho : ∀ p ∈ Next431Head.primes_157 ++ PlainHead13.headPrimes, 3 ≤ p := by
    rw [full_table]; exact fun p h => (Next361PrimeTable55.prime_table p h).2
  have h := counts_bound (logCost (1/8)) Next431Head.base PlainHead13.headPrimes
    Next431Head.primes_157 320 5760 (by decide) (1/8) (by norm_num) hn hp ho
    (fun p _ => log_le_cost (1/8) (by norm_num) p)
    (fun b k _ a t _ ht => Next431Head.base_bound b k a t ht) b k hk a t ha ht
  rw [full_table, Next431Head.table_157 b k hk] at h
  convert h using 1 <;> ring
theorem selected_amplitude_le (N : ℕ) (b : Bool) (k : ℕ) (hk : k ≤ 320)
    (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    weightedAmplitude (selectedTerms (logCost (1/8)) b k (completePrimes N (1/8) 55))
      (primitiveWeight a t) ≤
      (a*(rowsValue upper lower b k).1 + t*((rowsValue upper lower b k).2:ℝ)/16)/5760 := by
  rw [Next361PrimeTable55.filtered_table]
  exact (selected_filter_amplitude_le _ b k N Next361PrimeTable55.primes
    (fun p hp => (Next361PrimeTable55.prime_table p hp).1)
    (fun p hp => (Next361PrimeTable55.prime_table p hp).2) a t ha ht).trans (full_bound b k hk a t ha ht)
end
end Section4.Next431Amplitude55
