import Section4.Next361Head47Step5
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
namespace Section4.Next361Amplitude47
open scoped BigOperators Classical
open RosserLogBins RosserArithmetic OrdinaryLowerSelection
open PrunedConductorRounding PrunedDeletion PrunedPrimitiveMoment
open PlainFoldTableCertificate PlainHeadFold
noncomputable section
abbrev upper := Next361Head47Step5.upper
abbrev lower := Next361Head47Step5.lower
lemma full_bound (b : Bool) (k : ℕ) (hk : k ≤ 256)
    (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    weightedAmplitude (selectedTerms (logCost (1/8)) b k Next361PrimeTable47.primes)
      (primitiveWeight a t) ≤
      (a*(rowsValue upper lower b k).1 +
        t*((rowsValue upper lower b k).2:ℝ)/16)/5760 := by
  have hb : ∀ b k, k ≤ 256 → ∀ a t : ℝ, 0 ≤ a → 0 ≤ t →
      weightedAmplitude (selectedTerms (logCost (1/8)) b k Next318PrimeTable.primes)
        (primitiveWeight a t) ≤
      (a*(Next361Head47Step5.base b k).1+
        t*(1/8)*((Next361Head47Step5.base b k).2:ℝ)/2)/5760 := by
    intro b k hk a t ha ht
    convert Next318Amplitude.full_bound b k hk a t ha ht using 1 <;> ring
  have h := counts_bound (logCost (1/8)) Next361Head47Step5.base
    Next318PrimeTable.primes PlainPrimeBinData.primes_47 256 5760 (by decide)
    (1/8) (by norm_num) Next361PrimeTable47.nodup
    (fun p hp => (Next361PrimeTable47.prime_table p hp).1)
    (fun p hp => (Next361PrimeTable47.prime_table p hp).2)
    (fun p _ => log_le_cost (1/8) (by norm_num) p)
    hb b k hk a t ha ht
  simp only [PlainPrimeBinData.primes_47] at h
  rw [Next361Head47Step5.checked b k hk] at h
  simp only [Next361PrimeTable47.primes, PlainPrimeBinData.primes_47]
  convert h using 1 <;> ring

theorem selected_amplitude_le (N : ℕ) (b : Bool) (k : ℕ) (hk : k ≤ 256)
    (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    weightedAmplitude (selectedTerms (logCost (1/8)) b k (completePrimes N (1/8) 47))
      (primitiveWeight a t) ≤
      (a*(rowsValue upper lower b k).1 +
        t*((rowsValue upper lower b k).2:ℝ)/16)/5760 := by
  rw [Next361PrimeTable47.filtered_table]
  exact (selected_filter_amplitude_le _ b k N Next361PrimeTable47.primes
    (fun p hp => (Next361PrimeTable47.prime_table p hp).1)
    (fun p hp => (Next361PrimeTable47.prime_table p hp).2) a t ha ht).trans
    (full_bound b k hk a t ha ht)
#print axioms selected_amplitude_le
end
end Section4.Next361Amplitude47
