import Section4.Next361PrimeTable48
import Section4.Next361Corrections
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
namespace Section4.Next361Euler
open scoped BigOperators Classical
open RosserLogBins RosserDensityGap PlainPrimeBinData
open OrdinaryLowerParametric
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

/-- Exact survival of the newly sieved primes. Primes dividing N are allowed
in the complete list and removed only by the original source filter. -/
def survival (ps : List ℕ) : ℝ := eulerVolume (fun p : ℕ => 1/((p:ℝ)-1)) ps

theorem product_lower (N top : ℕ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, 3 ≤ p)
    (hlist : completePrimes N (1/8) top =
      ps.filter (fun p => decide (¬p ∣ N)) ++ completePrimes N (1/8) 44) :
    survival ps * eulerProduct N (Real.exp (11/2)) ≤
      eulerProduct N (Real.exp ((1/8:ℝ)*top)) := by
  have hf := RosserLogBins.eulerVolume_le_filter
    (fun p : ℕ => 1/((p:ℝ)-1)) ps (fun p => decide (¬p ∣ N)) (by
      intro p hp
      have h : (3:ℝ) ≤ p := by exact_mod_cast hprime p hp
      refine ⟨div_nonneg (by norm_num) (by linarith), ?_⟩
      apply (div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr
      linarith)
  have hm := mul_le_mul_of_nonneg_right hf (eulerProduct_pos N (Real.exp (11/2))).le
  have htop := Next318PrimeTable.volume_eq_product N top
  have h44 := Next318PrimeTable.volume_eq_product N 44
  norm_num only [Nat.cast_ofNat, show (1/8:ℝ)*44=11/2 by norm_num] at h44
  rw [← htop, hlist]
  simp only [eulerVolume, List.map_append, List.prod_append] at h44 ⊢
  rw [h44]
  exact hm

def newPrimes47 : List ℕ := primes_47 ++ primes_46 ++ primes_45
def newPrimes48 : List ℕ := primes_48 ++ newPrimes47

theorem product47 (N : ℕ) : survival newPrimes47 *
    eulerProduct N (Real.exp (11/2)) ≤ eulerProduct N (Real.exp (47/8)) := by
  have hlist : completePrimes N (1/8) 47 =
      newPrimes47.filter (fun p => decide (¬p ∣ N)) ++ completePrimes N (1/8) 44 := by
    rw [Next361PrimeTable47.complete_append, Next318PrimeTable.complete_append,
      PlainPrimeTable45.complete_append]
    simp only [newPrimes47, List.filter_append, List.append_assoc]
  have h := product_lower N 47 newPrimes47 (by decide +kernel) hlist
  norm_num only [Nat.cast_ofNat, show (1/8:ℝ)*47=47/8 by norm_num] at h
  exact h

theorem product48 (N : ℕ) : survival newPrimes48 *
    eulerProduct N (Real.exp (11/2)) ≤ eulerProduct N (Real.exp (48/8)) := by
  have hlist : completePrimes N (1/8) 48 =
      newPrimes48.filter (fun p => decide (¬p ∣ N)) ++ completePrimes N (1/8) 44 := by
    rw [Next361PrimeTable48.complete_append, Next361PrimeTable47.complete_append,
      Next318PrimeTable.complete_append, PlainPrimeTable45.complete_append]
    simp only [newPrimes48, newPrimes47, List.filter_append, List.append_assoc]
  have h := product_lower N 48 newPrimes48 (by decide +kernel) hlist
  norm_num only [Nat.cast_ofNat, show (1/8:ℝ)*48=48/8 by norm_num] at h
  simpa only [show (48/8:ℝ)=6 by norm_num] using h

theorem survival47_pos : 0 < survival newPrimes47 := by
  norm_num [survival, newPrimes47, primes_47, primes_46, primes_45, eulerVolume]
theorem survival48_pos : 0 < survival newPrimes48 := by
  norm_num [survival, newPrimes48, newPrimes47, primes_48, primes_47, primes_46, primes_45, eulerVolume]

/-- Uniform actual-cutoff square and deletion bounds for all heights up to 100. -/
theorem correction47 {N : ℕ} {H : ℝ} (hmax : H ≤ 100) (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ H) :
    (squareDebit true N (Real.exp (47/8)) + deletionLoss true N) /
      normalizingMass true N (Real.exp (47/8)) <
        Next361Corrections.payment H (47/8) / survival newPrimes47 := by
  exact Next361Corrections.all_square_deletion_lt hmax (by norm_num) he hlo hhi
    survival47_pos (product47 N)

theorem correction48 {N : ℕ} {H : ℝ} (hmax : H ≤ 100) (he : Even N)
    (hlo : 237/4 ≤ Real.log (N:ℝ)) (hhi : Real.log (N:ℝ) ≤ H) :
    (squareDebit true N (Real.exp (48/8)) + deletionLoss true N) /
      normalizingMass true N (Real.exp (48/8)) <
        Next361Corrections.payment H (48/8) / survival newPrimes48 := by
  exact Next361Corrections.all_square_deletion_lt hmax (by norm_num) he hlo hhi
    survival48_pos (product48 N)
end
end Section4.Next361Euler
#print axioms Section4.Next361Euler.correction47
#print axioms Section4.Next361Euler.correction48
