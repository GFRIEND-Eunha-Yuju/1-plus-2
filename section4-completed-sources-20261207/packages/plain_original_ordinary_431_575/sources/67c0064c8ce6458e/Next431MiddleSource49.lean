import Section4.PlainUpperPrincipal
import Section4.Next431Amplitude49
import Section4.Next431TableLog49

/-! The actual complete-table upper sieve on the top45 middle source.
No estimated arithmetic-progression or source upper bound is an input. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
namespace Section4.Next431MiddleSource49
open scoped BigOperators Classical
open FiniteRosser RosserArithmetic RosserLocalDensity RosserLogBins
open OrdinaryLowerSelection OrdinaryLowerParametric OrdinaryLowerNumerical
open PrunedConductorRounding PrunedDeletion PrunedPrimitiveMoment
open PlainSelectedUpper PlainSignedSource PlainUpperPrincipal
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open Section4Integration.OrdinaryAPBridge
noncomputable section

abbrev table (N : ℕ) := completePrimes N (1/8) 49
abbrev terms (N k : ℕ) := selectedTerms (logCost (1/8)) true k (table N)
def sourceZ : ℝ := Real.exp (49/8)

lemma term_facts (N k : ℕ) {t : SignedTerm} (ht : t ∈ terms N k) :
    0 < t.modulus ∧ t.modulus ∣ (table N).prod ∧ N.Coprime t.modulus := by
  obtain ⟨ds, hs, rfl⟩ := selectedTerms_mem ht
  have hd : ds.prod ∈ divisorSet (table N) := mem_divisorSet.mpr ⟨ds,hs,rfl⟩
  exact ⟨List.prod_pos (fun p hp => (complete_prime N (1/8) 49 p (hs.subset hp)).pos),
    hs.prod_dvd_prod, (divisor_coprime_N (complete_prime N (1/8) 49) N
      (complete_avoid N (1/8) 49) hd).symm⟩

lemma terms_ne_nil (N k : ℕ) : terms N k ≠ [] := by
  have ht : chainTerm [] ∈ terms N k := by
    apply List.mem_map.mpr
    exact ⟨[], (mem_selections_iff _ _ _ _ _).mpr ⟨List.nil_sublist _, by simp [Accepted]⟩, rfl⟩
  intro h
  rw [h] at ht
  exact List.not_mem_nil ht

lemma outer_coprime {N r : ℕ} (hr : r.Prime) (hz : sourceZ < (r:ℝ)) :
    r.Coprime (table N).prod := by
  apply prime_coprime_table hr (complete_prime N (1/8) 49)
  intro hm
  have hb := (mem_completePrimes N (1/8) 49 r).mp hm |>.2.2.1
  norm_num [sourceZ] at hz hb
  linarith

/-- Every selected source term, including the principal and actual deleted
inputs, is covered. The 1000 cutoff is discharged from the whole table. -/
theorem raw_upper {N r : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hr : r.Prime) (hr3 : 3 ≤ r) (hNr : N.Coprime r)
    (hz : sourceZ < (r:ℝ)) (hrlog : Real.log (r:ℝ) ≤ 30) (k : ℕ) :
    siftedA true N sourceZ r ≤
      (coefficient (terms N k) 1 / (r.totient:ℝ))*mainMass true N +
      weightedAmplitude (terms N k)
        (primitiveWeight (constantWeight N (r*(table N).prod)+logWeight N*Real.log r) (logWeight N)) +
      (3/10:ℝ)*Real.sqrt N*|coefficient (terms N k) 1 / (r.totient:ℝ)| +
      shapeCap true*(Real.log N*(RemovedPrimePowers.omega (r*(table N).prod):ℝ)) := by
  have hN := positive_N N (by linarith)
  have hp := complete_prime N (1/8) 49
  have hc := outer_coprime (N := N) hr hz
  have hprod : 0 < (table N).prod := List.prod_pos (fun p h => (hp p h).pos)
  apply siftedA_upper_signed hN hr hr3 hNr (by linarith) sourceZ
    (logCost (1/8)) k 49 (table N) (completePrimes_nodup N (1/8) 49)
    hp (complete_ordered N (1/8) (by norm_num) 49)
    (fun p h => complete_cost_le N (1/8) (by norm_num) 49 p h)
  · intro p h
    have hm := (mem_completePrimes N (1/8) 49 p).mp h
    apply Section4.mem_sievingPrimes.mpr
    simpa only [sourceZ, Nat.cast_ofNat, show (1/8:ℝ)*49 = 49/8 by norm_num] using hm
  · intro t ht
    exact hc.of_dvd_right (term_facts N k ht).2.1
  · exact fun t ht => (term_facts N k ht).1
  · exact fun t ht => (term_facts N k ht).2.1
  · exact fun t ht => (term_facts N k ht).2.2
  · exact terms_ne_nil N k
  · intro t ht
    have hf := term_facts N k ht
    have hl := Real.log_le_log (Nat.cast_pos.mpr hf.1)
      (show (t.modulus:ℝ) ≤ (table N).prod by exact_mod_cast Nat.le_of_dvd hprod hf.2.1)
    have hb := Next431TableLog49.table_product_log N
    rw [Nat.cast_mul, Real.log_mul
      (ne_of_gt (Nat.cast_pos.mpr hr.pos))
      (ne_of_gt (Nat.cast_pos.mpr hf.1))]
    linarith
  · exact hprod

end
end Section4.Next431MiddleSource49
