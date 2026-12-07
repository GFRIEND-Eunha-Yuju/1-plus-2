import Section4.PlainHead13Amplitude

/-! A selector saturation lemma and an exact signed-head bound for every capacity.
The original source capacities are retained; only the finite witness is extended. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace Section4.Next361HeadSaturation
open scoped BigOperators Classical
open FiniteRosser RosserArithmetic PrunedConductorRounding PrunedDeletion
open PrunedPrimitiveMoment OrdinaryLowerSelection OrdinaryLowerAmplitude
open PlainFoldTableCertificate
noncomputable section

/-- Once every inclusion test succeeds, the signed selector is independent of
both the parity and the capacity. -/
theorem selectedTerms_stable (cost : ℕ → ℕ) (ps : List ℕ)
    (b b' : Bool) (k k' : ℕ)
    (hk : 3 * (ps.map cost).sum < k)
    (hk' : 3 * (ps.map cost).sum < k') :
    selectedTerms cost b k ps = selectedTerms cost b' k' ps := by
  induction ps generalizing b b' k k' with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons] at hk hk'
    have hs : Step b k (cost p) := by constructor <;> omega
    have hs' : Step b' k' (cost p) := by constructor <;> omega
    rw [selectedTerms_cons, selectedTerms_cons, ite_eq_left hs, ite_eq_left hs']
    rw [ih b b' k k' (by omega) (by omega)]
    rw [ih (!b) (!b') (k-cost p) (k'-cost p) (by omega) (by omega)]

lemma head_cost_below_256 :
    3 * (PlainHead13.headPrimes.map PlainFold44.tableCost).sum < 256 := by
  decide +kernel

/-- The checked five-prime table needs no new rows beyond its saturated end. -/
def extendedBase (b : Bool) (k : ℕ) : Count :=
  PlainHead13Tail.base b (min k 256)

theorem base_bound (b : Bool) (k : ℕ) (a t : ℝ) (ht : 0 ≤ t) :
    weightedAmplitude (selectedTerms PlainFold44.tableCost b k PlainHead13.headPrimes)
      (primitiveWeight a t) ≤
      (a*(extendedBase b k).1 + t*(1/8:ℝ)*((extendedBase b k).2:ℝ)/2)/5760 := by
  by_cases hk : k ≤ 256
  · simpa only [extendedBase, Nat.min_eq_left hk] using
      PlainHead13Amplitude.base_bound b k hk a t ht
  · have hlarge : 256 ≤ k := by omega
    have heq := selectedTerms_stable PlainFold44.tableCost PlainHead13.headPrimes
      b b k 256 (lt_of_lt_of_le head_cost_below_256 hlarge) head_cost_below_256
    rw [heq]
    simpa only [extendedBase, Nat.min_eq_right hlarge] using
      PlainHead13Amplitude.base_bound b 256 (by omega) a t ht

#print axioms selectedTerms_stable
#print axioms base_bound
end
end Section4.Next361HeadSaturation
