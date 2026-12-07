import Section4Integration.Run1SquareFeeRational
import Section4Integration.Run1Q0MomentRational
import Section4Integration.FirstCellConductorProducts
import Section4Integration.FirstCellPrimeLogRational

/-! Exact rational form of the already-certified original-cell-1/group-0
q variance. Generic squarefree product lemmas are reused; first-cell row
membership is deliberately not reused for the new 687-row support. -/
namespace Section4Integration.Run1Q0ConductorRational
open Section4 Section4.FiniteRosser Section4.RosserArithmetic
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1CharacterParameters Section4Integration.Run1FiniteMeans
open Section4Integration.Run1Q0MomentRational
open Section4Integration.Run1SquareFeeRational Section4Integration.Run1FeeRational
open Section4Integration.FirstCellConductorProducts
open Section4Integration.FirstCellPrimeLogRational
open Section4Integration.Run1SignedEnvelope Section4Integration.Run1MeanLedger
open FirstCellCharacterAverage
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

/-- Executable exact version of the actual q-variance ceiling. -/
def qVariance (ds : List ℕ) : ℚ :=
  (phi ds:ℚ) * min (diagonalUpper + companionUpper / (ds.prod:ℚ))
    (diagonalUpper * ((primitiveCount ds:ℚ) / (phi ds:ℚ)) +
      min (diagonalUpper * spanUpper / 2) companionUpper *
        ((spacingNumerator ds:ℚ) / ((ds.prod:ℚ)*(phi ds:ℚ))))

theorem actual_variance_le (N : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ Run1OwnedGroups.ownedQ N 1 0) (ds : List ℕ)
    (hn : ds.Nodup) (hp : PrimeTable ds) :
    variance (qWindow N 1 0 Q hQ) ds.prod ≤ (qVariance ds:ℝ) := by
  have h := actual_variance_le_rational N Q hQ ds.prod
  rw [totient_eq_phi hn hp] at h
  simpa only [qVariance, rationalCeiling, density_eq hn hp, correction_eq hn hp,
    Rat.cast_mul, Rat.cast_min, Rat.cast_add, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat] using h

theorem row_primeChain (j : Fin 5) {ds : List ℕ} {z : ℤ}
    (hrow : (ds,z) ∈ rows j) : ds.Nodup ∧ PrimeTable ds := by
  have hd := (row_spec j hrow).1
  rw [← tableChains_eq_chains] at hd
  have hsub := ((mem_selections_iff Section4.PrunedSelectedPrimeBindings.tableCost
    (Section4Integration.FirstCellConductorLedger.tablePrimes j) ds true
    (capacity j)).mp hd).1
  exact ⟨(Section4Integration.FirstCellConductorLedger.tablePrimes_nodup j).sublist hsub,
    (Section4Integration.FirstCellConductorLedger.tablePrimes_primeTable j).sublist hsub⟩

theorem row_log_support (j : Fin 5) {ds : List ℕ} {z : ℤ}
    (hrow : (ds,z) ∈ rows j) : ∀ p ∈ ds, p ∈ primes := by
  have hd := (row_spec j hrow).1
  rw [← tableChains_eq_chains] at hd
  have hsub := ((mem_selections_iff Section4.PrunedSelectedPrimeBindings.tableCost
    (Section4Integration.FirstCellConductorLedger.tablePrimes j) ds true
    (capacity j)).mp hd).1
  have htable : ∀ p ∈ Section4Integration.FirstCellConductorLedger.tablePrimes j,
      p ∈ primes := by
    fin_cases j <;> decide +kernel
  exact fun p hp => htable p (hsub.subset hp)

/-- No r certificate occurs in this consumer. A/B bounds remain explicit until
joined to the independently checked shifted-envelope implementation. -/
theorem actual_meanFee_le (N : ℕ) (Q : Finset ℕ) (ds : List ℕ)
    (hn : ds.Nodup) (hp : PrimeTable ds) (C : VariableConfig) (A B v : ℚ)
    (hA : averagedA C ds.prod 1 0 ≤ (A:ℝ))
    (hB : averagedB C 1 0 ≤ (B:ℝ))
    (hv : 0 ≤ v) (hv2 : (primitiveCount ds:ℚ)*qVariance ds ≤ v^2) :
    meanFee N 0 0 Q ds.prod C ≤ (v * squareKernel 0 A B:ℚ) := by
  apply meanFee_le_square N 0 0 Q ds.prod C A B (qVariance ds)
    (primitiveCount ds:ℚ) v hA hB
  · exact actual_variance_le N _ Finset.inter_subset_right ds hn hp
  · rw [conductorFibre_card_eq hn hp]
    simp only [Rat.cast_natCast, le_refl]
  · positivity
  · exact hv
  · exact hv2

end
end Section4Integration.Run1Q0ConductorRational
