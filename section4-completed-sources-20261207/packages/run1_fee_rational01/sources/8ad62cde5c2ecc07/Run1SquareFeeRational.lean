import Section4Integration.Run1FeeRational

/-! One-sided use of the actual pair/square minimum.  This does not posit an
r-window bound: the original minimum is bounded by its square branch, and
only the real q variance and primitive fibre cardinality need certificates. -/
namespace Section4Integration.Run1SquareFeeRational
open Section4Integration.Run1FeeRational
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1FiniteMeans Section4Integration.Run1SignedEnvelope
open Section4Integration.Run1MeanIntegral Section4Integration.Run1MeanLedger
open FirstCellCharacterAverage
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem squareFee_le (N : ℕ) (i : Fin 2) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ Run1OwnedGroups.ownedQ N (sourceIndex i) j) (f : ℕ)
    (C : VariableConfig) (A B v : ℚ)
    (hA : averagedA C f (sourceIndex i) j ≤ (A:ℝ))
    (hB : averagedB C (sourceIndex i) j ≤ (B:ℝ))
    (hs : squareFactor N i j Q hQ f ≤ (v:ℝ)) :
    squareFee N i j Q hQ f C ≤ (v * squareKernel i A B:ℚ) := by
  have ha := averagedA_nonneg C f (sourceIndex i) j
  have hb := averagedB_nonneg C (sourceIndex i) j
  have hv := (squareFactor_nonneg N i j Q hQ f).trans hs
  have hAA := ha.trans hA
  have hBB := hb.trans hB
  have hk0 : (0:ℝ) ≤ (k0 i:ℝ) := by exact_mod_cast (coefficients_nonneg i).1
  have hk1 : (0:ℝ) ≤ (k1 i:ℝ) := by exact_mod_cast (coefficients_nonneg i).2.1
  have hk2 : (0:ℝ) ≤ (k2 i:ℝ) := by exact_mod_cast (coefficients_nonneg i).2.2
  unfold squareFee
  rw [actual_square_kernel]
  simp only [squareKernel, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat]
  gcongr

/-- The Q intersection is exactly the one used by the true meanFee. -/
theorem meanFee_le_square (N : ℕ) (i : Fin 2) (j : Fin 5) (Q : Finset ℕ) (f : ℕ)
    (C : VariableConfig) (A B q ρ v : ℚ)
    (hA : averagedA C f (sourceIndex i) j ≤ (A:ℝ))
    (hB : averagedB C (sourceIndex i) j ≤ (B:ℝ))
    (hq : variance (qWindow N (sourceIndex i) j
      (Q ∩ Run1OwnedGroups.ownedQ N (sourceIndex i) j) Finset.inter_subset_right) f ≤ (q:ℝ))
    (hρ : ((conductorFibre f).card:ℝ) ≤ (ρ:ℝ))
    (hρ0 : 0 ≤ ρ) (hv : 0 ≤ v) (hv2 : ρ*q ≤ v^2) :
    meanFee N i j Q f C ≤ (v * squareKernel i A B:ℚ) := by
  have hs : squareFactor N i j
      (Q ∩ Run1OwnedGroups.ownedQ N (sourceIndex i) j)
      Finset.inter_subset_right f ≤ (v:ℝ) :=
    sqrt_product_le hρ hq hρ0 hv hv2
  exact (min_le_right _ _).trans (squareFee_le N i j
    (Q ∩ Run1OwnedGroups.ownedQ N (sourceIndex i) j) Finset.inter_subset_right
    f C A B v hA hB hs)

end
end Section4Integration.Run1SquareFeeRational
