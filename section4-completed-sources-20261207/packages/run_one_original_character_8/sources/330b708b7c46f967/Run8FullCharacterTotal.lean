import Section4Integration.Run8FullGroupTotals.G0
import Section4Integration.Run8FullGroupTotals.G1
import Section4Integration.Run8FullGroupTotals.G2
import Section4Integration.Run8FullGroupTotals.G3
import Section4Integration.Run8FullGroupTotals.G4
import Section4Integration.Run8FullBudgetConnection

/-! Full original index8 character budget, with unchanged source and allowance.
All signed cumulative, full-Q, exceptional-Q and conductor row premises are
provided by the imported certificates, not exported as unpaid hypotheses. -/
namespace Section4Integration.Run8FullCharacterTotal
open Section4 Section4.Strategy
open Run1CharacterParameters Run1OwnedGroups Run1GroupedCharacters
open Run8FullConductorLiterals.Normalized Run8FullMeanLedger
open Run2CharacterIntervalReuse Run8Prefactor Run8FullBudgetNumerals
open FirstCellSignedCumulativeCertificate (config)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def groupUpper : Fin 5 → ℚ :=
  ![478189823755/10^6,44917979702/10^6,69818606981/10^6,67949329921/10^6,73451071949/10^6]

theorem actual_group_integral_le (N : ℕ) (i : Fin 1) (j : Fin 5) :
    meanLedgerIntegral N i j config ≤ (groupUpper j:ℝ) := by
  fin_cases j
  · convert Run8FullGroupTotals.G0.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run8FullGroupTotals.G1.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run8FullGroupTotals.G2.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run8FullGroupTotals.G3.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run8FullGroupTotals.G4.integral_le N i using 1 <;> norm_num [groupUpper]

theorem integral_sum_le (N : ℕ) (i : Fin 1) :
    (∑ j : Fin 5, meanLedgerIntegral N i j config) ≤ (734326812308:ℝ)/10^6 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => actual_group_integral_le N i j)
  apply h.trans
  norm_num [groupUpper,Fin.sum_univ_succ]

theorem actualIntegralTotal_le {N : ℕ} (i : Fin 1)
    (hc : InCell (cell (sourceIndex i)) N) :
    actualIntegralTotal N (sourceIndex i) ≤ (integralCap:ℝ) := by
  have hN := Run1MeanEulerNormalization.original_cell_pos (sourceIndex i) hc
  have hb := ((cell_contains_iff (sourceIndex i) N).mp hc).2
  apply le_trans _ ((integral_sum_le N i).trans (by norm_num [integralCap]))
  apply Finset.sum_le_sum
  intro j _
  exact integralFee_div_le_meanLedgerIntegral N hN i j hb config

/-- Only actual membership in the original cell remains as a premise. -/
theorem normalizedCharacters_le_original {N : ℕ} (i : Fin 1)
    (hc : InCell (cell (sourceIndex i)) N) :
    (Real.log (N:ℝ) / Run1MeanEulerNormalization.sourceMass N (sourceIndex i)) *
      (∑ j : Fin 5, ‖groupNonprincipal N (sourceIndex i) j‖) ≤
        (characterAllowance (sourceIndex i):ℝ) := by
  have hs : sourceIndex i = (8:Fin 16) := by fin_cases i; rfl
  have hIntegral := actualIntegralTotal_le i hc
  simp only [hs] at hc hIntegral ⊢
  exact Run8FullBudgetConnection.normalizedCharacters_le_original_of_integral_le hc hIntegral

theorem index8_printed {N : ℕ} (hc : InCell (cell 8) N) :
    (Real.log (N:ℝ) / Run1MeanEulerNormalization.sourceMass N 8) *
      (∑ j : Fin 5, ‖groupNonprincipal N 8 j‖) ≤ (11590740:ℝ)/10^9 := by
  exact Run8FullBudgetConnection.index8_printed_of_integral_le hc
    (actualIntegralTotal_le (0:Fin 1) hc)

end
end Section4Integration.Run8FullCharacterTotal
