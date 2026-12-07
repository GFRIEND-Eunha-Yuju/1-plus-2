import Section4Integration.Run5NextGroupTotals.G0
import Section4Integration.Run5NextGroupTotals.G1
import Section4Integration.Run5NextGroupTotals.G2
import Section4Integration.Run5NextGroupTotals.G3
import Section4Integration.Run5NextGroupTotals.G4

/-! Complete character bounds for the unchanged original paperCells 5.
The shared rectangle, Q gates and all finite conductor certificates are closed.
Only original-cell membership is assumed by the public character theorem. -/
namespace Section4Integration.Run5NextCharacterTotal
open Section4 Section4.Strategy
open Run1CharacterParameters Run1OwnedGroups Run1GroupedCharacters
open Run5NextConductorLiterals.Normalized Run5NextMeanLedger
open Run2CharacterIntervalReuse
open FirstCellSignedCumulativeCertificate (config)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def groupUpper : Fin 5 → ℚ :=
  ![42342358854/10^6,49805594519/10^6,79671952683/10^6,77576453166/10^6,84919182079/10^6]

theorem actual_group_integral_le (N : ℕ) (i : Fin 1) (j : Fin 5) :
    meanLedgerIntegral N i j config ≤ (groupUpper j:ℝ) := by
  fin_cases j
  · convert Run5NextGroupTotals.G0.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run5NextGroupTotals.G1.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run5NextGroupTotals.G2.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run5NextGroupTotals.G3.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run5NextGroupTotals.G4.integral_le N i using 1 <;> norm_num [groupUpper]

theorem integral_sum_le (N : ℕ) (i : Fin 1) :
    (∑ j : Fin 5, meanLedgerIntegral N i j config) ≤ (334315541301:ℝ)/10^6 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => actual_group_integral_le N i j)
  apply h.trans
  norm_num [groupUpper,Fin.sum_univ_succ]

theorem actualIntegralTotal_le {N : ℕ} (i : Fin 1)
    (hc : InCell (cell (sourceIndex i)) N) :
    actualIntegralTotal N (sourceIndex i) ≤ (334315541301:ℝ)/10^6 := by
  have hN := Run1MeanEulerNormalization.original_cell_pos (sourceIndex i) hc
  have hb := ((cell_contains_iff (sourceIndex i) N).mp hc).2
  apply le_trans _ (integral_sum_le N i)
  apply Finset.sum_le_sum
  intro j _
  exact Run5NextMeanLedger.integralFee_div_le_meanLedgerIntegral N hN i j hb config

/-- Unchanged original budget, with no unprovided finite numerical premise. -/
theorem normalizedCharacters_le_original {N : ℕ} (i : Fin 1)
    (hc : InCell (cell (sourceIndex i)) N) :
    (Real.log (N:ℝ) / Run1MeanEulerNormalization.sourceMass N (sourceIndex i)) *
      (∑ j : Fin 5, ‖groupNonprincipal N (sourceIndex i) j‖) ≤
        (characterAllowance (sourceIndex i):ℝ) := by
  apply normalizedCharacters_le_original_of_integral_cap (sourceIndex i)
    (by change 2 ≤ i.val + 5; omega) hc
  exact (actualIntegralTotal_le i hc).trans (by norm_num [sharedIntegralCap,index2IntegralCap])

/-- Continuous original index range 5, packaged for the existing interval API. -/
theorem uniformIntegralBound : UniformIntegralBound 5 5 := by
  intro i h3 h4 N hc
  let k : Fin 1 := ⟨i.val-5,by omega⟩
  have he : sourceIndex k = i := by apply Fin.ext; change i.val-5+5=i.val; omega
  rw [← he] at hc ⊢
  exact (actualIntegralTotal_le k hc).trans (by norm_num [sharedIntegralCap,index2IntegralCap])

theorem interval_character_budget (i : Fin 16) (h3 : 5 ≤ i.val) (h4 : i.val ≤ 5)
    {N : ℕ} (hc : InCell (cell i) N) :
    (Real.log (N:ℝ) / Run1MeanEulerNormalization.sourceMass N i) *
      (∑ j : Fin 5, ‖groupNonprincipal N i j‖) ≤ (characterAllowance i:ℝ) :=
  Run2CharacterIntervalReuse.interval_character_budget (by omega) uniformIntegralBound i h3 h4 hc

theorem index5_printed {N : ℕ} (hc : InCell (cell 5) N) :
    (Real.log (N:ℝ) / Run1MeanEulerNormalization.sourceMass N 5) *
      (∑ j : Fin 5, ‖groupNonprincipal N 5 j‖) ≤ (6601766:ℝ)/10^9 := by
  have h := normalizedCharacters_le_original (0:Fin 1) hc
  rw [show sourceIndex (0:Fin 1) = Run5NextParameterBridge.sourceIndex 0 from rfl,
    Run5NextParameterBridge.allowance_eq_original] at h
  simpa [Run5NextParameterBridge.originalAllowance,Run5NextParameterBridge.sourceIndex] using h

end
end Section4Integration.Run5NextCharacterTotal
