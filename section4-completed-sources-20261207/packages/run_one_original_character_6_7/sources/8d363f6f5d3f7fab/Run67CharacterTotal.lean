import Section4Integration.Run67GroupTotals.G0
import Section4Integration.Run67GroupTotals.G1
import Section4Integration.Run67GroupTotals.G2
import Section4Integration.Run67GroupTotals.G3
import Section4Integration.Run67GroupTotals.G4

/-! Complete character bounds for the unchanged original paperCells 6 and 7.
The shared rectangle, Q gates and all finite conductor certificates are closed.
Only original-cell membership is assumed by the public character theorem. -/
namespace Section4Integration.Run67CharacterTotal
open Section4 Section4.Strategy
open Run1CharacterParameters Run1OwnedGroups Run1GroupedCharacters
open Run67ConductorLiterals.Normalized Run67MeanLedger
open Run2CharacterIntervalReuse
open FirstCellSignedCumulativeCertificate (config)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def groupUpper : Fin 5 → ℚ :=
  ![43810653884/10^6,51127759869/10^6,81095688262/10^6,78785381558/10^6,86160760885/10^6]

theorem actual_group_integral_le (N : ℕ) (i : Fin 2) (j : Fin 5) :
    meanLedgerIntegral N i j config ≤ (groupUpper j:ℝ) := by
  fin_cases j
  · convert Run67GroupTotals.G0.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run67GroupTotals.G1.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run67GroupTotals.G2.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run67GroupTotals.G3.integral_le N i using 1 <;> norm_num [groupUpper]
  · convert Run67GroupTotals.G4.integral_le N i using 1 <;> norm_num [groupUpper]

theorem integral_sum_le (N : ℕ) (i : Fin 2) :
    (∑ j : Fin 5, meanLedgerIntegral N i j config) ≤ (340980244458:ℝ)/10^6 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => actual_group_integral_le N i j)
  apply h.trans
  norm_num [groupUpper,Fin.sum_univ_succ]

theorem actualIntegralTotal_le {N : ℕ} (i : Fin 2)
    (hc : InCell (cell (sourceIndex i)) N) :
    actualIntegralTotal N (sourceIndex i) ≤ (340980244458:ℝ)/10^6 := by
  have hN := Run1MeanEulerNormalization.original_cell_pos (sourceIndex i) hc
  have hb := ((cell_contains_iff (sourceIndex i) N).mp hc).2
  apply le_trans _ (integral_sum_le N i)
  apply Finset.sum_le_sum
  intro j _
  exact Run67MeanLedger.integralFee_div_le_meanLedgerIntegral N hN i j hb config

/-- Unchanged original budget, with no unprovided finite numerical premise. -/
theorem normalizedCharacters_le_original {N : ℕ} (i : Fin 2)
    (hc : InCell (cell (sourceIndex i)) N) :
    (Real.log (N:ℝ) / Run1MeanEulerNormalization.sourceMass N (sourceIndex i)) *
      (∑ j : Fin 5, ‖groupNonprincipal N (sourceIndex i) j‖) ≤
        (characterAllowance (sourceIndex i):ℝ) := by
  apply normalizedCharacters_le_original_of_integral_cap (sourceIndex i)
    (by change 2 ≤ i.val + 6; omega) hc
  exact (actualIntegralTotal_le i hc).trans (by norm_num [sharedIntegralCap,index2IntegralCap])

/-- Continuous original index range 6..7, packaged for the existing interval API. -/
theorem uniformIntegralBound : UniformIntegralBound 6 7 := by
  intro i h3 h4 N hc
  let k : Fin 2 := ⟨i.val-6,by omega⟩
  have he : sourceIndex k = i := by apply Fin.ext; change i.val-6+6=i.val; omega
  rw [← he] at hc ⊢
  exact (actualIntegralTotal_le k hc).trans (by norm_num [sharedIntegralCap,index2IntegralCap])

theorem interval_character_budget (i : Fin 16) (h3 : 6 ≤ i.val) (h4 : i.val ≤ 7)
    {N : ℕ} (hc : InCell (cell i) N) :
    (Real.log (N:ℝ) / Run1MeanEulerNormalization.sourceMass N i) *
      (∑ j : Fin 5, ‖groupNonprincipal N i j‖) ≤ (characterAllowance i:ℝ) :=
  Run2CharacterIntervalReuse.interval_character_budget (by omega) uniformIntegralBound i h3 h4 hc

theorem index6_printed {N : ℕ} (hc : InCell (cell 6) N) :
    (Real.log (N:ℝ) / Run1MeanEulerNormalization.sourceMass N 6) *
      (∑ j : Fin 5, ‖groupNonprincipal N 6 j‖) ≤ (6297121:ℝ)/10^9 := by
  have h := normalizedCharacters_le_original (0:Fin 2) hc
  rw [show sourceIndex (0:Fin 2) = Run67ParameterBridge.sourceIndex 0 from rfl,
    Run67ParameterBridge.allowance_eq_original] at h
  simpa [Run67ParameterBridge.originalAllowance,Run67ParameterBridge.sourceIndex] using h

theorem index7_printed {N : ℕ} (hc : InCell (cell 7) N) :
    (Real.log (N:ℝ) / Run1MeanEulerNormalization.sourceMass N 7) *
      (∑ j : Fin 5, ‖groupNonprincipal N 7 j‖) ≤ (5898781:ℝ)/10^9 := by
  have h := normalizedCharacters_le_original (1:Fin 2) hc
  rw [show sourceIndex (1:Fin 2) = Run67ParameterBridge.sourceIndex 1 from rfl,
    Run67ParameterBridge.allowance_eq_original] at h
  simpa [Run67ParameterBridge.originalAllowance,Run67ParameterBridge.sourceIndex] using h

end
end Section4Integration.Run67CharacterTotal
