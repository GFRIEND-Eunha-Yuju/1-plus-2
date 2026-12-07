import Section4Integration.Run1MeanLedger
import Section4Integration.SelectedSurvival

/-! Exact source Euler normalization for the original Run1 cells.
The survival comparison covers all sixteen original cells. The mean-ledger
consumer covers original indices 1 and 2 only. Its true integrals, capacities,
all exceptional LCM rows and +4/5 support remain unchanged. No numerical
principal, character, or combined printed budget is discharged here. -/
namespace Section4Integration.Run1MeanEulerNormalization

open Section4 Section4.Strategy Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.SourcePrimeDensity
open Section4Integration.RosserDeletionDiscount
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1LedgerConsumer
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1MeanLedger
open Section4Integration.Run1GroupedCharacters
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Original switch cutoffs dominate the original ordinary cutoff. -/
theorem source_zIndex_le_selected (i : Fin 16) (j : Fin 5) :
    (strategy i).zIndex ≤ (selectedSwitch i j).cutoffIndex := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Selected survival is exactly the Euler product with actual N-deletions. -/
theorem selected_survival_eq_product (N : ℕ) (i : Fin 16) (j : Fin 5) :
    survival (selectedPrimes N i j).toFinset =
      eulerProduct N (Real.exp ((strategy i).step * (selectedSwitch i j).cutoffIndex)) := by
  have hn : (selectedPrimes N i j).Nodup :=
    completePrimes_nodup N (strategy i).step (selectedSwitch i j).cutoffIndex
  have hd : ∀ p ∈ selectedPrimes N i j, 3 ≤ p ∧ ¬p ∣ N := by
    intro p hp
    have h := (mem_selectedPrimes N p i j).mp hp
    exact ⟨h.2.1, h.2.2.2⟩
  rw [SelectedSurvival.survival_eq_eulerVolume hn hd]
  exact eulerVolume_eq_eulerProduct hn
    (completePrimes_toFinset N (strategy i).step (selectedSwitch i j).cutoffIndex)

/-- No first-cell cutoff substitution and no extra Euler loss. -/
theorem selected_survival_le_source (N : ℕ) (i : Fin 16) (j : Fin 5) :
    survival (selectedPrimes N i j).toFinset ≤ eulerProduct N (paperZ (cell i)) := by
  rw [selected_survival_eq_product]
  apply SelectedMassComparison.eulerProduct_antitone_cutoff
  rw [source_z]
  unfold SourceStrategy.z
  apply Real.exp_le_exp.mpr
  rw [source_step]
  have h : ((strategy i).zIndex : ℝ) ≤ (selectedSwitch i j).cutoffIndex := by
    exact_mod_cast source_zIndex_le_selected i j
  nlinarith

/-- This is the original quadratic mass, not a selected-table surrogate. -/
def sourceMass (N : ℕ) (i : Fin 16) : ℝ :=
  normalizingMass (quadraticCell (cell i)) N (paperZ (cell i))

theorem sourceMass_eq (N : ℕ) (i : Fin 16) :
    sourceMass N i = (N : ℝ) / 6 * eulerProduct N (paperZ (cell i)) := by
  unfold sourceMass
  rw [source_quadratic]
  simp only [normalizingMass, ↓reduceIte]

theorem original_cell_pos {N : ℕ} (i : Fin 16) (hc : InCell (cell i) N) : 0 < N := by
  have hlo : (0 : ℝ) < (logLeft i : ℝ) := by
    simp only [logLeft, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
    positivity
  have hlog := hlo.trans_le ((cell_contains_iff i N).mp hc).1
  apply Nat.pos_of_ne_zero
  intro hz
  simp [hz] at hlog

/-- Exact square-root cancellation, with no endpoint approximation. -/
theorem sqrt_normalization {x : ℝ} (hx : 0 < x) (L : ℝ) :
    (6 * L / x) * (Real.sqrt x / (2 * Real.pi)) =
      (6 * L / Real.sqrt x) / (2 * Real.pi) := by
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hdiv : Real.sqrt x / x = 1 / Real.sqrt x := by
    apply (div_eq_div_iff hx.ne' hs).mpr
    simpa only [one_mul] using Real.mul_self_sqrt hx.le
  calc
    _ = (6 * L / (2 * Real.pi)) * (Real.sqrt x / x) := by ring
    _ = (6 * L / (2 * Real.pi)) * (1 / Real.sqrt x) := by rw [hdiv]
    _ = _ := by ring

/-- Actual group, actual source normalization, and the unchanged mean ledger. -/
theorem normalized_group_le {N : ℕ} (i : Fin 2) (j : Fin 5)
    (hc : InCell (cell (sourceIndex i)) N) (C : VariableConfig) :
    Real.log (N : ℝ) * ‖groupNonprincipal N (sourceIndex i) j‖ /
        sourceMass N (sourceIndex i) ≤
      ((6 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) / (2 * Real.pi)) *
        meanLedgerIntegral N i j C := by
  have hN := original_cell_pos (sourceIndex i) hc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hb := ((cell_contains_iff (sourceIndex i) N).mp hc).2
  have hcoef : 0 ≤ 6 * Real.log (N : ℝ) / (N : ℝ) := by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg N)) hNr.le
  have hden := selected_survival_pos N i j
  have heuler := selected_survival_le_source N (sourceIndex i) j
  have hgroup := groupNonprincipal_norm_le_meanLedgerIntegral N hN i j hb C
  have hdiv : ‖groupNonprincipal N (sourceIndex i) j‖ /
      survival (selected N i j).toFinset ≤
      Real.sqrt (N : ℝ) / (2 * Real.pi) * meanLedgerIntegral N i j C := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hgroup]
  calc
    _ = (6 * Real.log (N : ℝ) / (N : ℝ)) *
        (‖groupNonprincipal N (sourceIndex i) j‖ /
          eulerProduct N (paperZ (cell (sourceIndex i)))) := by
      rw [sourceMass_eq]
      ring
    _ ≤ (6 * Real.log (N : ℝ) / (N : ℝ)) *
        (‖groupNonprincipal N (sourceIndex i) j‖ /
          survival (selected N i j).toFinset) := by
      apply mul_le_mul_of_nonneg_left _ hcoef
      exact div_le_div_of_nonneg_left (norm_nonneg _) hden heuler
    _ ≤ (6 * Real.log (N : ℝ) / (N : ℝ)) *
        (Real.sqrt (N : ℝ) / (2 * Real.pi) * meanLedgerIntegral N i j C) :=
      mul_le_mul_of_nonneg_left hdiv hcoef
    _ = _ := by rw [← mul_assoc, sqrt_normalization hNr]

/-- The normalized five-group character sum of each of original cells 1 and 2.
No rational budget is asserted. All remaining true integrals stay explicit. -/
theorem normalized_character_sum_le {N : ℕ} (i : Fin 2)
    (hc : InCell (cell (sourceIndex i)) N) (C : VariableConfig) :
    (Real.log (N : ℝ) / sourceMass N (sourceIndex i)) *
        ∑ j : Fin 5, ‖groupNonprincipal N (sourceIndex i) j‖ ≤
      ((6 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) / (2 * Real.pi)) *
        ∑ j : Fin 5, meanLedgerIntegral N i j C := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [div_mul_eq_mul_div] using normalized_group_le i j hc C

end
end Section4Integration.Run1MeanEulerNormalization
