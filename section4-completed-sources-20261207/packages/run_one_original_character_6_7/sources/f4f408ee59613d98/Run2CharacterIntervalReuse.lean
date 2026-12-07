import Section4Integration.Run2CharacterTotal

/-!
Reusable source-preserving character interfaces for original Run1 cells.
The new numerical transfer theorem is conditional on an explicit bound for
actual signed conductor integrals. No new cell character budget is discharged.
The frozen index2 certificate is imported without recompiling its Numeric files.
-/
namespace Section4Integration.Run2CharacterIntervalReuse
open Section4 Section4.Strategy Section4.RosserDensityGap
open Run1CharacterParameters Run1OwnedGroups Run1GroupedCharacters
open Run1MeanEulerNormalization Run1CharacterPrefactors
open RosserDeletionDiscount
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

/-- Read the unchanged allowance from the original source cell. -/
def characterAllowance (i : Fin 16) : ℚ := (cell i).character / valueScale

/-- The existing integral certificate, in its original units. -/
def index2IntegralCap : ℚ := 234247378942 / 10^6

/-- Fifty percent integral growth still fits every source allowance after index2. -/
def sharedIntegralCap : ℚ := (3/2) * index2IntegralCap

def sharedPrefactor : ℚ := 167625206 / 10^16

theorem original_index2_allowance : characterAllowance 2 = 7968326 / 10^9 := by
  norm_num [characterAllowance, cell, entry, strategyRun001, valueScale]

theorem original_allowance_floor (i : Fin 16) :
    (5898781 : ℚ) / 10^9 ≤ characterAllowance i := by
  fin_cases i <;> norm_num [characterAllowance, cell, entry, strategyRun001, valueScale]

theorem shared_cap_fits_original (i : Fin 16) :
    sharedPrefactor * sharedIntegralCap ≤ characterAllowance i := by
  apply le_trans _ (original_allowance_floor i)
  norm_num [sharedPrefactor, sharedIntegralCap, index2IntegralCap]

/-- The true N-deleted prime list depends on the selected cutoff and common step. -/
theorem selectedPrimes_eq_of_cutoff_eq (N : ℕ) (i k : Fin 16) (j l : Fin 5)
    (h : (selectedSwitch i j).cutoffIndex = (selectedSwitch k l).cutoffIndex) :
    selectedPrimes N i j = selectedPrimes N k l := by
  unfold selectedPrimes
  rw [source_step i, source_step k, h]

theorem exactConductors_eq_of_cutoff_eq (N : ℕ) (i k : Fin 16) (j l : Fin 5)
    (h : (selectedSwitch i j).cutoffIndex = (selectedSwitch k l).cutoffIndex) :
    Run1ConductorIntegral.exactConductors N i j =
      Run1ConductorIntegral.exactConductors N k l := by
  unfold Run1ConductorIntegral.exactConductors
  rw [selectedPrimes_eq_of_cutoff_eq N i k j l h]

/-- Includes the retained prime gate, for every actual N, q, and conductor. -/
theorem qWeight_eq_of_switch_data (N : ℕ) (i k : Fin 16) (j l : Fin 5)
    (hcut : (selectedSwitch i j).cutoffIndex = (selectedSwitch k l).cutoffIndex)
    (hcap : (selectedSwitch i j).capacity = (selectedSwitch k l).capacity)
    (f q : ℕ) :
    Run1RetainedIntegral.qWeight N i j f q = Run1RetainedIntegral.qWeight N k l f q := by
  unfold Run1RetainedIntegral.qWeight
  rw [source_step i, source_step k, hcap, selectedPrimes_eq_of_cutoff_eq N i k j l hcut]

theorem switches_three_four (j l : Fin 5) : selectedSwitch 3 j = selectedSwitch 4 l := by
  fin_cases j <;> fin_cases l <;> decide +kernel

theorem selectedPrimes_three_four (N : ℕ) (j l : Fin 5) :
    selectedPrimes N 3 j = selectedPrimes N 4 l :=
  selectedPrimes_eq_of_cutoff_eq N 3 4 j l (congrArg SwitchChoice.cutoffIndex (switches_three_four j l))

theorem qWeight_three_four (N : ℕ) (j l : Fin 5) (f q : ℕ) :
    Run1RetainedIntegral.qWeight N 3 j f q = Run1RetainedIntegral.qWeight N 4 l f q :=
  qWeight_eq_of_switch_data N 3 4 j l
    (congrArg SwitchChoice.cutoffIndex (switches_three_four j l))
    (congrArg SwitchChoice.capacity (switches_three_four j l)) f q

theorem qBounds_three_four (j : Fin 5) :
    qLeft 3 j = qLeft 4 j ∧ qRight 3 j = qRight 4 j := by
  fin_cases j <;> norm_num [qLeft, qRight, cut64, base64, top64, strategy, entry, strategyRun001]

theorem ownedQ_three_four (N : ℕ) (j : Fin 5) : ownedQ N 3 j = ownedQ N 4 j := by
  unfold ownedQ
  rw [(qBounds_three_four j).1, (qBounds_three_four j).2]

/-- Only a translation, not an equality of the r/s windows or their prime sets. -/
theorem window_three_four_translation (j : Fin 5) :
    (window 4 j).lower = (window 3 j).lower + 1/16 ∧
    (window 4 j).middle = (window 3 j).middle + 1/16 ∧
    (window 4 j).upper = (window 3 j).upper + 1/16 ∧
    (window 4 j).transition = (window 3 j).transition := by
  fin_cases j <;> norm_num [window, transition, middle, upper, logY, logRight,
    qLeft, cut64, base64, top64, strategy, entry, strategyRun001]

/-- Original exact-conductor fees, normalized by the actual selected survival.
Both complementary-pair and broad-square fees, and all gates, remain inside. -/
def actualIntegralTotal (N : ℕ) (i : Fin 16) : ℝ :=
  ∑ j : Fin 5, Run1GroupedIntegral.integralFee N i j /
    survival (selectedPrimes N i j).toFinset

theorem selectedSurvival_pos (N : ℕ) (i : Fin 16) (j : Fin 5) :
    0 < survival (selectedPrimes N i j).toFinset := by
  apply survival_pos
  intro p hp
  exact ((mem_selectedPrimes N p i j).mp (List.mem_toFinset.mp hp)).2.1

theorem actualIntegralTotal_nonneg (N : ℕ) (i : Fin 16) : 0 ≤ actualIntegralTotal N i := by
  apply Finset.sum_nonneg
  intro j _
  exact div_nonneg (Run1GroupedIntegral.integralFee_nonneg N i j)
    (selectedSurvival_pos N i j).le

/-- All sixteen original source normalizations, with the true signed integrals. -/
theorem normalized_group_le_actualIntegral {N : ℕ} (i : Fin 16) (j : Fin 5)
    (hc : InCell (cell i) N) :
    Real.log (N : ℝ) * ‖groupNonprincipal N i j‖ / sourceMass N i ≤
      ((6 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) / (2 * Real.pi)) *
        (Run1GroupedIntegral.integralFee N i j / survival (selectedPrimes N i j).toFinset) := by
  have hN := original_cell_pos i hc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcoef : 0 ≤ 6 * Real.log (N : ℝ) / (N : ℝ) := by positivity
  have hd := selectedSurvival_pos N i j
  have heuler := selected_survival_le_source N i j
  have hg := Run1GroupedIntegral.groupNonprincipal_norm_le N i j hN
    ((cell_contains_iff i N).mp hc).2
  calc
    _ = (6 * Real.log (N : ℝ) / (N : ℝ)) *
        (‖groupNonprincipal N i j‖ / eulerProduct N (paperZ (cell i))) := by
          rw [sourceMass_eq]
          ring
    _ ≤ (6 * Real.log (N : ℝ) / (N : ℝ)) *
        (‖groupNonprincipal N i j‖ / survival (selectedPrimes N i j).toFinset) := by
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (norm_nonneg _) hd heuler) hcoef
    _ ≤ (6 * Real.log (N : ℝ) / (N : ℝ)) *
        ((Real.sqrt (N : ℝ) / (2 * Real.pi) * Run1GroupedIntegral.integralFee N i j) /
          survival (selectedPrimes N i j).toFinset) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hd.le) hcoef
    _ = ((6 * Real.log (N : ℝ) / (N : ℝ)) * (Real.sqrt (N : ℝ) / (2 * Real.pi))) *
        (Run1GroupedIntegral.integralFee N i j / survival (selectedPrimes N i j).toFinset) := by ring
    _ = _ := by rw [sqrt_normalization hNr]

theorem normalized_sum_le_actualIntegral {N : ℕ} (i : Fin 16)
    (hc : InCell (cell i) N) :
    (Real.log (N : ℝ) / sourceMass N i) * (∑ j : Fin 5, ‖groupNonprincipal N i j‖) ≤
      ((6 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) / (2 * Real.pi)) * actualIntegralTotal N i := by
  unfold actualIntegralTotal
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [div_mul_eq_mul_div] using normalized_group_le_actualIntegral i j hc

/-- Reuse the proved endpoint exponential; no new transcendental computation. -/
theorem shared_prefactor_le {N : ℕ} (i : Fin 16) (hi : 2 ≤ i.val)
    (hc : InCell (cell i) N) :
    ((6 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) / (2 * Real.pi)) ≤ (sharedPrefactor : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast original_cell_pos i hc
  have hlo : (lowerLog (1 : Fin 2) : ℝ) ≤ Real.log (N : ℝ) := by
    have hh := ((cell_contains_iff i N).mp hc).1
    have hi' : (2 : ℝ) ≤ i.val := by exact_mod_cast hi
    norm_num [lowerLog, logLeft] at hh ⊢
    linarith
  have heq : (Real.exp (Real.log (N : ℝ) / 2))^2 = (N : ℝ) := by
    rw [← Real.exp_nat_mul]
    convert Real.exp_log hNr using 1
    congr 1
    ring
  have hsqrt : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
    calc
      Real.sqrt (N : ℝ) = Real.sqrt ((Real.exp (Real.log (N : ℝ) / 2))^2) := by rw [heq]
      _ = Real.exp (Real.log (N : ℝ) / 2) := Real.sqrt_sq (Real.exp_nonneg _)
  rw [hsqrt]
  simpa [sharedPrefactor, prefactorNumerator] using real_prefactor_le (1 : Fin 2) hlo

theorem normalized_sum_le_shared_prefactor {N : ℕ} (i : Fin 16) (hi : 2 ≤ i.val)
    (hc : InCell (cell i) N) :
    (Real.log (N : ℝ) / sourceMass N i) * (∑ j : Fin 5, ‖groupNonprincipal N i j‖) ≤
      (sharedPrefactor : ℝ) * actualIntegralTotal N i :=
  (normalized_sum_le_actualIntegral i hc).trans
    (mul_le_mul_of_nonneg_right (shared_prefactor_le i hi hc) (actualIntegralTotal_nonneg N i))

/-- Index2's already certified cap bounds exactly the same integral object. -/
theorem actualIntegralTotal_index2_le {N : ℕ} (hc : InCell (cell 2) N) :
    actualIntegralTotal N 2 ≤ (index2IntegralCap : ℝ) := by
  have hN := original_cell_pos 2 hc
  have hb := ((cell_contains_iff 2 N).mp hc).2
  have hcap : (234247378942 / 10^6 : ℝ) = (index2IntegralCap : ℝ) := by
    norm_num [index2IntegralCap]
  rw [← hcap]
  apply le_trans _ (Run2CharacterTotal.integral_sum_le N)
  apply Finset.sum_le_sum
  intro j _
  have h := Run1MeanLedger.integralFee_div_le_meanLedgerIntegral N hN (1 : Fin 2) j
    (by simpa only [Run1ConductorLiterals.Normalized.sourceIndex_one] using hb)
    FirstCellSignedCumulativeCertificate.config
  simpa only [Run1LedgerConsumer.selected, Run1ConductorLiterals.Normalized.sourceIndex_one] using h

/-- A uniform analytic integral cap suffices on every original cell 2..15.
This is an interface: its integral premise has NOT been proved for the new cells. -/
theorem normalizedCharacters_le_original_of_integral_cap {N : ℕ} (i : Fin 16)
    (hi : 2 ≤ i.val) (hc : InCell (cell i) N)
    (hIntegral : actualIntegralTotal N i ≤ (sharedIntegralCap : ℝ)) :
    (Real.log (N : ℝ) / sourceMass N i) * (∑ j : Fin 5, ‖groupNonprincipal N i j‖) ≤
      (characterAllowance i : ℝ) := by
  apply (normalized_sum_le_shared_prefactor i hi hc).trans
  apply (mul_le_mul_of_nonneg_left hIntegral (by norm_num [sharedPrefactor])).trans
  exact_mod_cast shared_cap_fits_original i

/-- Package a parameter interval once; it retains the exact integral obligation. -/
def UniformIntegralBound (a b : ℕ) : Prop :=
  ∀ (i : Fin 16), a ≤ i.val → i.val ≤ b → ∀ (N : ℕ), InCell (cell i) N →
    actualIntegralTotal N i ≤ (sharedIntegralCap : ℝ)

theorem interval_character_budget {a b : ℕ} (ha : 2 ≤ a) (h : UniformIntegralBound a b)
    (i : Fin 16) (hia : a ≤ i.val) (hib : i.val ≤ b) {N : ℕ} (hc : InCell (cell i) N) :
    (Real.log (N : ℝ) / sourceMass N i) * (∑ j : Fin 5, ‖groupNonprincipal N i j‖) ≤
      (characterAllowance i : ℝ) :=
  normalizedCharacters_le_original_of_integral_cap i (ha.trans hia) hc (h i hia hib N hc)

end
end Section4Integration.Run2CharacterIntervalReuse
