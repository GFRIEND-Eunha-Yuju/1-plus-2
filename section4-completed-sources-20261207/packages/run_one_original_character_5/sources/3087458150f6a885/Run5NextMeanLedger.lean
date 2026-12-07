import Section4Integration.Run5NextMeanIntegral

/-! Original paperCell 5. Analytic reduction using the exact new
capacity202/cutoff67 table, retaining all signs and prime lcm gates.
This module alone is not a numerical budget certificate. -/
namespace Section4Integration.Run5NextMeanLedger
open Section4 Section4.RosserArithmetic Section4.RosserLocalDensity
open Section4.ConvertedLogMoments
open Section4Integration.RosserDeletionDiscount
open Section4Integration.Run1CharacterParameters Section4Integration.Run1OwnedGroups
open Section4Integration.Run1GroupedCharacters Section4Integration.Run1GroupedIntegral
open Section4Integration.Run5NextLedgerConsumer Section4Integration.Run5NextLedgerIntegral
open Section4Integration.Run5NextConductorLiterals.Normalized
open Section4Integration.Run5NextMeanIntegral Section4Integration.Run1SignedEnvelope
open Section4Integration.Run1ConductorIntegral (exactConductors)
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

theorem selected_prod_squarefree (N : ℕ) (i : Fin 1) (j : Fin 5) :
    Squarefree (selected N i j).prod := by
  have h := ChenSections.SharedWindows.squarefree_prime_product
    (selected N i j).toFinset
    (fun p hp => selected_primeTable N (sourceIndex i) j p (List.mem_toFinset.mp hp))
  simpa [List.prod_toFinset _ (selected_nodup N i j)] using h

private theorem odd_list_prod (ps : List ℕ) (h : ∀ p ∈ ps, Odd p) : Odd ps.prod := by
  induction ps with
  | nil => exact ⟨0, by simp⟩
  | cons p ps ih =>
    simpa only [List.prod_cons] using
      (h p List.mem_cons_self).mul (ih (fun q hq => h q (List.mem_cons_of_mem p hq)))

theorem selected_prod_odd (N : ℕ) (i : Fin 1) (j : Fin 5) :
    Odd (selected N i j).prod :=
  odd_list_prod _ fun p hp =>
    (selected_primeTable N (sourceIndex i) j p hp).odd_of_ne_two
      (by have := full_odd i j p ((selected_sublist N i j).subset hp); omega)

theorem exactConductors_squarefree {N f : ℕ} {i : Fin 1} {j : Fin 5}
    (hf : f ∈ exactConductors N (sourceIndex i) j) : Squarefree f :=
  Squarefree.squarefree_of_dvd
    (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1 (selected_prod_squarefree N i j)

theorem exactConductors_odd {N f : ℕ} {i : Fin 1} {j : Fin 5}
    (hf : f ∈ exactConductors N (sourceIndex i) j) : Odd f :=
  (selected_prod_odd N i j).of_dvd_nat (Nat.mem_divisors.mp (Finset.mem_filter.mp hf).1).1

/-- Intersection makes the expression total without a proof-valued argument. -/
def meanFee (N : ℕ) (i : Fin 1) (j : Fin 5) (Q : Finset ℕ) (f : ℕ)
    (C : VariableConfig) : ℝ :=
  min (pairFee N i j (Q ∩ ownedQ N (sourceIndex i) j) Finset.inter_subset_right f C)
      (squareFee N i j (Q ∩ ownedQ N (sourceIndex i) j) Finset.inter_subset_right f C)

theorem meanFee_nonneg (N : ℕ) (i : Fin 1) (j : Fin 5) (Q : Finset ℕ)
    (f : ℕ) (C : VariableConfig) : 0 ≤ meanFee N i j Q f C := by
  have hA := averagedA_nonneg C f (sourceIndex i) j
  have hB := averagedB_nonneg C (sourceIndex i) j
  have hP := pairFactor_nonneg N i j (Q ∩ ownedQ N (sourceIndex i) j)
    Finset.inter_subset_right f
  have hS := squareFactor_nonneg N i j (Q ∩ ownedQ N (sourceIndex i) j)
    Finset.inter_subset_right f
  have hright : 0 < (logRight (sourceIndex i):ℝ) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<43) (Run1GroupedSource.right_ge _)
  have hsel := selectedFactor_pos 4 hright
  unfold meanFee pairFee squareFee
  apply le_min
  · simp only [envelopeCap, momentCap]
    positivity
  · simp only [envelopeCap, momentCap]
    positivity

theorem bareFee_le_meanFee (N : ℕ) (hN : 0<N) (i : Fin 1) (j : Fin 5)
    (Q : Finset ℕ) (hQ : Q ⊆ ownedQ N (sourceIndex i) j) {f : ℕ}
    (hf : f ∈ exactConductors N (sourceIndex i) j)
    (hb : Real.log (N:ℝ) ≤ (logRight (sourceIndex i):ℝ)) (C : VariableConfig) :
    bareFee N i j false Q f ≤ meanFee N i j Q f C := by
  unfold meanFee
  simpa only [Finset.inter_eq_left.mpr hQ] using
    (bareFee_le_min N hN i j Q hQ f (Run1ConductorIntegral.exactConductors_pos hf)
      (Run1ConductorIntegral.exactConductors_ne_one hf)
      (exactConductors_squarefree hf) (exactConductors_odd hf) hb C)

/-- The min is per conductor and per real Q column, including all prime gates. -/
def meanLedgerFee (N : ℕ) (i : Fin 1) (j : Fin 5) (f : ℕ) (C : VariableConfig) : ℝ :=
  coefficientLedger i j f * meanFee N i j (ownedQ N (sourceIndex i) j) f C +
    ∑ q ∈ exceptionalQ N i j, gateLedger i j q f * meanFee N i j {q} f C

theorem meanLedgerFee_nonneg (N : ℕ) (i : Fin 1) (j : Fin 5) (f : ℕ)
    (C : VariableConfig) : 0 ≤ meanLedgerFee N i j f C := by
  exact add_nonneg (mul_nonneg (coefficientLedger_nonneg i j f) (meanFee_nonneg N i j _ f C))
    (Finset.sum_nonneg (fun q _ => mul_nonneg (gateLedger_nonneg i j q f)
      (meanFee_nonneg N i j {q} f C)))

theorem ledgerFee_false_le_meanLedgerFee (N : ℕ) (hN : 0<N) (i : Fin 1) (j : Fin 5)
    {f : ℕ} (hf : f ∈ exactConductors N (sourceIndex i) j)
    (hb : Real.log (N:ℝ) ≤ (logRight (sourceIndex i):ℝ)) (C : VariableConfig) :
    ledgerFee N i j false f ≤ meanLedgerFee N i j f C := by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (bareFee_le_meanFee N hN i j _ (Finset.Subset.refl _) hf hb C)
      (coefficientLedger_nonneg i j f)
  · apply Finset.sum_le_sum
    intro q hq
    exact mul_le_mul_of_nonneg_left
      (bareFee_le_meanFee N hN i j {q}
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hq).1) hf hb C)
      (gateLedger_nonneg i j q f)

/-- Preserve the old complementary-pair choice as well as the new mean bound. -/
def combinedFee (N : ℕ) (i : Fin 1) (j : Fin 5) (f : ℕ) (C : VariableConfig) : ℝ :=
  min (minimizedFee N i j f) (meanLedgerFee N i j f C)

def meanLedgerIntegral (N : ℕ) (i : Fin 1) (j : Fin 5) (C : VariableConfig) : ℝ :=
  ∑ f ∈ fixedCarrier i j, combinedFee N i j f C

theorem combinedFee_nonneg (N : ℕ) (i : Fin 1) (j : Fin 5) (f : ℕ)
    (C : VariableConfig) : 0 ≤ combinedFee N i j f C :=
  le_min (minimizedFee_nonneg N i j f) (meanLedgerFee_nonneg N i j f C)

theorem combinedFee_eq_zero_off_fixed (N : ℕ) (i : Fin 1) (j : Fin 5) {f : ℕ}
    (hf : 0<f ∧ f≠1) (hn : f ∉ fixedCarrier i j) (C : VariableConfig) :
    combinedFee N i j f C = 0 := by
  unfold combinedFee
  rw [minimizedFee_eq_zero_off_fixed N i j hf hn,
    min_eq_left (meanLedgerFee_nonneg N i j f C)]

theorem integralFee_div_le_meanLedgerIntegral (N : ℕ) (hN : 0<N)
    (i : Fin 1) (j : Fin 5) (hb : Real.log (N:ℝ) ≤ (logRight (sourceIndex i):ℝ))
    (C : VariableConfig) :
    integralFee N (sourceIndex i) j / survival (selected N i j).toFinset ≤
      meanLedgerIntegral N i j C := by
  have hd := selected_survival_pos N i j
  have hterm : ∀ f ∈ exactConductors N (sourceIndex i) j,
      min (fibreFee N (sourceIndex i) j true f) (fibreFee N (sourceIndex i) j false f) /
        survival (selected N i j).toFinset ≤ combinedFee N i j f C := by
    intro f hf
    rw [← min_div_div_right hd.le]
    apply le_min
    · exact min_le_min (fibreFee_div_le_ledgerFee N hN i j true
        (exactConductors_subset_selected N i j hf)) (fibreFee_div_le_ledgerFee N hN i j false
        (exactConductors_subset_selected N i j hf))
    · exact (min_le_right _ _).trans ((fibreFee_div_le_ledgerFee N hN i j false
        (exactConductors_subset_selected N i j hf)).trans
        (ledgerFee_false_le_meanLedgerFee N hN i j hf hb C))
  unfold integralFee meanLedgerIntegral
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum hterm).trans
  let A := exactConductors N (sourceIndex i) j
  let K := fixedCarrier i j
  have he : (∑ f ∈ A ∩ K, combinedFee N i j f C) = ∑ f ∈ A, combinedFee N i j f C := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro f hf hnot
    have hk : f ∉ K := fun hm => hnot (Finset.mem_inter.mpr ⟨hf,hm⟩)
    exact combinedFee_eq_zero_off_fixed N i j
      ⟨Run1ConductorIntegral.exactConductors_pos hf,
        Run1ConductorIntegral.exactConductors_ne_one hf⟩ hk C
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun f _ _ => combinedFee_nonneg N i j f C)

/-- Genuine original-cell group, not a first-cell surrogate.  No moment,
envelope, squarefree-conductor, or numerical-budget premise remains. -/
theorem groupNonprincipal_norm_le_meanLedgerIntegral (N : ℕ) (hN : 0<N)
    (i : Fin 1) (j : Fin 5) (hb : Real.log (N:ℝ) ≤ (logRight (sourceIndex i):ℝ))
    (C : VariableConfig) :
    ‖groupNonprincipal N (sourceIndex i) j‖ ≤
      (Real.sqrt (N:ℝ)/(2*Real.pi)) * survival (selected N i j).toFinset *
        meanLedgerIntegral N i j C := by
  have h := (div_le_iff₀ (selected_survival_pos N i j)).mp
    (integralFee_div_le_meanLedgerIntegral N hN i j hb C)
  have hp : 0 ≤ Real.sqrt (N:ℝ)/(2*Real.pi) := by positivity
  apply (groupNonprincipal_norm_le N (sourceIndex i) j hN hb).trans
  nlinarith only [mul_le_mul_of_nonneg_left h hp]

end
end Section4Integration.Run5NextMeanLedger
