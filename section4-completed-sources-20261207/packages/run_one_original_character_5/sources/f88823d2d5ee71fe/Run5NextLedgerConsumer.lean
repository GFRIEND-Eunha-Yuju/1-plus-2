import Section4Integration.Run1GroupedIntegral
import Section4Integration.Run5NextConductorLiterals.Normalized
import Section4Integration.FirstCellLedgerSums

/-! Original paperCell 5. Analytic reduction using the exact new
capacity202/cutoff67 table, retaining all signs and prime lcm gates.
This module alone is not a numerical budget certificate. -/
namespace Section4Integration.Run5NextLedgerConsumer
open Section4 Section4.FiniteRosser Section4.RosserArithmetic Section4.RosserLogBins Section4.RosserLocalDensity
open Section4Integration.RosserCharacterFoldCoprime
open Section4Integration.Run1CharacterParameters
open Section4Integration.RosserDeletionDiscount
open Section4Integration.RosserDeletionTransfer
open Section4Integration.RosserCoefficientRounding
open Section4Integration.RosserRoundedTransfer
open Section4Integration.RosserSupportHereditary
open Section4Integration.Run5NextConductorLiterals.Normalized
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

abbrev selected (N : ℕ) (i : Fin 1) (j : Fin 5) :=
  selectedPrimes N (sourceIndex i) j

abbrev actualWeight (N : ℕ) (i : Fin 1) (j : Fin 5) (f q : ℕ) : ℂ :=
  Run1RetainedIntegral.qWeight N (sourceIndex i) j f q

theorem selected_sublist (N : ℕ) (i : Fin 1) (j : Fin 5) :
    (selected N i j).Sublist (fullPrimes i j) := by
  unfold selected selectedPrimes fullPrimes completePrimes
  exact List.filter_sublist

theorem full_nodup (i : Fin 1) (j : Fin 5) : (fullPrimes i j).Nodup := by
  rw [fullPrimes_eq_tablePrimes]
  exact Run5NextConductorLiterals.Normalized.tablePrimes_nodup j

theorem full_primeTable (i : Fin 1) (j : Fin 5) : PrimeTable (fullPrimes i j) := by
  rw [fullPrimes_eq_tablePrimes]
  exact Run5NextConductorLiterals.Normalized.tablePrimes_primeTable j

theorem full_odd (i : Fin 1) (j : Fin 5) : ∀ p ∈ fullPrimes i j, 2 < p := by
  rw [fullPrimes_eq_tablePrimes]
  exact Run5NextConductorLiterals.Normalized.tablePrimes_odd j

theorem full_ordered (i : Fin 1) (j : Fin 5) :
    CostOrdered (logCost (strategy (sourceIndex i)).step) (fullPrimes i j) := by
  apply SelectedMassComparison.completeOddPrimes_ordered
  rw [source_step]
  norm_num

theorem selected_nodup (N : ℕ) (i : Fin 1) (j : Fin 5) : (selected N i j).Nodup :=
  (full_nodup i j).sublist (selected_sublist N i j)

theorem selected_survival_pos (N : ℕ) (i : Fin 1) (j : Fin 5) :
    0 < survival (selected N i j).toFinset := by
  apply survival_pos
  intro p hp
  exact full_odd i j p ((selected_sublist N i j).subset (List.mem_toFinset.mp hp))

/-- The actual coefficient, with N-deletion, normalized by its actual survival. -/
theorem actualWeight_le_normalizedLedger (N : ℕ) (i : Fin 1) (j : Fin 5)
    {f : ℕ} (hf : f ∈ divisorSet (selected N i j)) :
    ‖actualWeight N i j f 1‖ / survival (selected N i j).toFinset ≤
      normalizedLedger i j f := by
  unfold actualWeight Run1RetainedIntegral.qWeight RetainedPrimeGate.coefficient
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact normalized_retainedCoefficient_rounded_le (full_nodup i j)
    (full_primeTable i j) (selected_sublist N i j) _ (full_ordered i j)
    (full_odd i j) _ _ hf (by decide +kernel : 0 < Run5NextConductorLiterals.scale)

/-- Every table row is directly usable on the original actual coefficient. -/
theorem actualWeight_le_literalRow (N : ℕ) (i : Fin 1) (j : Fin 5)
    {ds : List ℕ} {z : ℤ} (hrow : (ds,z) ∈ rows j)
    (hf : ds.prod ∈ divisorSet (selected N i j)) :
    ‖actualWeight N i j ds.prod 1‖ / survival (selected N i j).toFinset ≤
      (rowValue j z : ℝ) := by
  exact (actualWeight_le_normalizedLedger N i j hf).trans_eq
    (normalizedLedger_eq_literalRow i j hrow)

theorem lcm_mem_selected (N : ℕ) (i : Fin 1) (j : Fin 5) {f q : ℕ}
    (hf : f ∈ divisorSet (selected N i j)) (hq : q ∈ selected N i j) :
    Nat.lcm f q ∈ divisorSet (selected N i j) :=
  FirstCellQ67Ledger.divisorSet_lcm (selected_nodup N i j)
    (selected_primeTable N (sourceIndex i) j) hf
    (FirstCellQ67Ledger.member_mem_divisorSet hq)

/-- This controls every selected prime gate, not just the special prime 67. -/
theorem actual_lcmWeight_le_normalizedLedger (N : ℕ) (i : Fin 1) (j : Fin 5)
    {f q : ℕ} (hf : f ∈ divisorSet (selected N i j)) (hq : q ∈ selected N i j) :
    ‖actualWeight N i j (Nat.lcm f q) 1‖ / survival (selected N i j).toFinset ≤
      normalizedLedger i j (Nat.lcm f q) :=
  actualWeight_le_normalizedLedger N i j (lcm_mem_selected N i j hf hq)

theorem actual_primeWeight_eq (N : ℕ) (i : Fin 1) (j : Fin 5)
    (f q : ℕ) (hq : q.Prime) :
    actualWeight N i j f q = actualWeight N i j f 1 -
      actualWeight N i j (Nat.lcm f q) 1 := by
  unfold actualWeight Run1RetainedIntegral.qWeight
  rw [RetainedPrimeGate.coefficient_prime _ _ _ f q hq, Complex.ofReal_sub]

theorem actual_prime_difference_le (N : ℕ) (i : Fin 1) (j : Fin 5)
    {f q : ℕ} (hf : f ∈ divisorSet (selected N i j)) (hq : q ∈ selected N i j) :
    ‖actualWeight N i j f q - actualWeight N i j f 1‖ /
      survival (selected N i j).toFinset ≤ normalizedLedger i j (Nat.lcm f q) := by
  rw [actual_primeWeight_eq N i j f q ((selected_primeTable N (sourceIndex i) j) q hq)]
  rw [sub_sub_cancel_left, norm_neg]
  exact actual_lcmWeight_le_normalizedLedger N i j hf hq


/-- The new sparse carrier uses capacity 201, never the first-cell rows. -/
def ledgerCarrier (j : Fin 5) : Finset ℕ := ((chains j).map List.prod).toFinset

theorem actualWeight_eq_zero_of_unsupported (N : ℕ) (i : Fin 1) (j : Fin 5) {f : ℕ}
    (hf : f ∈ divisorSet (selected N i j))
    (hz : subsetWeight Section4.PrunedSelectedPrimeBindings.tableCost true (capacity j)
      (Run5NextConductorLiterals.Normalized.tablePrimes j)
      (conductorSubset (Run5NextConductorLiterals.Normalized.tablePrimes j) f) = 0) :
    actualWeight N i j f 1 = 0 := by
  have hw : subsetWeight (logCost (strategy (sourceIndex i)).step) true
      (selectedSwitch (sourceIndex i) j).capacity (fullPrimes i j)
      (conductorSubset (fullPrimes i j) f) = 0 := by
    rw [source_step, selected_capacity, fullPrimes_eq_tablePrimes,
      subsetWeight_congr_cost (logCost (1/16)) Section4.PrunedSelectedPrimeBindings.tableCost
        (Run5NextConductorLiterals.Normalized.tablePrimes j) (Run5NextConductorLiterals.Normalized.tablePrimes_cost j)]
    exact hz
  have hb := actualWeight_le_normalizedLedger N i j hf
  unfold normalizedLedger ledgerInteger at hb
  rw [FirstCellConductorLedger.backwardsInteger_eq_zero_of_unsupported _ _
    (full_ordered i j) _ _ _ _ hw, Int.cast_zero, zero_div, zero_div] at hb
  have hn : ‖actualWeight N i j f 1‖ ≤ 0 := by
    simpa using (div_le_iff₀ (selected_survival_pos N i j)).mp hb
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

theorem actual_nonzero_mem_ledgerCarrier (N : ℕ) (i : Fin 1) (j : Fin 5) {f : ℕ}
    (hf : f ∈ divisorSet (selected N i j)) (hne : actualWeight N i j f 1 ≠ 0) :
    f ∈ ledgerCarrier j := by
  let P := Run5NextConductorLiterals.Normalized.tablePrimes j
  let cost := Section4.PrunedSelectedPrimeBindings.tableCost
  let F := conductorSubset P f
  have hF : F ⊆ P.toFinset := Finset.filter_subset _ _
  have hw : subsetWeight cost true (capacity j) P F ≠ 0 := by
    intro hz
    exact hne (actualWeight_eq_zero_of_unsupported N i j hf hz)
  have hs : F ∈ support cost true (capacity j) P :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF, hw⟩
  rw [support_eq_selections_image cost P (Run5NextConductorLiterals.Normalized.tablePrimes_nodup j)] at hs
  obtain ⟨ds, hds, he⟩ := Finset.mem_image.mp hs
  have hm : ds ∈ tableChains j := List.mem_toFinset.mp hds
  have hsub := ((mem_selections_iff cost P ds true (capacity j)).mp hm).1
  have hp := (conductorSubset_spec (full_nodup i j) (full_primeTable i j)
    (selected_sublist N i j) hf).2
  rw [fullPrimes_eq_tablePrimes] at hp
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨ds, by rwa [← tableChains_eq_chains], ?_⟩
  calc
    ds.prod = ∏ p ∈ ds.toFinset, p := by
      simpa using (List.prod_toFinset (fun p : ℕ => p)
        ((Run5NextConductorLiterals.Normalized.tablePrimes_nodup j).sublist hsub)).symm
    _ = ∏ p ∈ F, p := by rw [he]
    _ = f := hp

theorem actualWeight_eq_zero_off_carrier (N : ℕ) (i : Fin 1) (j : Fin 5) {f : ℕ}
    (hf : f ∈ divisorSet (selected N i j)) (hn : f ∉ ledgerCarrier j) :
    actualWeight N i j f 1 = 0 := by
  by_contra hne
  exact hn (actual_nonzero_mem_ledgerCarrier N i j hf hne)

theorem normalizedLedger_nonneg (i : Fin 1) (j : Fin 5) (f : ℕ) :
    0 ≤ normalizedLedger i j f := by
  let F := conductorSubset (fullPrimes i j) f
  have hn : 0 ≤ fullDeletionBound (logCost (strategy (sourceIndex i)).step) true
      (selectedSwitch (sourceIndex i) j).capacity (fullPrimes i j) F := by
    unfold fullDeletionBound
    apply Finset.sum_nonneg
    intro E hE
    apply mul_nonneg _ (abs_nonneg _)
    apply le_of_lt (survival_pos E _)
    intro p hp
    exact full_odd i j p (List.mem_toFinset.mp
      ((Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hE) hp)).1))
  have hb := fullDeletionBound_le_backwardsInteger
    (logCost (strategy (sourceIndex i)).step) true (selectedSwitch (sourceIndex i) j).capacity
    (fullPrimes i j) (full_ordered i j) (full_odd i j)
    (show F ⊆ (fullPrimes i j).toFinset from Finset.filter_subset _ _)
    (by decide +kernel : 0 < Run5NextConductorLiterals.scale)
  exact div_nonneg (hn.trans hb) (le_of_lt (survival_pos _ (fun p hp =>
    full_odd i j p (List.mem_toFinset.mp hp))))

/-- The transfer applies to exact-conductor fees, including a per-conductor min. -/
theorem actual_weighted_sum_le (N : ℕ) (i : Fin 1) (j : Fin 5) (A : Finset ℕ)
    (hA : A ⊆ divisorSet (selected N i j)) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ f ∈ A, Q f) (w : ℕ → ℝ) (hw : ∀ f, 0 ≤ w f) :
    (∑ f ∈ A, ‖actualWeight N i j f 1‖ * w f) / survival (selected N i j).toFinset ≤
      ∑ f ∈ (ledgerCarrier j).filter Q, normalizedLedger i j f * w f := by
  simp_rw [Finset.sum_div, mul_div_right_comm]
  apply FirstCellLedgerSums.sparse_sum_le A (ledgerCarrier j) _ _ w Q hQ
  · intro f hf hn
    rw [actualWeight_eq_zero_off_carrier N i j (hA hf) hn, norm_zero, zero_div]
  · intro f hf
    exact actualWeight_le_normalizedLedger N i j (hA hf)
  · exact normalizedLedger_nonneg i j
  · exact hw

/-- The actual exceptional support for any prime q, with no floor-division extras. -/
def gateCarrier (j : Fin 5) (q : ℕ) : Finset ℕ :=
  (ledgerCarrier j).filter (fun g => q ∣ g) ∪
    ((ledgerCarrier j).filter (fun g => q ∣ g)).image (fun g => g / q)

theorem mem_gateCarrier_of_lcm_mem {j : Fin 5} {f q : ℕ} (hq : q.Prime)
    (hf : Nat.lcm f q ∈ ledgerCarrier j) : f ∈ gateCarrier j q := by
  by_cases hd : q ∣ f
  · apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨by simpa only [Nat.lcm_eq_left hd] using hf, hd⟩
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨Nat.lcm f q, Finset.mem_filter.mpr ⟨hf, Nat.dvd_lcm_right f q⟩, ?_⟩
    have hc : Nat.Coprime f q := (hq.coprime_iff_not_dvd.mpr hd).symm
    rw [Nat.lcm_eq_mul_div, hc.gcd_eq_one, Nat.div_one]
    exact Nat.mul_div_cancel f hq.pos

theorem actual_lcmWeight_eq_zero_off_gateCarrier (N : ℕ) (i : Fin 1) (j : Fin 5)
    {f q : ℕ} (hf : f ∈ divisorSet (selected N i j)) (hq : q ∈ selected N i j)
    (hn : f ∉ gateCarrier j q) : actualWeight N i j (Nat.lcm f q) 1 = 0 := by
  apply actualWeight_eq_zero_off_carrier N i j (lcm_mem_selected N i j hf hq)
  intro hm
  exact hn (mem_gateCarrier_of_lcm_mem (selected_primeTable N (sourceIndex i) j q hq) hm)

/-- All exceptional q-prime gates have their own actual LCM row; none are dropped. -/
theorem actual_lcm_weighted_sum_le (N : ℕ) (i : Fin 1) (j : Fin 5) (q : ℕ)
    (hq : q ∈ selected N i j) (A : Finset ℕ)
    (hA : A ⊆ divisorSet (selected N i j)) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ f ∈ A, Q f) (w : ℕ → ℝ) (hw : ∀ f, 0 ≤ w f) :
    (∑ f ∈ A, ‖actualWeight N i j (Nat.lcm f q) 1‖ * w f) /
        survival (selected N i j).toFinset ≤
      ∑ f ∈ (gateCarrier j q).filter Q, normalizedLedger i j (Nat.lcm f q) * w f := by
  simp_rw [Finset.sum_div, mul_div_right_comm]
  apply FirstCellLedgerSums.sparse_sum_le A (gateCarrier j q) _ _ w Q hQ
  · intro f hf hn
    rw [actual_lcmWeight_eq_zero_off_gateCarrier N i j (hA hf) hq hn, norm_zero, zero_div]
  · intro f hf
    exact actual_lcmWeight_le_normalizedLedger N i j (hA hf) hq
  · intro f
    exact normalizedLedger_nonneg i j (Nat.lcm f q)
  · exact hw

theorem actual_prime_difference_weighted_sum_le (N : ℕ) (i : Fin 1) (j : Fin 5) (q : ℕ)
    (hq : q ∈ selected N i j) (A : Finset ℕ)
    (hA : A ⊆ divisorSet (selected N i j)) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ f ∈ A, Q f) (w : ℕ → ℝ) (hw : ∀ f, 0 ≤ w f) :
    (∑ f ∈ A, ‖actualWeight N i j f q - actualWeight N i j f 1‖ * w f) /
        survival (selected N i j).toFinset ≤
      ∑ f ∈ (gateCarrier j q).filter Q, normalizedLedger i j (Nat.lcm f q) * w f := by
  have hp := selected_primeTable N (sourceIndex i) j q hq
  simp_rw [actual_primeWeight_eq N i j _ q hp, sub_sub_cancel_left, norm_neg]
  exact actual_lcm_weighted_sum_le N i j q hq A hA Q hQ w hw

/-- Distinct certified chains give distinct squarefree conductor products. -/
theorem chains_prod_injective (j : Fin 5) :
    Set.InjOn List.prod (↑(chains j).toFinset : Set (List ℕ)) := by
  rw [← tableChains_eq_chains]
  intro ds hds es hes he
  let P := Run5NextConductorLiterals.Normalized.tablePrimes j
  let cost := Section4.PrunedSelectedPrimeBindings.tableCost
  have hd := ((mem_selections_iff cost P ds true (capacity j)).mp
    (List.mem_toFinset.mp hds)).1
  have ht := ((mem_selections_iff cost P es true (capacity j)).mp
    (List.mem_toFinset.mp hes)).1
  have hdp : (∏ p ∈ ds.toFinset, p) = ds.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p)
      ((Run5NextConductorLiterals.Normalized.tablePrimes_nodup j).sublist hd)
  have hep : (∏ p ∈ es.toFinset, p) = es.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p)
      ((Run5NextConductorLiterals.Normalized.tablePrimes_nodup j).sublist ht)
  have hdP : ds.toFinset ⊆ P.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (hd.subset (List.mem_toFinset.mp hp))
  have heP : es.toFinset ⊆ P.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (ht.subset (List.mem_toFinset.mp hp))
  have hs := subset_prod_injective (Run5NextConductorLiterals.Normalized.tablePrimes_nodup j)
    (Run5NextConductorLiterals.Normalized.tablePrimes_primeTable j)
    hdP heP (hdp.trans (he.trans hep.symm))
  exact RosserSparseLedger.chain_finset_injective cost P
    (Run5NextConductorLiterals.Normalized.tablePrimes_nodup j) true (capacity j) hds hes hs

theorem ledgerCarrier_eq_image (j : Fin 5) :
    ledgerCarrier j = (chains j).toFinset.image List.prod := by
  ext f
  simp only [ledgerCarrier, List.mem_toFinset, List.mem_map, Finset.mem_image]

/-- The finite row sum keeps the conductor-specific min; no aggregate is substituted. -/
theorem sum_ledgerCarrier_eq_chainSum {β : Type*} [AddCommMonoid β]
    (j : Fin 5) (Q : ℕ → Prop) [DecidablePred Q] (g : ℕ → β) :
    (∑ f ∈ (ledgerCarrier j).filter Q, g f) =
      ((chains j).map (fun ds => if Q ds.prod then g ds.prod else 0)).sum := by
  rw [Finset.sum_filter, ledgerCarrier_eq_image, Finset.sum_image (chains_prod_injective j)]
  apply List.sum_toFinset
  rw [← tableChains_eq_chains]
  exact RosserSparseLedger.selections_nodup Section4.PrunedSelectedPrimeBindings.tableCost
    (Run5NextConductorLiterals.Normalized.tablePrimes j) (Run5NextConductorLiterals.Normalized.tablePrimes_nodup j)
    true (capacity j)

end
end Section4Integration.Run5NextLedgerConsumer
