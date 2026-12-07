import Section4Integration.Run1ExceptionalSupport

/-! Reduce the actual Run1 mean ledger to its certified conductor rows and
one exact exceptional LCM sum.  Both pair/square choices remain inside meanFee;
this file supplies no numerical budget and assumes no row estimate. -/
namespace Section4Integration.Run1RowReduction
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1OwnedGroups
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1LedgerConsumer
open Section4Integration.Run1LedgerIntegral
open Section4Integration.Run1MeanLedger
open Section4Integration.Run1ExceptionalSupport
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

/-- Keep the nonprincipal restriction from the original fixed carrier. -/
def nonprincipal (f : ℕ) : Prop := 0 < f ∧ f ≠ 1

/-- A literal coefficient row paired with the actual per-conductor function. -/
def rowSum (j : Fin 5) (g : ℕ → ℝ) : ℝ :=
  ((literalRows j).map (fun r => if nonprincipal r.1 then (r.2 : ℝ) * g r.1 else 0)).sum

/-- The actual exceptional support, not a maximum-conductor surrogate. -/
def exceptionalSum (i : Fin 2) (j : Fin 5) (g : ℕ → ℝ) : ℝ :=
  ∑ f ∈ (gateCarrier j 67).filter nonprincipal,
    normalizedLedger i j (Nat.lcm f 67) * g f

theorem main_subset_fixed (i : Fin 2) (j : Fin 5) :
    (ledgerCarrier j).filter nonprincipal ⊆ fixedCarrier i j := by
  intro f hf
  obtain ⟨hmem,hf⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hmem,hf⟩

theorem gate_subset_fixed (i : Fin 2) (j : Fin 5) (q : ℕ)
    (hq : q ∈ fullPrimes i j) :
    (gateCarrier j q).filter nonprincipal ⊆ fixedCarrier i j := by
  intro f hf
  obtain ⟨hmem,hf⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,hmem⟩),hf⟩

theorem sum_ledger_eq_rows (i : Fin 2) (j : Fin 5) (g : ℕ → ℝ) :
    (∑ f ∈ (ledgerCarrier j).filter nonprincipal, normalizedLedger i j f * g f) =
      rowSum j g := by
  rw [sum_ledgerCarrier_eq_chainSum]
  unfold rowSum literalRows
  rw [← rows_exact, List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ds hds
  simp only [Function.comp_apply]
  split_ifs with h
  · have hr : (ds, Section4Integration.RosserSparseLedger.sparseBackwards
        (chains j) ds.toFinset Section4Integration.Run1ConductorLiterals.scale) ∈ rows j := by
      rw [← rows_exact]
      exact List.mem_map.mpr ⟨ds,hds,rfl⟩
    rw [normalizedLedger_eq_literalRow i j hr]
  · rfl

theorem sum_coefficient_eq_rows (i : Fin 2) (j : Fin 5) (g : ℕ → ℝ) :
    (∑ f ∈ fixedCarrier i j, coefficientLedger i j f * g f) = rowSum j g := by
  calc
    _ = ∑ f ∈ (ledgerCarrier j).filter nonprincipal,
          coefficientLedger i j f * g f := by
      symm
      apply Finset.sum_subset (main_subset_fixed i j)
      intro f hf hnot
      have hn : f ∉ ledgerCarrier j := by
        intro hmem
        exact hnot (Finset.mem_filter.mpr ⟨hmem,(Finset.mem_filter.mp hf).2⟩)
      simp [coefficientLedger,hn]
    _ = ∑ f ∈ (ledgerCarrier j).filter nonprincipal,
          normalizedLedger i j f * g f := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [coefficientLedger, if_pos (Finset.mem_filter.mp hf).1]
    _ = rowSum j g := sum_ledger_eq_rows i j g

theorem sum_gate_eq_support (i : Fin 2) (j : Fin 5) (q : ℕ)
    (hq : q ∈ fullPrimes i j) (g : ℕ → ℝ) :
    (∑ f ∈ fixedCarrier i j, gateLedger i j q f * g f) =
      ∑ f ∈ (gateCarrier j q).filter nonprincipal,
        normalizedLedger i j (Nat.lcm f q) * g f := by
  calc
    _ = ∑ f ∈ (gateCarrier j q).filter nonprincipal,
          gateLedger i j q f * g f := by
      symm
      apply Finset.sum_subset (gate_subset_fixed i j q hq)
      intro f hf hnot
      have hn : f ∉ gateCarrier j q := by
        intro hmem
        exact hnot (Finset.mem_filter.mpr ⟨hmem,(Finset.mem_filter.mp hf).2⟩)
      simp [gateLedger,hn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [gateLedger, if_pos (Finset.mem_filter.mp hf).1]

theorem full_zero_67 (i : Fin 2) : 67 ∈ fullPrimes i 0 := by
  rw [fullPrimes_eq_tablePrimes]
  simp [Section4Integration.FirstCellConductorLedger.tablePrimes,
    Section4.PrunedSelectedPrimeBindings.primes68]


theorem ledgerCarrier_squarefree (j : Fin 5) {f : ℕ}
    (hf : f ∈ ledgerCarrier j) : Squarefree f := by
  obtain ⟨ds,hds,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
  have hs := hds
  rw [← tableChains_eq_chains] at hs
  have hsub := ((Section4.FiniteRosser.mem_selections_iff
    Section4.PrunedSelectedPrimeBindings.tableCost
    (Section4Integration.FirstCellConductorLedger.tablePrimes j) ds true (capacity j)).mp hs).1
  have h := ChenSections.SharedWindows.squarefree_prime_product ds.toFinset
    (fun p hp => Section4Integration.FirstCellConductorLedger.tablePrimes_primeTable j p
      (hsub.subset (List.mem_toFinset.mp hp)))
  simpa [List.prod_toFinset _
    ((Section4Integration.FirstCellConductorLedger.tablePrimes_nodup j).sublist hsub)] using h

theorem quotient_lcm (j : Fin 5) {f q : ℕ} (hf : f ∈ ledgerCarrier j)
    (hq : q ∣ f) : Nat.lcm (f / q) q = f := by
  have hc : Nat.Coprime (f / q) q := Nat.coprime_of_squarefree_mul
    (by rw [Nat.div_mul_cancel hq]; exact ledgerCarrier_squarefree j hf)
  rw [hc.lcm_eq_mul, Nat.div_mul_cancel hq]

theorem quotient_inj (j : Fin 5) (q : ℕ) :
    Set.InjOn (fun f => f / q) (↑((ledgerCarrier j).filter (q ∣ ·)) : Set ℕ) := by
  intro a ha b hb he
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  calc
    a = (a / q) * q := (Nat.div_mul_cancel ha').symm
    _ = (b / q) * q := congrArg (· * q) he
    _ = b := Nat.div_mul_cancel hb'

theorem divisible_disjoint_quotients (j : Fin 5) {q : ℕ} (hq : q.Prime) :
    Disjoint ((ledgerCarrier j).filter (q ∣ ·))
      (((ledgerCarrier j).filter (q ∣ ·)).image (· / q)) := by
  apply Finset.disjoint_left.mpr
  intro f hf hi
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hi
  have hdf := (Finset.mem_filter.mp hd).2
  have hc : Nat.Coprime (d / q) q := Nat.coprime_of_squarefree_mul
    (by rw [Nat.div_mul_cancel hdf]
        exact ledgerCarrier_squarefree j (Finset.mem_filter.mp hd).1)
  exact (hq.coprime_iff_not_dvd.mp hc.symm) (Finset.mem_filter.mp hf).2

/-- Exact exceptional row reduction. The second term is the distinct quotient
conductor, not a second copy of the original conductor; its coefficient stays
at the original lcm row. -/
theorem exceptionalSum_eq_rows (i : Fin 2) (j : Fin 5) (g : ℕ → ℝ) :
    exceptionalSum i j g =
      rowSum j (fun f => if 67 ∣ f then g f else 0) +
      rowSum j (fun f => if 67 ∣ f ∧ nonprincipal (f / 67) then g (f / 67) else 0) := by
  unfold exceptionalSum
  rw [Finset.sum_filter, gateCarrier,
    Finset.sum_union (divisible_disjoint_quotients j (by norm_num : Nat.Prime 67)),
    Finset.sum_image (quotient_inj j 67)]
  congr 1
  · rw [← sum_ledger_eq_rows i j, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f hf
    by_cases hq : 67 ∣ f
    · have hl : Nat.lcm f 67 = f := Nat.lcm_eq_left hq
      simp [hq,hl]
    · simp [hq]
  · rw [← sum_ledger_eq_rows i j, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f hf
    by_cases hq : 67 ∣ f
    · have hl := quotient_lcm j hf hq
      have hnp : nonprincipal f := by
        have hs := ledgerCarrier_squarefree j hf
        refine ⟨Nat.pos_of_ne_zero hs.ne_zero, ?_⟩
        intro he
        have : 67 ∣ 1 := he ▸ hq
        norm_num at this
      simp [hq,hl,hnp]
    · simp [hq]

/-- Exact finite row reduction of the real mean ledger, including N deletion. -/
theorem sum_meanLedgerFee_eq (N : ℕ) (i : Fin 2) (j : Fin 5)
    (C : VariableConfig) :
    (∑ f ∈ fixedCarrier i j, meanLedgerFee N i j f C) =
      rowSum j (fun f => meanFee N i j (ownedQ N (sourceIndex i) j) f C) +
      if j = 0 ∧ ¬67 ∣ N
      then exceptionalSum i j (fun f => meanFee N i j {67} f C) else 0 := by
  simp_rw [meanLedgerFee_eq]
  rw [Finset.sum_add_distrib, sum_coefficient_eq_rows]
  congr 1
  by_cases h : j = 0 ∧ ¬67 ∣ N
  · simp only [if_pos h]
    exact sum_gate_eq_support i j 67 (by rw [h.1]; exact full_zero_67 i) _
  · simp [h]

/-- Apply the reduction to the already-defined actual character integral bound.
The existing complementary-pair option is bounded by the mean option; the
pair/square minimum inside each conductor's meanFee is not removed. -/
theorem meanLedgerIntegral_le_rows (N : ℕ) (i : Fin 2) (j : Fin 5)
    (C : VariableConfig) :
    meanLedgerIntegral N i j C ≤
      rowSum j (fun f => meanFee N i j (ownedQ N (sourceIndex i) j) f C) +
      if j = 0 ∧ ¬67 ∣ N
      then exceptionalSum i j (fun f => meanFee N i j {67} f C) else 0 := by
  rw [← sum_meanLedgerFee_eq]
  exact Finset.sum_le_sum (fun f _ => min_le_right _ _)

theorem rowSum_mono (j : Fin 5) (g h : ℕ → ℝ)
    (hle : ∀ f ∈ ledgerCarrier j, nonprincipal f → g f ≤ h f) :
    rowSum j g ≤ rowSum j h := by
  rw [← sum_ledger_eq_rows (0:Fin 2), ← sum_ledger_eq_rows (0:Fin 2)]
  apply Finset.sum_le_sum
  intro f hf
  exact mul_le_mul_of_nonneg_left
    (hle f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
    (normalizedLedger_nonneg 0 j f)

theorem rowSum_nonneg (j : Fin 5) (g : ℕ → ℝ)
    (hg : ∀ f ∈ ledgerCarrier j, nonprincipal f → 0 ≤ g f) : 0 ≤ rowSum j g := by
  rw [← sum_ledger_eq_rows (0:Fin 2)]
  exact Finset.sum_nonneg (fun f hf => mul_nonneg (normalizedLedger_nonneg 0 j f)
    (hg f (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2))

/-- All terms now have literal conductor coefficients.  The sole optional
prime-67 correction retains two different exact conductors per divisible row. -/
theorem meanLedgerIntegral_le_literalRows (N : ℕ) (i : Fin 2) (j : Fin 5)
    (C : VariableConfig) :
    meanLedgerIntegral N i j C ≤
      rowSum j (fun f => meanFee N i j (ownedQ N (sourceIndex i) j) f C) +
      if j = 0 ∧ ¬67 ∣ N then
        rowSum j (fun f => if 67 ∣ f then meanFee N i j {67} f C else 0) +
        rowSum j (fun f => if 67 ∣ f ∧ nonprincipal (f / 67)
          then meanFee N i j {67} (f / 67) C else 0)
      else 0 := by
  simpa only [exceptionalSum_eq_rows] using meanLedgerIntegral_le_rows N i j C

/-- Uniform N-bound: only the actual prime-67 deletion gate is relaxed.  No
negative or unsupported correction is discarded. -/
theorem meanLedgerIntegral_le_uniformRows (N : ℕ) (i : Fin 2) (j : Fin 5)
    (C : VariableConfig) :
    meanLedgerIntegral N i j C ≤
      rowSum j (fun f => meanFee N i j (ownedQ N (sourceIndex i) j) f C) +
      if j = 0 then
        rowSum j (fun f => if 67 ∣ f then meanFee N i j {67} f C else 0) +
        rowSum j (fun f => if 67 ∣ f ∧ nonprincipal (f / 67)
          then meanFee N i j {67} (f / 67) C else 0)
      else 0 := by
  apply (meanLedgerIntegral_le_literalRows N i j C).trans
  apply add_le_add_right
  by_cases hj : j = 0
  · subst j
    by_cases hN : ¬67 ∣ N
    · simp [hN]
    · simp only [hN, and_false, ↓reduceIte]
      apply add_nonneg <;> apply rowSum_nonneg <;> intro f _ _ <;>
        split_ifs <;> first | exact meanFee_nonneg N i 0 _ _ C | exact le_rfl
  · simp [hj]

end
end Section4Integration.Run1RowReduction
