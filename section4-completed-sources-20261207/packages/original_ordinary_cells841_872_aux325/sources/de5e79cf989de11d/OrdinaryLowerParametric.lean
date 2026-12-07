import Section4.OrdinaryLowerSharpNumerical

/-! Parameterized original ordinary lower sieve. The complete prime table is
N-filtered exactly. Principal and signed-character expressions are the actual
lower weights, not assumed bounds. All middle, square and deletion charges
remain visible. Numerical all-cell certificates are separate obligations. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Section4.OrdinaryLowerParametric
open scoped BigOperators Classical
open Section4.FiniteRosser Section4.RosserArithmetic Section4.RosserLocalDensity
open Section4.RosserLogBins Section4.RosserDensityGap
open Section4.OrdinaryLowerMain Section4.OrdinaryLowerGrouped
open Section4.OrdinaryLowerGapComparison Section4.OrdinaryLowerNumerical
open Section4.OrdinaryLowerAmplitude
open Section4.PrunedConductorRounding Section4.PrunedDeletion
open Section4.PrunedPrimitiveMoment Section4.RemovedPrimePowers
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
open Section4Integration.OrdinaryAPBridge Section4Integration.PrunedOrdinarySource
open ChenSections.PrimitiveCharacters
noncomputable section

lemma complete_prime (N : ℕ) (h : ℝ) (top : ℕ) : PrimeTable (completePrimes N h top) := by
  intro p hp
  exact (mem_completePrimes N h top p).mp hp |>.1

lemma complete_avoid (N : ℕ) (h : ℝ) (top : ℕ) :
    ∀ p ∈ completePrimes N h top, ¬p ∣ N := by
  intro p hp
  exact (mem_completePrimes N h top p).mp hp |>.2.2.2

lemma complete_ordered (N : ℕ) (h : ℝ) (hh : 0 < h) (top : ℕ) :
    CostOrdered (logCost h) (completePrimes N h top) := by
  have ho := stagePrimes_costOrdered N h top top (fun _ => 0)
    (fun _ _ => 0) (fun _ => 0)
  rw [stagePrimes_eq_completePrimes N h hh top top le_rfl] at ho
  exact ho

lemma complete_cost_le (N : ℕ) (h : ℝ) (hh : 0 < h) (top p : ℕ)
    (hp : p ∈ completePrimes N h top) : logCost h p ≤ top := by
  obtain ⟨hp, _, hb, _⟩ := (mem_completePrimes N h top p).mp hp
  exact (logCost_le_iff h hh p hp.pos top).mpr hb

lemma full_ordered (h : ℝ) (hh : 0 < h) (top : ℕ) :
    CostOrdered (logCost h) (completeOddPrimes h top) := by
  have ho := complete_ordered 1 h hh top
  rwa [completePrimes_one] at ho

lemma complete_volume (N : ℕ) (h : ℝ) (top : ℕ) :
    eulerVolume (Section4.sieveDensity N) (completePrimes N h top) =
      Section4.eulerProduct N (Real.exp (h*top)) := by
  rw [eulerVolume_eq_finset_prod _ (completePrimes_nodup N h top), completePrimes_toFinset]
  unfold Section4.eulerProduct
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨_, _, _, hn⟩ := Section4.mem_sievingPrimes.mp hp
  simp [Section4.sieveDensity, Section4.sieveFactor, hn]

/-- A literal full-table gap is an all-N upper bound on the lower-sieve
principal deficit; no N-coprimality assumption on the original table. -/
theorem complete_gap_le_full (N : ℕ) (h : ℝ) (hh : 0 < h) (top k : ℕ) (hk : top ≤ k) :
    normalizedGap (logCost h) (Section4.sieveDensity N) false k (completePrimes N h top) ≤
      normalizedGap (logCost h) fullDensity false k (completeOddPrimes h top) := by
  have hz : ∀ p ∈ completeOddPrimes h top,
      (decide (¬p ∣ N)) = false → Section4.sieveDensity N p = 0 := by
    intro p _ hp
    by_cases hd : p ∣ N
    · simp [Section4.sieveDensity, hd]
    · simp [hd] at hp
  change normalizedGap _ _ _ _ ((completeOddPrimes h top).filter _) ≤ _
  rw [normalizedGap_filter_zero (logCost h) (Section4.sieveDensity N) _ _ hz]
  apply normalizedGap_mono_density (logCost h) (Section4.sieveDensity N) fullDensity
    (completeOddPrimes h top) (full_ordered h hh top)
  · intro p hp
    have hb := (fullDensity_bounds ((mem_completeOddPrimes h top p).mp hp).2.1).1
    unfold Section4.sieveDensity
    split_ifs
    · exact le_rfl
    · exact hb
  · intro p hp
    exact sieveDensity_le_fullDensity N p ((mem_completeOddPrimes h top p).mp hp).2.1
  · intro p hp
    exact (fullDensity_bounds ((mem_completeOddPrimes h top p).mp hp).2.1).2
  · intro _ p hp
    obtain ⟨hp, _, hb⟩ := (mem_completeOddPrimes h top p).mp hp
    exact ((logCost_le_iff h hh p hp.pos top).mpr hb).trans hk

/-- Principal mass of the actual lower selector, with its original Euler product. -/
theorem complete_principal_lower (N : ℕ) (h : ℝ) (hh : 0 < h) (top k : ℕ) (hk : top ≤ k) :
    Section4.eulerProduct N (Real.exp (h*top)) *
      (1-normalizedGap (logCost h) fullDensity false k (completeOddPrimes h top)) ≤
    localMass (logCost h) false k (completePrimes N h top) N := by
  have hv := Section4.eulerProduct_pos N (Real.exp (h*top))
  have hv' : eulerVolume (Section4.sieveDensity N) (completePrimes N h top) ≠ 0 := by
    rw [complete_volume]
    exact hv.ne'
  rw [principal_gap_identity N _ (completePrimes_nodup N h top) _ _ hv', complete_volume]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (complete_gap_le_full N h hh top k hk) 1) hv.le

/-- Exact lower-selector bridge for arbitrary valid source cutoff and capacity.
The fee is the actual signed-grouped finite character expression, not a premise. -/
theorem selected_sifted_lower (b : Bool) (N : ℕ) (h : ℝ) (hh : 0 < h)
    (top k : ℕ) (hk : top ≤ k) :
    (1-normalizedGap (logCost h) fullDensity false k (completeOddPrimes h top)) *
      normalizingMass b N (Real.exp (h*top)) -
      groupedFee b N (logCost h) k (completePrimes N h top) ≤
    siftedA b N (Real.exp (h*top)) 1 := by
  have hr := restricted_residual_le b N (logCost h) k (completePrimes N h top)
    (completePrimes_nodup N h top) (complete_prime N h top) (complete_avoid N h top)
  have hs := restrictedLower_le_source b N (Real.exp (h*top)) (completePrimes N h top)
    (completePrimes_nodup N h top) (complete_prime N h top) (completePrimes_toFinset N h top)
    (logCost h) (complete_ordered N h hh top) k
    (fun p hp => (complete_cost_le N h hh top p hp).trans hk)
  have hm : 0 ≤ mainMass b N := by simp only [mainMass]; split_ifs <;> positivity
  have hp := mul_le_mul_of_nonneg_left (complete_principal_lower N h hh top k hk) hm
  have hn : mainMass b N * Section4.eulerProduct N (Real.exp (h*top)) =
      normalizingMass b N (Real.exp (h*top)) := by cases b <;> rfl
  rw [← mul_assoc, hn] at hp
  nlinarith [(abs_le.mp hr).1]

/-- The original half-middle charge, now with variable cutoffs. -/
def middleDebit (b : Bool) (N : ℕ) (z y : ℝ) : ℝ :=
  (∑ q ∈ ChenSections.LowerCounting.sievePrimes N z (fun q => (q:ℝ) ≤ y),
    siftedA b N z q) / 2

/-- ALL prime squares, not merely the previously certified finite head. -/
def squareDebit (b : Bool) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ q ∈ ChenSections.LowerCounting.sievePrimes N z (fun _ => True), siftedA b N z (q*q)

/-- An all-parameter original-object inequality. Numerical certificates must
pay every displayed fee/debit; this theorem asserts no all-cell budget. -/
theorem ordinary_lower_actual_fee (b : Bool) {N : ℕ} (hN : 0 < N) (he : Even N)
    (h : ℝ) (hh : 0 < h) (top k : ℕ) (hk : top ≤ k) (y : ℝ) :
    1-normalizedGap (logCost h) fullDensity false k (completeOddPrimes h top) -
      (groupedFee b N (logCost h) k (completePrimes N h top) +
        middleDebit b N (Real.exp (h*top)) y + squareDebit b N (Real.exp (h*top)) +
        deletionLoss b N) / normalizingMass b N (Real.exp (h*top)) ≤
    ordinaryPrimeSum b N (Real.exp (h*top)) y / normalizingMass b N (Real.exp (h*top)) := by
  have hm := normalizingMass_pos b hN (Real.exp (h*top))
  have hs := selected_sifted_lower b N h hh top k hk
  have hr := ordinaryPrimeSum_ge_raw_sub_deletion b hN he (Real.exp (h*top)) y
  rw [rawScore_eq_siftedA b he] at hr
  apply (le_div_iff₀ hm).mpr
  rw [sub_mul, div_mul_cancel₀ _ hm.ne']
  dsimp only [middleDebit, squareDebit]
  linarith

/-- Actual input-deletion charge; no term-count multiplier is introduced. -/
def restrictionLoss (N : ℕ) (ps : List ℕ) : ℝ :=
  shapeCap true * (Real.log N * (omega (N*ps.prod) : ℝ))

/-- The selected nonzero signed coefficient, not the whole unused divisor
support, lies below the actual sieve level. -/
theorem nonzero_coefficient_log (N : ℕ) (h : ℝ) (hh : 0 < h) (top k f : ℕ)
    (hf : 0 < f)
    (hc : coefficient (lowerTerms (logCost h) k (completePrimes N h top)) f ≠ 0) :
    Real.log (f:ℝ) ≤ h*k := by
  have hex : ∃ t ∈ lowerTerms (logCost h) k (completePrimes N h top), term f t ≠ 0 := by
    by_contra! hn
    apply hc
    unfold coefficient
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hn t ht
  obtain ⟨t, ht, hterm⟩ := hex
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
  have hdiv : f ∣ d := by by_contra hn; simp [term, hn] at hterm
  have hlam : lambda (logCost h) false k (completePrimes N h top) d ≠ 0 := by
    intro hz; simp [term, hz] at hterm
  have hdpos := (divisorSet_spec (completePrimes_nodup N h top)
    (complete_prime N h top) (Finset.mem_toList.mp hd)).1
  have hlog := lambda_log_support (completePrimes_nodup N h top) (complete_prime N h top)
    (logCost h) false k d h hh.le (fun p _ => log_le_cost h hh p) hlam
  exact (Real.log_le_log (Nat.cast_pos.mpr hf)
    (by exact_mod_cast Nat.le_of_dvd hdpos hdiv)).trans hlog

lemma restricted_principal_error {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (ps : List ℕ) (hp : PrimeTable ps) :
    ‖(∑ m ∈ restrictedInputs N (N*ps.prod), (sourceWeight true N m : ℂ)) -
      (mainMass true N : ℂ)‖ ≤ (3/10:ℝ)*Real.sqrt N + 2 + restrictionLoss N ps := by
  have hpp : 0 < ps.prod := List.prod_pos (fun p h => (hp p h).pos)
  have he := weightedPsi_eq_restricted_add_deleted true N (N*ps.prod) 1 1
  have hone (a : ZMod 1) : (1 : DirichletCharacter ℂ 1) a = 1 := by
    rw [Subsingleton.elim a 1]; exact map_one _
  simp only [restrictedColumn, hone, mul_one] at he
  have he' : (∑ m ∈ restrictedInputs N (N*ps.prod), (sourceWeight true N m : ℂ)) -
      (mainMass true N : ℂ) = (weightedPsi true N 1 1 - (N:ℂ)/6) -
        deletedColumn true N (N*ps.prod) 1 1 := by
    rw [he]; simp only [mainMass, ite_true, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]; ring
  rw [he']
  have hd := deletedColumn_norm_le true hN (Nat.mul_pos hN hpp) 1 1
  change _ ≤ restrictionLoss N ps at hd
  exact (norm_sub_le _ _).trans (by linarith [checked_principal N hlo])

/-- Proved quadratic column bounds and signed grouping, valid on the real
checked conductor range. The level condition cannot be silently discarded. -/
theorem quadratic_grouped_fee {N : ℕ} (hN : 0 < N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (hh : 0 < h) (top k : ℕ)
    (hlevel : h*k ≤ 1000) :
    groupedFee true N (logCost h) k (completePrimes N h top) ≤
      weightedAmplitude (lowerTerms (logCost h) k (completePrimes N h top))
        (primitiveWeight ((3/10:ℝ)*Real.sqrt N + 2 + restrictionLoss N (completePrimes N h top))
          ((50/193:ℝ)*Real.sqrt N)) := by
  let ps := completePrimes N h top
  let ts := lowerTerms (logCost h) k ps
  have hp : PrimeTable ps := complete_prime N h top
  have hpp : 0 < ps.prod := List.prod_pos (fun p h => (hp p h).pos)
  have h1 : 1 ∈ support ts := Section4.PrunedCharacterGrouping.one_mem_support ts
    (lowerTerms_ne_nil _ _ _) (lowerTerms_pos (completePrimes_nodup N h top) hp)
  rw [weightedAmplitude, ← Finset.add_sum_erase _ _ h1]
  simp only [primitiveWeight, primitiveFamily_card_one, Nat.cast_one, Real.log_one,
    mul_zero, add_zero, one_mul]
  unfold groupedFee
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (restricted_principal_error hN hlo ps hp) (abs_nonneg _)
  · apply Finset.sum_le_sum
    intro f hf
    by_cases hc : coefficient ts f = 0
    · change |coefficient ts f| * _ ≤ |coefficient ts f| * _
      rw [hc, abs_zero, zero_mul, zero_mul]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hfp := support_positive ts f (Finset.mem_erase.mp hf).2
      have hfgt : 1 < f := by have := (Finset.mem_erase.mp hf).1; omega
      let : NeZero f := ⟨hfp.ne'⟩
      have hflog := (nonzero_coefficient_log N h hh top k f hfp hc).trans hlevel
      have hs := Finset.sum_le_sum (s := primitiveFamily f) (fun χ hχ => show
          ‖restrictedColumn true N (N*ps.prod) f χ‖ ≤
            ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N ps) +
              ((50/193:ℝ)*Real.sqrt N)*Real.log (f:ℝ) from by
        have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
        have ha := checked_nonprincipal (N := N) χ hfgt hprim hlo hflog
        have hq := mul_le_mul_of_nonneg_left
          (Section4.PrunedMixedMoment.quadraticPoissonValue_le χ) (Real.sqrt_nonneg (N:ℝ))
        have hr := restrictedColumn_norm_le true hN (Nat.mul_pos hN hpp) f χ
        change _ ≤ _ + restrictionLoss N ps at hr
        nlinarith [Real.sqrt_nonneg (N:ℝ)])
      simpa only [Finset.sum_const, nsmul_eq_mul] using hs

/-- Parameterized original quadratic ordinary sum, with no free AP or numeric
lower-bound premise. The remaining finite expressions must be certified per
cell; the already-closed first cell is not extrapolated. -/
theorem quadratic_ordinary_lower {N : ℕ} (hN : 0 < N) (he : Even N)
    (hlo : 42.83 ≤ Real.log (N:ℝ)) (h : ℝ) (hh : 0 < h) (top k : ℕ) (hk : top ≤ k)
    (hlevel : h*k ≤ 1000) (y : ℝ) :
    1-normalizedGap (logCost h) fullDensity false k (completeOddPrimes h top) -
      (weightedAmplitude (lowerTerms (logCost h) k (completePrimes N h top))
          (primitiveWeight ((3/10:ℝ)*Real.sqrt N+2+restrictionLoss N (completePrimes N h top))
            ((50/193:ℝ)*Real.sqrt N)) +
        middleDebit true N (Real.exp (h*top)) y + squareDebit true N (Real.exp (h*top)) +
        deletionLoss true N) / normalizingMass true N (Real.exp (h*top)) ≤
    ordinaryPrimeSum true N (Real.exp (h*top)) y / normalizingMass true N (Real.exp (h*top)) := by
  have hm := normalizingMass_pos true hN (Real.exp (h*top))
  have hf := quadratic_grouped_fee hN hlo h hh top k hlevel
  have hg := ordinary_lower_actual_fee true hN he h hh top k hk y
  have hc := add_le_add_right (add_le_add_right (add_le_add_right hf
    (middleDebit true N (Real.exp (h*top)) y)) (squareDebit true N (Real.exp (h*top))))
      (deletionLoss true N)
  have hd := div_le_div_of_nonneg_right hc hm.le
  simp only [add_div] at hd hg ⊢
  linarith only [hd, hg]

end
end Section4.OrdinaryLowerParametric
