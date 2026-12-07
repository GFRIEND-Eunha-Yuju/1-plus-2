import Section4Integration.Run5NextLedgerConsumer
import Section4Integration.ExactConductorSupport

/-! Original paperCell 5. Analytic reduction using the exact new
capacity202/cutoff67 table, retaining all signs and prime lcm gates.
This module alone is not a numerical budget certificate. -/
namespace Section4Integration.Run5NextLedgerIntegral
open MeasureTheory
open Section4 Section4.Strategy Section4.ConvertedCongruence
open Section4.FiniteRosser Section4.RosserLocalDensity Section4.RosserArithmetic
open Section4Integration.RosserDeletionDiscount
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1OwnedGroups
open Section4Integration.Run1GroupedCharacters
open Section4Integration.Run1GroupedIntegral
open Section4Integration.Run1ConductorIntegral (exactConductors)
open Section4Integration.Run5NextLedgerConsumer
open Section4Integration.Run5NextConductorLiterals.Normalized
open Section4Integration.RosserCharacterFoldCoprime
open FirstCellDoubleRamp FirstCellCharacterAverage
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

/-- No sieve coefficient occurs in this actual primitive-character ensemble. -/
def bareIntegrand (N : ℕ) (i : Fin 1) (j : Fin 5) (pair : Bool)
    (Q : Finset ℕ) (f : ℕ) (t : ℝ) : ℂ :=
  ∑ ψ ∈ conductorFibre f, residueCoefficient N ψ *
    tensorIntegrand 4 (logRight (sourceIndex i)) N Q
      (runR N (sourceIndex i) j) (runR N (sourceIndex i) j) (fun _ => 1)
      (rWeight (sourceIndex i) j pair) (sWeight (sourceIndex i) j pair) ψ t

def bareFee (N : ℕ) (i : Fin 1) (j : Fin 5) (pair : Bool)
    (Q : Finset ℕ) (f : ℕ) : ℝ := ∫ t : ℝ, ‖bareIntegrand N i j pair Q f t‖

def exceptionalQ (N : ℕ) (i : Fin 1) (j : Fin 5) : Finset ℕ :=
  (ownedQ N (sourceIndex i) j).filter (fun q => q ∈ selected N i j)

theorem bareFee_nonneg (N : ℕ) (i : Fin 1) (j : Fin 5) (pair : Bool)
    (Q : Finset ℕ) (f : ℕ) : 0 ≤ bareFee N i j pair Q f :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem tensorIntegrand_sum_singleton {d : ℕ} (J : ℕ) (b N : ℝ)
    (Q R S : Finset ℕ) (u v w : ℕ → ℂ) (χ : DirichletCharacter ℂ d) (t : ℝ) :
    tensorIntegrand J b N Q R S u v w χ t =
      ∑ q ∈ Q, u q * tensorIntegrand J b N {q} R S (fun _ => 1) v w χ t := by
  simp only [tensorIntegrand_eq_sum, Finset.sum_singleton, one_mul,
    Finset.mul_sum, mul_assoc]

theorem primitiveIntegrand_split (N : ℕ) (i : Fin 1) (j : Fin 5)
    (pair : Bool) (f : ℕ) (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    primitiveIntegrand N (sourceIndex i) j pair f ψ t =
      actualWeight N i j f 1 *
        tensorIntegrand 4 (logRight (sourceIndex i)) N (ownedQ N (sourceIndex i) j)
          (runR N (sourceIndex i) j) (runR N (sourceIndex i) j) (fun _ => 1)
          (rWeight (sourceIndex i) j pair) (sWeight (sourceIndex i) j pair) ψ t -
      ∑ q ∈ exceptionalQ N i j, actualWeight N i j (Nat.lcm f q) 1 *
        tensorIntegrand 4 (logRight (sourceIndex i)) N {q}
          (runR N (sourceIndex i) j) (runR N (sourceIndex i) j) (fun _ => 1)
          (rWeight (sourceIndex i) j pair) (sWeight (sourceIndex i) j pair) ψ t := by
  rw [primitiveIntegrand, tensorIntegrand_sum_singleton]
  have hs := actual_q_column_split N f (sourceIndex i) j
    (fun q => tensorIntegrand 4 (logRight (sourceIndex i)) N {q}
      (runR N (sourceIndex i) j) (runR N (sourceIndex i) j) (fun _ => 1)
      (rWeight (sourceIndex i) j pair) (sWeight (sourceIndex i) j pair) ψ t)
  change (∑ q ∈ ownedQ N (sourceIndex i) j, _ * _) = _ at hs
  convert hs using 1
  · rfl
  · rw [tensorIntegrand_sum_singleton]
    simp only [one_mul]
    rfl

/-- Exact signed factorization, before any triangle inequality or norm. -/
theorem fibreIntegrand_split (N : ℕ) (i : Fin 1) (j : Fin 5)
    (pair : Bool) (f : ℕ) (t : ℝ) :
    fibreIntegrand N (sourceIndex i) j pair f t =
      actualWeight N i j f 1 *
        bareIntegrand N i j pair (ownedQ N (sourceIndex i) j) f t -
      ∑ q ∈ exceptionalQ N i j, actualWeight N i j (Nat.lcm f q) 1 *
        bareIntegrand N i j pair {q} f t := by
  unfold Run1GroupedIntegral.fibreIntegrand bareIntegrand
  simp_rw [primitiveIntegrand_split, mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl; intro ψ hψ; ring
  · apply Finset.sum_congr rfl; intro q hq
    apply Finset.sum_congr rfl; intro ψ hψ; ring

theorem bareIntegrand_integrable (N : ℕ) (hN : 0 < N) (i : Fin 1) (j : Fin 5)
    (pair : Bool) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (f : ℕ) :
    Integrable (bareIntegrand N i j pair Q f) := by
  apply integrable_finsetSum
  intro ψ hψ
  apply Integrable.const_mul
  apply tensorIntegrand_integrable 4
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 43) (Run1GroupedSource.right_ge _))
    (by exact_mod_cast hN) _ _ _ _ _ _ hQ
  · exact fun r hr => (mem_runR.mp hr).1.pos
  · exact fun s hs => (mem_runR.mp hs).1.pos

theorem fibreIntegrand_norm_le (N : ℕ) (i : Fin 1) (j : Fin 5)
    (pair : Bool) (f : ℕ) (t : ℝ) :
    ‖fibreIntegrand N (sourceIndex i) j pair f t‖ ≤
      ‖actualWeight N i j f 1‖ *
        ‖bareIntegrand N i j pair (ownedQ N (sourceIndex i) j) f t‖ +
      ∑ q ∈ exceptionalQ N i j, ‖actualWeight N i j (Nat.lcm f q) 1‖ *
        ‖bareIntegrand N i j pair {q} f t‖ := by
  rw [fibreIntegrand_split]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply add_le_add_right
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])

theorem fibreFee_le (N : ℕ) (hN : 0 < N) (i : Fin 1) (j : Fin 5)
    (pair : Bool) (f : ℕ) :
    fibreFee N (sourceIndex i) j pair f ≤
      ‖actualWeight N i j f 1‖ *
        bareFee N i j pair (ownedQ N (sourceIndex i) j) f +
      ∑ q ∈ exceptionalQ N i j, ‖actualWeight N i j (Nat.lcm f q) 1‖ *
        bareFee N i j pair {q} f := by
  have hmain := (bareIntegrand_integrable N hN i j pair (ownedQ N (sourceIndex i) j)
    (fun q hq => (mem_ownedQ.mp hq).1.pos) f).norm
  have hgate : ∀ q ∈ exceptionalQ N i j, Integrable
      (fun t => ‖actualWeight N i j (Nat.lcm f q) 1‖ *
        ‖bareIntegrand N i j pair {q} f t‖) := by
    intro q hq
    apply Integrable.const_mul
    apply Integrable.norm
    apply bareIntegrand_integrable N hN i j pair {q} _ f
    intro p hp
    have he : p = q := Finset.mem_singleton.mp hp
    subst p
    exact (mem_ownedQ.mp (Finset.mem_filter.mp hq).1).1.pos
  have hle := integral_mono
    (fibreIntegrand_integrable N hN (sourceIndex i) j pair f).norm
    ((hmain.const_mul _).add (integrable_finsetSum _ hgate))
    (fibreIntegrand_norm_le N i j pair f)
  simp only [Pi.add_apply] at hle
  rw [integral_add (hmain.const_mul _) (integrable_finsetSum _ hgate),
    integral_const_mul, integral_finsetSum _ hgate] at hle
  simpa only [fibreFee, bareFee, integral_const_mul] using hle


/-- Keep off-carrier values exactly zero; the selected coefficient is zero there. -/
def coefficientLedger (i : Fin 1) (j : Fin 5) (f : ℕ) : ℝ :=
  if f ∈ ledgerCarrier j then normalizedLedger i j f else 0

/-- Each exceptional prime has its own exact LCM row and support. -/
def gateLedger (i : Fin 1) (j : Fin 5) (q f : ℕ) : ℝ :=
  if f ∈ gateCarrier j q then normalizedLedger i j (Nat.lcm f q) else 0

theorem coefficientLedger_nonneg (i : Fin 1) (j : Fin 5) (f : ℕ) :
    0 ≤ coefficientLedger i j f := by
  unfold coefficientLedger
  split
  · exact normalizedLedger_nonneg i j f
  · exact le_refl _

theorem gateLedger_nonneg (i : Fin 1) (j : Fin 5) (q f : ℕ) :
    0 ≤ gateLedger i j q f := by
  unfold gateLedger
  split
  · exact normalizedLedger_nonneg i j (Nat.lcm f q)
  · exact le_refl _

theorem actual_coefficient_le (N : ℕ) (i : Fin 1) (j : Fin 5) {f : ℕ}
    (hf : f ∈ divisorSet (selected N i j)) :
    ‖actualWeight N i j f 1‖ / survival (selected N i j).toFinset ≤
      coefficientLedger i j f := by
  unfold coefficientLedger
  split
  · exact actualWeight_le_normalizedLedger N i j hf
  · rename_i hn
    rw [actualWeight_eq_zero_off_carrier N i j hf hn, norm_zero, zero_div]

theorem actual_gate_coefficient_le (N : ℕ) (i : Fin 1) (j : Fin 5) {q f : ℕ}
    (hf : f ∈ divisorSet (selected N i j)) (hq : q ∈ selected N i j) :
    ‖actualWeight N i j (Nat.lcm f q) 1‖ / survival (selected N i j).toFinset ≤
      gateLedger i j q f := by
  unfold gateLedger
  split
  · exact actual_lcmWeight_le_normalizedLedger N i j hf hq
  · rename_i hn
    rw [actual_lcmWeight_eq_zero_off_gateCarrier N i j hf hq hn, norm_zero, zero_div]

/-- The remaining fees contain actual coefficient-free primitive ensembles,
not envelopes supplied by the caller.  Every actual selected-prime q gate remains. -/
def ledgerFee (N : ℕ) (i : Fin 1) (j : Fin 5) (pair : Bool) (f : ℕ) : ℝ :=
  coefficientLedger i j f * bareFee N i j pair (ownedQ N (sourceIndex i) j) f +
    ∑ q ∈ exceptionalQ N i j, gateLedger i j q f * bareFee N i j pair {q} f

theorem ledgerFee_nonneg (N : ℕ) (i : Fin 1) (j : Fin 5) (pair : Bool) (f : ℕ) :
    0 ≤ ledgerFee N i j pair f := by
  exact add_nonneg (mul_nonneg (coefficientLedger_nonneg i j f)
    (bareFee_nonneg N i j pair _ f)) (Finset.sum_nonneg (fun q _ =>
      mul_nonneg (gateLedger_nonneg i j q f) (bareFee_nonneg N i j pair _ f)))

theorem fibreFee_div_le_ledgerFee (N : ℕ) (hN : 0 < N) (i : Fin 1) (j : Fin 5)
    (pair : Bool) {f : ℕ} (hf : f ∈ divisorSet (selected N i j)) :
    fibreFee N (sourceIndex i) j pair f / survival (selected N i j).toFinset ≤
      ledgerFee N i j pair f := by
  have h := div_le_div_of_nonneg_right (fibreFee_le N hN i j pair f)
    (selected_survival_pos N i j).le
  simp only [add_div, Finset.sum_div, mul_div_right_comm] at h
  apply h.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (actual_coefficient_le N i j hf)
      (bareFee_nonneg N i j pair _ f)
  · apply Finset.sum_le_sum
    intro q hq
    exact mul_le_mul_of_nonneg_right
      (actual_gate_coefficient_le N i j hf (Finset.mem_filter.mp hq).2)
      (bareFee_nonneg N i j pair _ f)

/-- This carrier is independent of N, and includes all prime-gate LCM preimages. -/
def fixedCarrier (i : Fin 1) (j : Fin 5) : Finset ℕ :=
  (ledgerCarrier j ∪ (fullPrimes i j).toFinset.biUnion (gateCarrier j)).filter
    (fun f => 0 < f ∧ f ≠ 1)

def minimizedFee (N : ℕ) (i : Fin 1) (j : Fin 5) (f : ℕ) : ℝ :=
  min (ledgerFee N i j true f) (ledgerFee N i j false f)

def ledgerIntegral (N : ℕ) (i : Fin 1) (j : Fin 5) : ℝ :=
  ∑ f ∈ fixedCarrier i j, minimizedFee N i j f

theorem minimizedFee_nonneg (N : ℕ) (i : Fin 1) (j : Fin 5) (f : ℕ) :
    0 ≤ minimizedFee N i j f :=
  le_min (ledgerFee_nonneg N i j true f) (ledgerFee_nonneg N i j false f)

theorem exactConductors_subset_selected (N : ℕ) (i : Fin 1) (j : Fin 5) :
    exactConductors N (sourceIndex i) j ⊆ divisorSet (selected N i j) := by
  intro f hf
  exact ExactConductorSupport.divisors_subset_divisorSet
    (selected_primeTable N (sourceIndex i) j) (Finset.mem_filter.mp hf).1

theorem minimizedFee_eq_zero_off_fixed (N : ℕ) (i : Fin 1) (j : Fin 5) {f : ℕ}
    (hf : 0 < f ∧ f ≠ 1) (hn : f ∉ fixedCarrier i j) :
    minimizedFee N i j f = 0 := by
  have hnot : f ∉ ledgerCarrier j ∪
      (fullPrimes i j).toFinset.biUnion (gateCarrier j) := by
    intro hm
    exact hn (Finset.mem_filter.mpr ⟨hm,hf⟩)
  have hc : f ∉ ledgerCarrier j := fun hm => hnot (Finset.mem_union_left _ hm)
  have hg : ∀ q ∈ exceptionalQ N i j, f ∉ gateCarrier j q := by
    intro q hq hm
    have hfull : q ∈ (fullPrimes i j).toFinset := List.mem_toFinset.mpr
      ((selected_sublist N i j).subset (Finset.mem_filter.mp hq).2)
    exact hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hfull,hm⟩))
  have he : ∀ pair, ledgerFee N i j pair f = 0 := by
    intro pair
    simp only [ledgerFee, coefficientLedger, ite_eq_right hc, zero_mul, zero_add]
    apply Finset.sum_eq_zero
    intro q hq
    simp only [gateLedger, ite_eq_right (hg q hq), zero_mul]
  simp only [minimizedFee, he, min_self]

/-- Actual selected coefficients have been paid by certified integer rows.
Only the genuine primitive-character integrals remain to be bounded numerically. -/
theorem integralFee_div_le_ledgerIntegral (N : ℕ) (hN : 0 < N)
    (i : Fin 1) (j : Fin 5) :
    integralFee N (sourceIndex i) j / survival (selected N i j).toFinset ≤
      ledgerIntegral N i j := by
  have hd := selected_survival_pos N i j
  have hterm : ∀ f ∈ exactConductors N (sourceIndex i) j,
      min (fibreFee N (sourceIndex i) j true f) (fibreFee N (sourceIndex i) j false f) /
        survival (selected N i j).toFinset ≤ minimizedFee N i j f := by
    intro f hf
    rw [← min_div_div_right hd.le]
    exact min_le_min (fibreFee_div_le_ledgerFee N hN i j true
      (exactConductors_subset_selected N i j hf)) (fibreFee_div_le_ledgerFee N hN i j false
      (exactConductors_subset_selected N i j hf))
  unfold integralFee
  rw [Finset.sum_div]
  apply (Finset.sum_le_sum hterm).trans
  let A := exactConductors N (sourceIndex i) j
  let K := fixedCarrier i j
  have he : (∑ f ∈ A ∩ K, minimizedFee N i j f) = ∑ f ∈ A, minimizedFee N i j f := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro f hf hnot
    have hk : f ∉ K := fun hm => hnot (Finset.mem_inter.mpr ⟨hf,hm⟩)
    exact minimizedFee_eq_zero_off_fixed N i j
      ⟨Run1ConductorIntegral.exactConductors_pos hf,
        Run1ConductorIntegral.exactConductors_ne_one hf⟩ hk
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun f _ _ => minimizedFee_nonneg N i j f)

theorem groupNonprincipal_norm_le_ledgerIntegral (N : ℕ) (hN : 0 < N)
    (i : Fin 1) (j : Fin 5) (hb : Real.log (N:ℝ) ≤ (logRight (sourceIndex i):ℝ)) :
    ‖groupNonprincipal N (sourceIndex i) j‖ ≤
      (Real.sqrt (N:ℝ)/(2*Real.pi)) * survival (selected N i j).toFinset *
        ledgerIntegral N i j := by
  have h := (div_le_iff₀ (selected_survival_pos N i j)).mp
    (integralFee_div_le_ledgerIntegral N hN i j)
  have hp : 0 ≤ Real.sqrt (N:ℝ)/(2*Real.pi) := by positivity
  apply (groupNonprincipal_norm_le N (sourceIndex i) j hN hb).trans
  nlinarith only [mul_le_mul_of_nonneg_left h hp]

end
end Section4Integration.Run5NextLedgerIntegral
