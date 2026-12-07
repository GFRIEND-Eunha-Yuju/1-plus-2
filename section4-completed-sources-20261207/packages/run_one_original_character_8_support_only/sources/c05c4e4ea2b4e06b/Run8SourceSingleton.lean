import Section4Integration.Run1FiniteMeans
import Section4Integration.Run8GateSingleton

/-! Actual source singleton integrals, without a conductor-table assumption.
The exact signed Q split is retained before taking norms.  Divisible prime
LCM branches vanish by the actual character value; other branches pay the
whole finite-fibre cardinality over sqrt(q), not an unproved deletion.
No original cell numerical allowance is asserted by this module. -/
namespace Section4Integration.Run8SourceSingleton
open MeasureTheory
open Section4 Section4.Strategy Section4.ConvertedCongruence
open Section4.FiniteRosser Section4.RosserLocalDensity Section4.RosserArithmetic
open Section4.ComplexKernel Section4.WeightedConvertedTriple
open Section4.ConvertedMellin Section4.ConvertedLogMoments Section4.ConvertedTripleIntegral
open Run1CharacterParameters Run1OwnedGroups Run1GroupedCharacters Run1GroupedIntegral
open RosserCharacterFoldCoprime Run1FiniteMeans Run1SignedEnvelope
open FirstCellDoubleRamp FirstCellCharacterAverage FirstCellPrimitiveMoments
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

abbrev actualWeight (N : ℕ) (i : Fin 16) (j : Fin 5) (f q : ℕ) : ℂ :=
  Run1RetainedIntegral.qWeight N i j f q

/-- No sieve coefficient occurs in this actual primitive-character ensemble. -/
def bareIntegrand (N : ℕ) (i : Fin 16) (j : Fin 5) (pair : Bool)
    (Q : Finset ℕ) (f : ℕ) (t : ℝ) : ℂ :=
  ∑ ψ ∈ conductorFibre f, residueCoefficient N ψ *
    tensorIntegrand 4 (logRight i) N Q
      (runR N i j) (runR N i j) (fun _ => 1)
      (rWeight i j pair) (sWeight i j pair) ψ t

def bareFee (N : ℕ) (i : Fin 16) (j : Fin 5) (pair : Bool)
    (Q : Finset ℕ) (f : ℕ) : ℝ := ∫ t : ℝ, ‖bareIntegrand N i j pair Q f t‖

def exceptionalQ (N : ℕ) (i : Fin 16) (j : Fin 5) : Finset ℕ :=
  (ownedQ N i j).filter (fun q => q ∈ selectedPrimes N i j)

theorem bareFee_nonneg (N : ℕ) (i : Fin 16) (j : Fin 5) (pair : Bool)
    (Q : Finset ℕ) (f : ℕ) : 0 ≤ bareFee N i j pair Q f :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem tensorIntegrand_sum_singleton {d : ℕ} (J : ℕ) (b N : ℝ)
    (Q R S : Finset ℕ) (u v w : ℕ → ℂ) (χ : DirichletCharacter ℂ d) (t : ℝ) :
    tensorIntegrand J b N Q R S u v w χ t =
      ∑ q ∈ Q, u q * tensorIntegrand J b N {q} R S (fun _ => 1) v w χ t := by
  simp only [tensorIntegrand_eq_sum, Finset.sum_singleton, one_mul,
    Finset.mul_sum, mul_assoc]

theorem primitiveIntegrand_split (N : ℕ) (i : Fin 16) (j : Fin 5)
    (pair : Bool) (f : ℕ) (ψ : DirichletCharacter ℂ f) (t : ℝ) :
    primitiveIntegrand N i j pair f ψ t =
      actualWeight N i j f 1 *
        tensorIntegrand 4 (logRight i) N (ownedQ N i j)
          (runR N i j) (runR N i j) (fun _ => 1)
          (rWeight i j pair) (sWeight i j pair) ψ t -
      ∑ q ∈ exceptionalQ N i j, actualWeight N i j (Nat.lcm f q) 1 *
        tensorIntegrand 4 (logRight i) N {q}
          (runR N i j) (runR N i j) (fun _ => 1)
          (rWeight i j pair) (sWeight i j pair) ψ t := by
  rw [primitiveIntegrand, tensorIntegrand_sum_singleton]
  have hs := actual_q_column_split N f i j
    (fun q => tensorIntegrand 4 (logRight i) N {q}
      (runR N i j) (runR N i j) (fun _ => 1)
      (rWeight i j pair) (sWeight i j pair) ψ t)
  change (∑ q ∈ ownedQ N i j, _ * _) = _ at hs
  convert hs using 1
  · rfl
  · rw [tensorIntegrand_sum_singleton]
    simp only [one_mul]
    rfl

/-- Exact signed factorization, before any triangle inequality or norm. -/
theorem fibreIntegrand_split (N : ℕ) (i : Fin 16) (j : Fin 5)
    (pair : Bool) (f : ℕ) (t : ℝ) :
    fibreIntegrand N i j pair f t =
      actualWeight N i j f 1 *
        bareIntegrand N i j pair (ownedQ N i j) f t -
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

theorem bareIntegrand_integrable (N : ℕ) (hN : 0 < N) (i : Fin 16) (j : Fin 5)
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

theorem fibreIntegrand_norm_le (N : ℕ) (i : Fin 16) (j : Fin 5)
    (pair : Bool) (f : ℕ) (t : ℝ) :
    ‖fibreIntegrand N i j pair f t‖ ≤
      ‖actualWeight N i j f 1‖ *
        ‖bareIntegrand N i j pair (ownedQ N i j) f t‖ +
      ∑ q ∈ exceptionalQ N i j, ‖actualWeight N i j (Nat.lcm f q) 1‖ *
        ‖bareIntegrand N i j pair {q} f t‖ := by
  rw [fibreIntegrand_split]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply add_le_add_right
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])

theorem fibreFee_le (N : ℕ) (hN : 0 < N) (i : Fin 16) (j : Fin 5)
    (pair : Bool) (f : ℕ) :
    fibreFee N i j pair f ≤
      ‖actualWeight N i j f 1‖ *
        bareFee N i j pair (ownedQ N i j) f +
      ∑ q ∈ exceptionalQ N i j, ‖actualWeight N i j (Nat.lcm f q) 1‖ *
        bareFee N i j pair {q} f := by
  have hmain := (bareIntegrand_integrable N hN i j pair (ownedQ N i j)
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
    (fibreIntegrand_integrable N hN i j pair f).norm
    ((hmain.const_mul _).add (integrable_finsetSum _ hgate))
    (fibreIntegrand_norm_le N i j pair f)
  simp only [Pi.add_apply] at hle
  rw [integral_add (hmain.const_mul _) (integrable_finsetSum _ hgate),
    integral_const_mul, integral_finsetSum _ hgate] at hle
  simpa only [fibreFee, bareFee, integral_const_mul] using hle


theorem quarter_column {d : ℕ} (N : ℕ) (i : Fin 16) (j : Fin 5)
    (ψ : DirichletCharacter ℂ d) (t : ℝ) :
    weightedThirdColumn (runR N i j) (sWeight i j false) ψ t =
      weightedThirdColumn (runR N i j) (wholeWeight i j) ψ t / 4 := by
  simp only [weightedThirdColumn, sWeight, Bool.false_eq_true, ↓reduceIte,
    wholeWeight, div_mul_eq_mul_div, Finset.sum_div]

theorem bare_norm_le_triples (N : ℕ) (hN : 0<N) (i : Fin 16) (j : Fin 5)
    (Q : Finset ℕ) (f : ℕ) (t : ℝ) :
    ‖bareIntegrand N i j false Q f t‖ ≤
      ((∑ ψ ∈ conductorFibre f,
        ‖weightedThirdColumn Q (fun _ => 1) ψ t‖ *
        ‖weightedThirdColumn (runR N i j) (wholeWeight i j) ψ t‖^2) *
        ‖convertedKernel 4 (logRight i) (criticalLine t)‖) / 4 := by
  unfold bareIntegrand
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_le_sum
  intro ψ hψ
  have hc := residueCoefficient_norm_le_one N ψ
  rw [tensorIntegrand, quarter_column]
  simp only [norm_mul, norm_div, Section4Integration.Run1GroupedIntegral.rWeight, Bool.false_eq_true, ↓reduceIte,
    criticalPhase_norm (by exact_mod_cast hN : (0:ℝ)<N), one_mul]
  change ‖residueCoefficient N ψ‖ *
    ((‖weightedThirdColumn Q (fun _ => 1) ψ t‖ *
      ‖weightedThirdColumn (runR N i j) (wholeWeight i j) ψ t‖ *
      (‖weightedThirdColumn (runR N i j) (wholeWeight i j) ψ t‖ / ‖(4:ℂ)‖)) * _) ≤ _
  rw [show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
  have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤
    ‖weightedThirdColumn Q (fun _ => 1) ψ t‖ *
      ‖weightedThirdColumn (runR N i j) (wholeWeight i j) ψ t‖^2 *
      ‖convertedKernel 4 (logRight i) (criticalLine t)‖ by positivity)
  nlinarith


def singletonFactor (f q : ℕ) : ℝ :=
  ((conductorFibre f).card : ℝ) * Real.sqrt ((q : ℝ)⁻¹)

theorem singletonFactor_nonneg (f q : ℕ) : 0 ≤ singletonFactor f q := by
  unfold singletonFactor
  positivity

theorem bareIntegrand_eq_zero_of_prime_dvd (N : ℕ) (i : Fin 16) (j : Fin 5)
    (pair : Bool) {q f : ℕ} (hq : q.Prime) (hdiv : q ∣ f) (t : ℝ) :
    bareIntegrand N i j pair {q} f t = 0 := by
  apply Finset.sum_eq_zero
  intro ψ _
  simp only [tensorIntegrand,
    Run8GateSingleton.column_eq_zero_of_prime_dvd ψ hq hdiv t, zero_mul, mul_zero]

theorem bareFee_eq_zero_of_prime_dvd (N : ℕ) (i : Fin 16) (j : Fin 5)
    (pair : Bool) {q f : ℕ} (hq : q.Prime) (hdiv : q ∣ f) :
    bareFee N i j pair {q} f = 0 := by
  simp only [bareFee, bareIntegrand_eq_zero_of_prime_dvd N i j pair hq hdiv,
    norm_zero, integral_zero]

theorem bare_norm_le_singleton (N : ℕ) (hN : 0<N) (i : Fin 16) (j : Fin 5)
    {q f : ℕ} (hq : 0<q) (hf : 0<f) (hf1 : f≠1)
    (hb : Real.log (N:ℝ) ≤ (logRight i:ℝ)) (t : ℝ) (C : VariableConfig) :
    ‖bareIntegrand N i j false {q} f t‖ ≤
      singletonFactor f q *
        (logEnvelope (averagedA C f i j) (averagedB C i j) 0 t)^2 *
        ‖convertedKernel 4 (logRight i) (criticalLine t)‖ / 4 := by
  letI : NeZero f := ⟨hf.ne'⟩
  have hsum := Run8GateSingleton.squared_column_first_moment_le
    (conductorFibre f) (runR N i j) (wholeWeight i j) hq t
    (logEnvelope (averagedA C f i j) (averagedB C i j) 0 t)
    (fun ψ hψ => actual_whole_column_le N f hN hf hf1 i j hb ψ hψ t C)
  exact (bare_norm_le_triples N hN i j {q} f t).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)) (by norm_num))

/-- The analytic fee used only for nonunit-free singleton branches. -/
def singletonFee (i : Fin 16) (j : Fin 5) (f q : ℕ) (C : VariableConfig) : ℝ :=
  2 * selectedFactor 4 (logRight i) * envelopeCap
    (singletonFactor f q * (averagedA C f i j)^2 / 4)
    (singletonFactor f q * (2 * averagedA C f i j * averagedB C i j) / 4)
    (singletonFactor f q * (averagedB C i j)^2 / 4)

theorem bareFee_le_singletonFee (N : ℕ) (hN : 0<N) (i : Fin 16) (j : Fin 5)
    {q f : ℕ} (hq : 0<q) (hf : 0<f) (hf1 : f≠1)
    (hb : Real.log (N:ℝ) ≤ (logRight i:ℝ)) (C : VariableConfig) :
    bareFee N i j false {q} f ≤ singletonFee i j f q C := by
  have hright : 0 < (logRight i:ℝ) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<43) (Run1GroupedSource.right_ge _)
  have hA := averagedA_nonneg C f i j
  have hB := averagedB_nonneg C i j
  have hD := singletonFactor_nonneg f q
  apply le_trans (integral_mono
    (bareIntegrand_integrable N hN i j false {q}
      (fun p hp => (Finset.mem_singleton.mp hp) ▸ hq) f).norm
    (envelope_kernel_integrable 4 hright _ _ _) (fun t => ?_))
    (envelope_kernel_integral_le 4 hright (by positivity) (by positivity) (by positivity))
  convert bare_norm_le_singleton N hN i j hq hf hf1 hb t C using 1
  dsimp [logEnvelope]
  ring

/-- Keep both LCM preimages; this is zero on q|f by the actual column. -/
def gatedSingletonFee (i : Fin 16) (j : Fin 5) (f q : ℕ) (C : VariableConfig) : ℝ :=
  if q ∣ f then 0 else singletonFee i j f q C

theorem bareFee_le_gatedSingletonFee (N : ℕ) (hN : 0<N) (i : Fin 16) (j : Fin 5)
    {q f : ℕ} (hq : q.Prime) (hf : 0<f) (hf1 : f≠1)
    (hb : Real.log (N:ℝ) ≤ (logRight i:ℝ)) (C : VariableConfig) :
    bareFee N i j false {q} f ≤ gatedSingletonFee i j f q C := by
  unfold gatedSingletonFee
  split
  · rename_i hdiv
    exact le_of_eq (bareFee_eq_zero_of_prime_dvd N i j false hq hdiv)
  · exact bareFee_le_singletonFee N hN i j hq.pos hf hf1 hb C

/-- Source-bound gate improvement.  The main full-Q integral and all exact
coefficient/LCM weights remain explicit; they have NOT been paid numerically. -/
theorem fibreFee_le_gatedSingletons (N : ℕ) (hN : 0<N) (i : Fin 16) (j : Fin 5)
    {f : ℕ} (hf : 0<f) (hf1 : f≠1)
    (hb : Real.log (N:ℝ) ≤ (logRight i:ℝ)) (C : VariableConfig) :
    fibreFee N i j false f ≤
      ‖actualWeight N i j f 1‖ * bareFee N i j false (ownedQ N i j) f +
      ∑ q ∈ exceptionalQ N i j, ‖actualWeight N i j (Nat.lcm f q) 1‖ *
        gatedSingletonFee i j f q C := by
  apply (fibreFee_le N hN i j false f).trans
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro q hq
  exact mul_le_mul_of_nonneg_left
    (bareFee_le_gatedSingletonFee N hN i j
      (mem_ownedQ.mp (Finset.mem_filter.mp hq).1).1 hf hf1 hb C) (norm_nonneg _)

end
end Section4Integration.Run8SourceSingleton
