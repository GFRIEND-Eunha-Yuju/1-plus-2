import Section4Integration.Run5NextLedgerIntegral
import Section4Integration.Run1FiniteMeans

/-! Original paperCell 5. Analytic reduction using the exact new
capacity202/cutoff67 table, retaining all signs and prime lcm gates.
This module alone is not a numerical budget certificate. -/
namespace Section4Integration.Run5NextMeanIntegral
open MeasureTheory
open Section4 Section4.ComplexKernel Section4.WeightedConvertedTriple Section4.ConvertedCongruence
open Section4.ConvertedMellin Section4.ConvertedLogMoments Section4.ConvertedTripleIntegral
open Section4Integration.Run1CharacterParameters Section4Integration.Run1OwnedGroups
open Section4Integration.Run1GroupedCharacters Section4Integration.Run1GroupedIntegral
open Section4Integration.Run5NextLedgerConsumer Section4Integration.Run5NextLedgerIntegral
open Section4Integration.Run5NextConductorLiterals.Normalized
open Section4Integration.Run1FiniteMeans Section4Integration.Run1SignedEnvelope
open FirstCellDoubleRamp FirstCellCharacterAverage FirstCellPrimitiveMoments
open FirstCellVariableIntegral (VariableConfig)
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

def pairFactor (N : ℕ) (i : Fin 1) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ) : ℝ :=
  Real.sqrt (variance (qWindow N (sourceIndex i) j Q hQ) f) *
    Real.sqrt (variance (rWindow N (sourceIndex i) j) f)

def squareFactor (N : ℕ) (i : Fin 1) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ) : ℝ :=
  Real.sqrt ((conductorFibre f).card:ℝ) *
    Real.sqrt (variance (qWindow N (sourceIndex i) j Q hQ) f)

theorem pairFactor_nonneg (N : ℕ) (i : Fin 1) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ) : 0 ≤ pairFactor N i j Q hQ f := by
  unfold pairFactor; positivity

theorem squareFactor_nonneg (N : ℕ) (i : Fin 1) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ) : 0 ≤ squareFactor N i j Q hQ f := by
  unfold squareFactor; positivity

theorem quarter_column {d : ℕ} (N : ℕ) (i : Fin 16) (j : Fin 5)
    (ψ : DirichletCharacter ℂ d) (t : ℝ) :
    weightedThirdColumn (runR N i j) (sWeight i j false) ψ t =
      weightedThirdColumn (runR N i j) (wholeWeight i j) ψ t / 4 := by
  simp only [weightedThirdColumn, sWeight, Bool.false_eq_true, ↓reduceIte,
    wholeWeight, div_mul_eq_mul_div, Finset.sum_div]

theorem bare_norm_le_triples (N : ℕ) (hN : 0<N) (i : Fin 1) (j : Fin 5)
    (Q : Finset ℕ) (f : ℕ) (t : ℝ) :
    ‖bareIntegrand N i j false Q f t‖ ≤
      ((∑ ψ ∈ conductorFibre f,
        ‖weightedThirdColumn Q (fun _ => 1) ψ t‖ *
        ‖weightedThirdColumn (runR N (sourceIndex i) j) (wholeWeight (sourceIndex i) j) ψ t‖^2) *
        ‖convertedKernel 4 (logRight (sourceIndex i)) (criticalLine t)‖) / 4 := by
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
      ‖weightedThirdColumn (runR N (sourceIndex i) j) (wholeWeight (sourceIndex i) j) ψ t‖ *
      (‖weightedThirdColumn (runR N (sourceIndex i) j) (wholeWeight (sourceIndex i) j) ψ t‖ / ‖(4:ℂ)‖)) * _) ≤ _
  rw [show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
  have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤
    ‖weightedThirdColumn Q (fun _ => 1) ψ t‖ *
      ‖weightedThirdColumn (runR N (sourceIndex i) j) (wholeWeight (sourceIndex i) j) ψ t‖^2 *
      ‖convertedKernel 4 (logRight (sourceIndex i)) (criticalLine t)‖ by positivity)
  nlinarith

theorem bare_norm_le_pair (N : ℕ) (hN : 0<N) (i : Fin 1) (j : Fin 5)
    (Q : Finset ℕ) (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ)
    (hf : 0<f) (hf1 : f≠1) (hs : Squarefree f) (ho : Odd f)
    (hb : Real.log (N:ℝ) ≤ (logRight (sourceIndex i):ℝ)) (t : ℝ) (C : VariableConfig) :
    ‖bareIntegrand N i j false Q f t‖ ≤
      pairFactor N i j Q hQ f *
        logEnvelope (averagedA C f (sourceIndex i) j) (averagedB C (sourceIndex i) j) 0 t *
        ‖convertedKernel 4 (logRight (sourceIndex i)) (criticalLine t)‖ / 4 := by
  let E := logEnvelope (averagedA C f (sourceIndex i) j) (averagedB C (sourceIndex i) j) 0 t
  have hE : 0≤E := logEnvelope_nonneg (averagedA_nonneg C f _ j) (averagedB_nonneg C _ j) le_rfl t
  have hm := pair_mean_le (qWindow N (sourceIndex i) j Q hQ)
    (rWindow N (sourceIndex i) j) hf hs ho t
  have hsum : (∑ ψ ∈ conductorFibre f,
      ‖weightedThirdColumn Q (fun _ => 1) ψ t‖ *
      ‖weightedThirdColumn (runR N (sourceIndex i) j) (wholeWeight (sourceIndex i) j) ψ t‖^2) ≤
      pairFactor N i j Q hQ f * E := by
    calc
      _ ≤ ∑ ψ ∈ conductorFibre f,
          (‖weightedThirdColumn Q (fun _ => 1) ψ t‖ *
           ‖weightedThirdColumn (runR N (sourceIndex i) j) (wholeWeight (sourceIndex i) j) ψ t‖) * E := by
        apply Finset.sum_le_sum
        intro ψ hψ
        have he := actual_whole_column_le N f hN hf hf1 (sourceIndex i) j hb ψ hψ t C
        change ‖weightedThirdColumn (runR N (sourceIndex i) j)
          (Section4Integration.Run1FiniteMeans.wholeWeight (sourceIndex i) j) ψ t‖ ≤ E at he
        have h := mul_le_mul_of_nonneg_left he (show 0 ≤
          ‖weightedThirdColumn Q (fun _ => 1) ψ t‖ *
          ‖weightedThirdColumn (runR N (sourceIndex i) j) (wholeWeight (sourceIndex i) j) ψ t‖ by positivity)
        simpa only [pow_two, mul_assoc] using h
      _ = (∑ ψ ∈ conductorFibre f, _) * E := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hE
  exact (bare_norm_le_triples N hN i j Q f t).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)) (by norm_num))

theorem bare_norm_le_square (N : ℕ) (hN : 0<N) (i : Fin 1) (j : Fin 5)
    (Q : Finset ℕ) (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ)
    (hf : 0<f) (hf1 : f≠1) (hs : Squarefree f) (ho : Odd f)
    (hb : Real.log (N:ℝ) ≤ (logRight (sourceIndex i):ℝ)) (t : ℝ) (C : VariableConfig) :
    ‖bareIntegrand N i j false Q f t‖ ≤
      squareFactor N i j Q hQ f *
        (logEnvelope (averagedA C f (sourceIndex i) j) (averagedB C (sourceIndex i) j) 0 t)^2 *
        ‖convertedKernel 4 (logRight (sourceIndex i)) (criticalLine t)‖ / 4 := by
  let E := logEnvelope (averagedA C f (sourceIndex i) j) (averagedB C (sourceIndex i) j) 0 t
  have hm := first_mean_le (qWindow N (sourceIndex i) j Q hQ) hf hs ho t
  have hsum : (∑ ψ ∈ conductorFibre f,
      ‖weightedThirdColumn Q (fun _ => 1) ψ t‖ *
      ‖weightedThirdColumn (runR N (sourceIndex i) j) (wholeWeight (sourceIndex i) j) ψ t‖^2) ≤
      squareFactor N i j Q hQ f * E^2 := by
    calc
      _ ≤ ∑ ψ ∈ conductorFibre f, ‖weightedThirdColumn Q (fun _ => 1) ψ t‖ * E^2 := by
        apply Finset.sum_le_sum
        intro ψ hψ
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (actual_whole_column_le N f hN hf hf1 (sourceIndex i) j hb ψ hψ t C) 2) (norm_nonneg _)
      _ = (∑ ψ ∈ conductorFibre f, _) * E^2 := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  exact (bare_norm_le_triples N hN i j Q f t).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)) (by norm_num))

def pairFee (N : ℕ) (i : Fin 1) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ) (C : VariableConfig) : ℝ :=
  2 * selectedFactor 4 (logRight (sourceIndex i)) * envelopeCap
    (pairFactor N i j Q hQ f * averagedA C f (sourceIndex i) j / 4)
    (pairFactor N i j Q hQ f * averagedB C (sourceIndex i) j / 4) 0

def squareFee (N : ℕ) (i : Fin 1) (j : Fin 5) (Q : Finset ℕ)
    (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ) (C : VariableConfig) : ℝ :=
  2 * selectedFactor 4 (logRight (sourceIndex i)) * envelopeCap
    (squareFactor N i j Q hQ f * (averagedA C f (sourceIndex i) j)^2 / 4)
    (squareFactor N i j Q hQ f * (2 * averagedA C f (sourceIndex i) j * averagedB C (sourceIndex i) j) / 4)
    (squareFactor N i j Q hQ f * (averagedB C (sourceIndex i) j)^2 / 4)

theorem bareFee_le_pairFee (N : ℕ) (hN : 0<N) (i : Fin 1) (j : Fin 5)
    (Q : Finset ℕ) (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ)
    (hf : 0<f) (hf1 : f≠1) (hs : Squarefree f) (ho : Odd f)
    (hb : Real.log (N:ℝ) ≤ (logRight (sourceIndex i):ℝ)) (C : VariableConfig) :
    bareFee N i j false Q f ≤ pairFee N i j Q hQ f C := by
  have hright : 0 < (logRight (sourceIndex i):ℝ) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<43) (Run1GroupedSource.right_ge _)
  have hA := averagedA_nonneg C f (sourceIndex i) j
  have hB := averagedB_nonneg C (sourceIndex i) j
  have hD := pairFactor_nonneg N i j Q hQ f
  apply le_trans (integral_mono
    (bareIntegrand_integrable N hN i j false Q (fun p hp => (mem_ownedQ.mp (hQ hp)).1.pos) f).norm
    (envelope_kernel_integrable 4 hright _ _ 0) (fun t => ?_))
    (envelope_kernel_integral_le 4 hright (by positivity) (by positivity) le_rfl)
  convert bare_norm_le_pair N hN i j Q hQ f hf hf1 hs ho hb t C using 1
  dsimp [logEnvelope]
  ring

theorem bareFee_le_squareFee (N : ℕ) (hN : 0<N) (i : Fin 1) (j : Fin 5)
    (Q : Finset ℕ) (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ)
    (hf : 0<f) (hf1 : f≠1) (hs : Squarefree f) (ho : Odd f)
    (hb : Real.log (N:ℝ) ≤ (logRight (sourceIndex i):ℝ)) (C : VariableConfig) :
    bareFee N i j false Q f ≤ squareFee N i j Q hQ f C := by
  have hright : 0 < (logRight (sourceIndex i):ℝ) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<43) (Run1GroupedSource.right_ge _)
  have hA := averagedA_nonneg C f (sourceIndex i) j
  have hB := averagedB_nonneg C (sourceIndex i) j
  have hD := squareFactor_nonneg N i j Q hQ f
  apply le_trans (integral_mono
    (bareIntegrand_integrable N hN i j false Q (fun p hp => (mem_ownedQ.mp (hQ hp)).1.pos) f).norm
    (envelope_kernel_integrable 4 hright _ _ _) (fun t => ?_))
    (envelope_kernel_integral_le 4 hright (by positivity) (by positivity) (by positivity))
  convert bare_norm_le_square N hN i j Q hQ f hf hf1 hs ho hb t C using 1
  dsimp [logEnvelope]
  ring

/-- The choice is per conductor and per actual Q column, before ledger summation. -/
theorem bareFee_le_min (N : ℕ) (hN : 0<N) (i : Fin 1) (j : Fin 5)
    (Q : Finset ℕ) (hQ : Q ⊆ ownedQ N (sourceIndex i) j) (f : ℕ)
    (hf : 0<f) (hf1 : f≠1) (hs : Squarefree f) (ho : Odd f)
    (hb : Real.log (N:ℝ) ≤ (logRight (sourceIndex i):ℝ)) (C : VariableConfig) :
    bareFee N i j false Q f ≤ min (pairFee N i j Q hQ f C) (squareFee N i j Q hQ f C) :=
  le_min (bareFee_le_pairFee N hN i j Q hQ f hf hf1 hs ho hb C)
    (bareFee_le_squareFee N hN i j Q hQ f hf hf1 hs ho hb C)

end
end Section4Integration.Run5NextMeanIntegral
