import PrincipalCell2Contract
import Section4Integration.Run1SourceNormalization
import Section4Integration.Run2CharacterTotal
import Section4Integration.ThirdCellOrdinarySource

/-!
Conditional final consumer for original source index 2, on [173/4, 347/8].
The ordinary, character and endpoint fields are already proved. The exact
PrincipalCell2Contract principal inequality remains an explicit hypothesis.
This module adds zero completed cells until that separate producer is proved.
No source cutoff, budget or mathematical object is replaced.
-/
namespace Section4Integration.Run2PrincipalConclusion
open Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1MeanEulerNormalization
open Section4Integration.ThirdCellOrdinarySource
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Literal source-cell identity, including all six printed fields. -/
theorem cell_two_eq_thirdCell : cell (2 : Fin 16) = thirdCell := by
  decide +kernel

theorem original_interval (N : ℕ) :
    InCell (cell 2) N ↔ 173 / 4 ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ 347 / 8 := by
  rw [cell_two_eq_thirdCell]
  exact thirdCell_contains_iff N

/-- The ordinary field, with no extra analytic assumption. -/
theorem actual_ordinary_lower (N : ℕ) (he : Even N) (hc : InCell (cell 2) N) :
    ((cell 2).ordinary : ℝ) / valueScale ≤
      ordinaryPrimeSum (quadraticCell (cell 2)) N (paperZ (cell 2)) (paperY (cell 2)) /
        normalizingMass (quadraticCell (cell 2)) N (paperZ (cell 2)) := by
  rw [cell_two_eq_thirdCell] at hc ⊢
  exact thirdCell_source_ordinary_lower N he hc

/-- The printed principal allowance is exactly the producer contract. -/
theorem principal_budget_exact :
    ((cell 2).principal : ℝ) / valueScale =
      (PrincipalCell2Contract.originalBudget : ℝ) := by
  rw [PrincipalCell2Contract.original_cell_fields]
  norm_num [PrincipalCell2Contract.originalBudget, valueScale]

/-- The actual source triple sum; only the exact principal premise is open. -/
theorem actual_normalized_triples_upper_of_principal {N : ℕ}
    (hc : InCell (cell 2) N)
    (hp : PrincipalCell2Contract.normalizedPrincipal N ≤
      (PrincipalCell2Contract.originalBudget : ℝ)) :
    positiveTripleSum (quadraticCell (cell 2)) N (paperZ (cell 2)) (paperY (cell 2)) /
        normalizingMass (quadraticCell (cell 2)) N (paperZ (cell 2)) ≤
      ((cell 2).principal : ℝ) / valueScale +
      ((cell 2).character : ℝ) / valueScale +
      ((cell 2).endpoint : ℝ) / valueScale := by
  have hs := Run1SourceNormalization.actual_normalized_le_endpoint_principal_characters 2 hc
  have hc' := Run2CharacterTotal.normalizedCharacters_le_printed hc
  have hp' :
      (Real.log (N : ℝ) / sourceMass N 2) *
        (∑ j : Fin 5, Run1GroupedCharacters.groupPrincipal N 2 j) ≤
      ((cell 2).principal : ℝ) / valueScale := by
    rw [principal_budget_exact]
    exact hp
  have hchar : (7968326 : ℝ) / 10^9 = ((cell 2).character : ℝ) / valueScale := by
    rw [PrincipalCell2Contract.original_cell_fields]
    norm_num [valueScale]
  rw [hchar] at hc'
  change _ / sourceMass N 2 ≤ _
  linarith

/-- Exact positive margin, including the unmodified endpoint charge. -/
theorem printed_gap :
    ((cell 2).ordinary : ℝ) / valueScale -
      (((cell 2).principal : ℝ) / valueScale +
       ((cell 2).character : ℝ) / valueScale +
       ((cell 2).endpoint : ℝ) / valueScale) = (8843916 / 1000000000 : ℝ) := by
  rw [cell_two_eq_thirdCell]
  norm_num [thirdCell, valueScale]

/-- The principal premise is not a supplied numerical certificate. -/
theorem desired_normalized_lower_of_principal {N : ℕ}
    (he : Even N) (hc : InCell (cell 2) N)
    (hp : PrincipalCell2Contract.normalizedPrincipal N ≤ (PrincipalCell2Contract.originalBudget : ℝ)) :
    (8843916 / 1000000000 : ℝ) ≤
      desiredWeight (quadraticCell (cell 2)) N /
        normalizingMass (quadraticCell (cell 2)) N (paperZ (cell 2)) := by
  have hN : 0 < N := original_cell_pos 2 hc
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNupper : (N : ℝ) ≤ Real.exp (cellUpper (cell 2)) := by
    calc
      (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNR).symm
      _ ≤ Real.exp (cellUpper (cell 2)) := Real.exp_le_exp.mpr (log_le_cellUpper hc)
  have hscale := normalizingMass_pos (quadraticCell (cell 2)) hN (paperZ (cell 2))
  have hcomparison := ordinary_sub_triples_le_desired (quadraticCell (cell 2)) N
    (paperZ_ge_one (cell 2) (source_cell 2)) (paperZ_lt_paperY (cell 2) (source_cell 2))
    hNupper (paper_cutoff (cell 2) (source_cell 2))
  have hnormalized := div_le_div_of_nonneg_right hcomparison hscale.le
  rw [sub_div] at hnormalized
  have ho := actual_ordinary_lower N he hc
  have ht := actual_normalized_triples_upper_of_principal hc hp
  have hg := printed_gap
  linarith

/-- Conditional on a separately checked principal producer. -/
theorem has_representation_of_principal {N : ℕ}
    (he : Even N) (hc : InCell (cell 2) N)
    (hp : PrincipalCell2Contract.normalizedPrincipal N ≤ (PrincipalCell2Contract.originalBudget : ℝ)) : HasRepresentation N := by
  have hscale := normalizingMass_pos (quadraticCell (cell 2))
    (original_cell_pos 2 hc) (paperZ (cell 2))
  have hpositive : 0 < desiredWeight (quadraticCell (cell 2)) N /
      normalizingMass (quadraticCell (cell 2)) N (paperZ (cell 2)) :=
    lt_of_lt_of_le (by norm_num) (desired_normalized_lower_of_principal he hc hp)
  exact representation_of_desiredWeight_pos (quadraticCell (cell 2)) N
    (pos_of_normalized_pos hscale hpositive)

/-- The source additive statement at its exact third interval; the principal
inequality is still a hypothesis, not a proved instance. -/
theorem additive_of_principal {N : ℕ} (he : Even N)
    (hlo : 173 / 4 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 347 / 8)
    (hp : PrincipalCell2Contract.normalizedPrincipal N ≤ (PrincipalCell2Contract.originalBudget : ℝ)) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ N = p + q * r :=
  representation_additive (has_representation_of_principal he
    ((original_interval N).mpr ⟨hlo, hhi⟩) hp)

end
end Section4Integration.Run2PrincipalConclusion
