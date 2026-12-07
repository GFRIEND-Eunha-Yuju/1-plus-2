import Section4Integration.Run1GroupedSource
import Section4Integration.Run1MeanEulerNormalization
import Section4Integration.PaperEndpoint

/-! Exact normalization of the original sixteen Run1 source cells. The single
small-prime ceiling is paid from the original endpoint budget. This module
neither supplies principal/character bounds nor claims any new completed cell. -/
namespace Section4Integration.Run1SourceNormalization
open Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1MeanEulerNormalization
open Section4Integration.Run1GroupedCharacters
open Section4Integration.Run1GroupedSource
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem source_mass_pos {N : ℕ} (i : Fin 16) (hc : InCell (cell i) N) :
    0 < sourceMass N i :=
  normalizingMass_pos (quadraticCell (cell i)) (original_cell_pos i hc) (paperZ (cell i))

/-- The actual natural ceiling, not a substituted floor, fits the common
sixth-power endpoint estimate on every original Run1 cell. -/
theorem sieveLimit_le_sixth {N : ℕ} (i : Fin 16) (hc : InCell (cell i) N) :
    (sieveLimit : ℝ) ≤ Real.exp (Real.log (N : ℝ)/6) := by
  have hlog : 43 ≤ Real.log (N : ℝ) := PaperEndpoint.paper_log_lower (source_cell i) hc
  have hx : 1 ≤ Real.exp ((83 : ℝ)/16) := Real.one_le_exp (by norm_num)
  have he : 2 ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    (sieveLimit : ℝ) ≤ Real.exp ((83 : ℝ)/16) + 1 := by
      exact (Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos ((83 : ℝ)/16)))).le
    _ ≤ Real.exp ((83 : ℝ)/16) * 2 := by nlinarith
    _ ≤ Real.exp ((83 : ℝ)/16) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = Real.exp ((83 : ℝ)/16 + 1) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (Real.log (N : ℝ)/6) := Real.exp_le_exp.mpr (by linarith)

/-- The grouped source's full small-prime term is paid without altering the
paper's printed endpoint allowance. -/
theorem actual_endpoint_le {N : ℕ} (i : Fin 16) (hc : InCell (cell i) N) :
    Real.log (N : ℝ) * (sieveLimit : ℝ) / sourceMass N i ≤
      ((cell i).endpoint : ℝ) / valueScale := by
  have h := PaperEndpoint.normalized_endpoint_le (quadraticCell (cell i))
    (PaperEndpoint.paper_log_lower (source_cell i) hc)
    (paperZ_ge_one (cell i) (source_cell i))
    (PaperEndpoint.paper_z_le_sixth (source_cell i) hc)
    (sieveLimit_le_sixth i hc)
  have hep : (1 : ℝ) ≤ (cell i).endpoint := by
    exact_mod_cast (PaperEndpoint.paper_base_bounds (cell i) (source_cell i)).2.1
  apply h.trans
  change (1 : ℝ)/1000000000 ≤ ((cell i).endpoint : ℝ)/1000000000
  exact div_le_div_of_nonneg_right hep (by norm_num)

/-- Normalize the genuine grouped source and retain both actual families. -/
theorem actual_normalized_le_endpoint_principal_characters {N : ℕ}
    (i : Fin 16) (hc : InCell (cell i) N) :
    positiveTripleSum (quadraticCell (cell i)) N (paperZ (cell i)) (paperY (cell i)) /
        sourceMass N i ≤
      ((cell i).endpoint : ℝ) / valueScale +
      (Real.log (N : ℝ) / sourceMass N i) * (∑ j : Fin 5, groupPrincipal N i j) +
      (Real.log (N : ℝ) / sourceMass N i) * (∑ j : Fin 5, ‖groupNonprincipal N i j‖) := by
  have h := div_le_div_of_nonneg_right
    (actual_cell_le_principal_characters N i hc) (source_mass_pos i hc).le
  rw [source_quadratic, source_z, source_y]
  calc
    _ ≤ (Real.log (N : ℝ) * (sieveLimit : ℝ) +
        Real.log (N : ℝ) * ∑ j : Fin 5, (groupPrincipal N i j + ‖groupNonprincipal N i j‖)) /
          sourceMass N i := h
    _ = Real.log (N : ℝ) * (sieveLimit : ℝ) / sourceMass N i +
        (Real.log (N : ℝ) / sourceMass N i) * (∑ j : Fin 5, groupPrincipal N i j) +
        (Real.log (N : ℝ) / sourceMass N i) * (∑ j : Fin 5, ‖groupNonprincipal N i j‖) := by
      rw [Finset.sum_add_distrib]
      ring
    _ ≤ _ := by linarith [actual_endpoint_le i hc]

end
end Section4Integration.Run1SourceNormalization
