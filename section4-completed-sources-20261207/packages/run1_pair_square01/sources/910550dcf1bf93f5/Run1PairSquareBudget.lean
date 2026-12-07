import Section4Integration.Run1Pair1Total
import Section4Integration.Run1Pair2Total
import Section4Integration.Run1Pair3Total
import Section4Integration.Run1Pair4Total
import Section4Integration.Run1Q0SquareBudget

/-! Exact normalized budgets, conditional only on the four stated actual
shifted-envelope bounds. The imported group-zero theorem retains both
prime-67 exceptional fees. This file is not an unconditional cell certificate. -/
namespace Section4Integration.Run1PairSquareBudget
open Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1CharacterPrefactors
open Section4Integration.Run1MeanEulerNormalization
open Section4Integration.Run1MeanLedger
open Section4Integration.Run1GroupedCharacters
open Section4Integration.Run1QRestSquareRows (AveragedBounds)
open FirstCellSignedCumulativeCertificate FirstCellVariableIntegral
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- These four hypotheses are real integral bounds, not numerical certificates. -/
structure RestBounds (C : VariableConfig) : Prop where
  one : AveragedBounds 1 C Run1Pair1Rows.aOffset Run1Pair1Rows.aSlope Run1Pair1Rows.bUpper
  two : AveragedBounds 2 C Run1Pair2Rows.aOffset Run1Pair2Rows.aSlope Run1Pair2Rows.bUpper
  three : AveragedBounds 3 C Run1Pair3Rows.aOffset Run1Pair3Rows.aSlope Run1Pair3Rows.bUpper
  four : AveragedBounds 4 C Run1Pair4Rows.aOffset Run1Pair4Rows.aSlope Run1Pair4Rows.bUpper

def ledgerCap : Fin 4 → ℚ := ![44917, 52555, 46940, 45066]
def normalizedCap (j : Fin 4) : ℚ := (177920392 / 10^16) * ledgerCap j

theorem actual_rest_mean_integral_le (N : ℕ) (C : VariableConfig)
    (hb : RestBounds C) (j : Fin 4) :
    meanLedgerIntegral N 0 j.succ C ≤ (ledgerCap j : ℝ) := by
  fin_cases j
  · exact Run1Pair1Rows.actual_meanLedgerIntegral_one_1_le N C hb.one
  · exact Run1Pair2Rows.actual_meanLedgerIntegral_one_2_le N C hb.two
  · exact Run1Pair3Rows.actual_meanLedgerIntegral_one_3_le N C hb.three
  · exact Run1Pair4Rows.actual_meanLedgerIntegral_one_4_le N C hb.four

theorem normalized_rest_group_one_le {N : ℕ} (C : VariableConfig)
    (hb : RestBounds C) (hc : InCell (cell (sourceIndex (0 : Fin 2))) N)
    (j : Fin 4) :
    Real.log (N : ℝ) * ‖groupNonprincipal N (sourceIndex (0 : Fin 2)) j.succ‖ /
      sourceMass N (sourceIndex (0 : Fin 2)) ≤ (normalizedCap j : ℝ) := by
  have hn : 0 ≤ meanLedgerIntegral N 0 j.succ C := by
    unfold meanLedgerIntegral
    exact Finset.sum_nonneg (fun f _ => Run1MeanLedger.combinedFee_nonneg N 0 j.succ f C)
  apply (normalized_group_le 0 j.succ hc C).trans
  apply (mul_le_mul_of_nonneg_right (character_prefactor_le 0 hc) hn).trans
  calc
    ((prefactorNumerator 0 : ℝ) / 10^16) * meanLedgerIntegral N 0 j.succ C ≤
        ((prefactorNumerator 0 : ℝ) / 10^16) * (ledgerCap j : ℝ) :=
      mul_le_mul_of_nonneg_left (actual_rest_mean_integral_le N C hb j)
        (by norm_num [prefactorNumerator])
    _ = (normalizedCap j : ℝ) := by
      norm_num [normalizedCap, prefactorNumerator]

/-- All five true integrals, with no omitted exceptional group-zero terms. -/
theorem actual_five_mean_integrals_le (N : ℕ) (hb : RestBounds config) :
    (∑ j : Fin 5, meanLedgerIntegral N 0 j config) ≤ (235783 : ℝ) := by
  have h0 := Run1Q0SquareRows.actual_meanLedgerIntegral_one_zero_le N
  have h1 := actual_rest_mean_integral_le N config hb 0
  have h2 := actual_rest_mean_integral_le N config hb 1
  have h3 := actual_rest_mean_integral_le N config hb 2
  have h4 := actual_rest_mean_integral_le N config hb 3
  norm_num [ledgerCap, Fin.succ] at h1 h2 h3 h4
  norm_num [Fin.sum_univ_succ, Fin.succ]
  linarith

/-- Conditional five-group normalized character bound; not a principal bound. -/
theorem normalized_character_one_le {N : ℕ}
    (hb : RestBounds config) (hc : InCell (cell (sourceIndex (0 : Fin 2))) N) :
    (Real.log (N : ℝ) / sourceMass N (sourceIndex (0 : Fin 2))) *
      (∑ j : Fin 5, ‖groupNonprincipal N (sourceIndex (0 : Fin 2)) j‖) ≤
      ((177920392 : ℝ) / 10^16) * 235783 := by
  have hn : 0 ≤ ∑ j : Fin 5, meanLedgerIntegral N 0 j config := by
    apply Finset.sum_nonneg
    intro j _
    unfold meanLedgerIntegral
    exact Finset.sum_nonneg (fun f _ => Run1MeanLedger.combinedFee_nonneg N 0 j f config)
  apply (normalized_character_sum_le 0 hc config).trans
  apply (mul_le_mul_of_nonneg_right (character_prefactor_le 0 hc) hn).trans
  have h := mul_le_mul_of_nonneg_left (actual_five_mean_integrals_le N hb)
    (by norm_num : (0:ℝ) ≤ (177920392:ℝ)/10^16)
  simpa [prefactorNumerator] using h

end
end Section4Integration.Run1PairSquareBudget
