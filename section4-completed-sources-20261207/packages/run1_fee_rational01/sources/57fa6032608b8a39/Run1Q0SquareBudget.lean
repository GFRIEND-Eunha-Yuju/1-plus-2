import Section4Integration.Run1Q0SquareTotal
import Section4Integration.Run1CharacterPrefactors

/-! The first nontrivial original Run1 cell, group 0 only. All 687 literal
rows, including both prime-67 exceptional fees, are included before applying
the original source normalization. No five-group or whole-cell claim. -/
namespace Section4Integration.Run1Q0SquareRows
open Section4 Section4.Strategy
open Section4Integration.Run1CharacterParameters
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1CharacterPrefactors
open Section4Integration.Run1MeanEulerNormalization
open Section4Integration.Run1MeanLedger
open Section4Integration.Run1GroupedCharacters
open Section4Integration.Run1RowReduction
open FirstCellSignedCumulativeCertificate
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536

/-- The actual normalized character contribution of original cell 1/group 0. -/
theorem normalized_group_one_zero_le {N : ℕ}
    (hc : InCell (cell (sourceIndex (0 : Fin 2))) N) :
    Real.log (N : ℝ) * ‖groupNonprincipal N (sourceIndex (0 : Fin 2)) 0‖ /
      sourceMass N (sourceIndex (0 : Fin 2)) ≤
        (205965093789 : ℝ) / 250000000000000 := by
  have hn : 0 ≤ meanLedgerIntegral N 0 0 config := by
    unfold meanLedgerIntegral
    exact Finset.sum_nonneg (fun f _ => Run1MeanLedger.combinedFee_nonneg N 0 0 f config)
  apply (normalized_group_le 0 0 hc config).trans
  apply (mul_le_mul_of_nonneg_right (character_prefactor_le 0 hc) hn).trans
  calc
    ((prefactorNumerator 0 : ℝ) / 10^16) * meanLedgerIntegral N 0 0 config ≤
        ((prefactorNumerator 0 : ℝ) / 10^16) * 46305 :=
      mul_le_mul_of_nonneg_left (actual_meanLedgerIntegral_one_zero_le N)
        (by norm_num [prefactorNumerator])
    _ = (205965093789 : ℝ) / 250000000000000 := by norm_num [prefactorNumerator]

end
end Section4Integration.Run1Q0SquareRows
