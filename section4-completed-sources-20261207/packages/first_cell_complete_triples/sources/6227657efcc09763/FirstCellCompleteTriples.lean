import Section4Integration.FirstCellPrincipalWindowReduction
import TripleBroadBatchCell00Fixed435
import TripleBroadBatchCell01Fixed435
import TripleBroadBatchCell02Fixed435
import TripleBroadBatchCell03Fixed435
import TripleBroadBatchCell04Fixed435
import TripleBroadBatchCell05Fixed435
import TripleBroadBatchCell06Fixed435
import TripleBroadBatchCell07Fixed435
import TripleBroadBatchCell08Fixed435
import TripleBroadBatchCell09Fixed435
import TripleBroadBatchCell10Fixed435
import TripleBroadBatchCell11Fixed435
import TripleBroadBatchCell12Fixed435
import TripleBroadBatchCell13Fixed435
import TripleBroadBatchCell14Fixed435
import TripleBroadBatchCell15Fixed435


/-! Exact finite accounting for the proposed first-cell principal table.
This proves only that these numbers fit the ORIGINAL printed P+C budget.
It does not bound sharpPrincipal and does not certify any source cell. -/
namespace Section4Integration.FirstCellPrincipalBudgetTable
open FirstCellCharacterCover
noncomputable section
set_option autoImplicit false
set_option Elab.async false

def principalNumerator : Fin 16 → ℕ :=
  ![170248738637, 170522677469, 170796247956, 171069882995, 171343584336, 171617983142, 171892029504, 172166139691, 172440315449, 172715207651, 172989733598, 173264322704, 173538976632, 173813696063, 174088479917, 174362520132]

def principalCertificate (d : Fin 16) : ℚ := (principalNumerator d : ℚ) / 10^12

theorem fits_original_budget (d : Fin 16) :
    principalCertificate d ≤ principalAllowance d := by
  fin_cases d <;>
    norm_num [principalCertificate, principalNumerator,
      principalAllowance, characterUpper, characterNumerator]

end
end Section4Integration.FirstCellPrincipalBudgetTable


/-! This integration requires every real principal leaf and the exact frozen
character cover.  Source generation or a DEV compile is not formal acceptance. -/
namespace Section4Integration.FirstCellCompleteTriples
open Section4 Section4.Strategy RosserProductionFirstCell
open FirstCellPrime67Sharp FirstCellPrincipalWindowReduction
noncomputable section
set_option autoImplicit false
set_option Elab.async false

/-- Actual principal estimates on every original closed window. -/
theorem principal_table_bound (d : Fin 16) {N : ℕ} (hN : 0 < N)
    (hl : TripleSubcells435.cellLeft d.val ≤ Real.log (N : ℝ))
    (hu : Real.log (N : ℝ) ≤ TripleSubcells435.cellRight d.val) :
    sharpPrincipal N ≤ (FirstCellPrincipalBudgetTable.principalCertificate d : ℝ) := by
  fin_cases d
  · convert TripleBroadBatchCell00Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell00Fixed435.principalUpper]
  · convert TripleBroadBatchCell01Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell01Fixed435.principalUpper]
  · convert TripleBroadBatchCell02Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell02Fixed435.principalUpper]
  · convert TripleBroadBatchCell03Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell03Fixed435.principalUpper]
  · convert TripleBroadBatchCell04Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell04Fixed435.principalUpper]
  · convert TripleBroadBatchCell05Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell05Fixed435.principalUpper]
  · convert TripleBroadBatchCell06Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell06Fixed435.principalUpper]
  · convert TripleBroadBatchCell07Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell07Fixed435.principalUpper]
  · convert TripleBroadBatchCell08Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell08Fixed435.principalUpper]
  · convert TripleBroadBatchCell09Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell09Fixed435.principalUpper]
  · convert TripleBroadBatchCell10Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell10Fixed435.principalUpper]
  · convert TripleBroadBatchCell11Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell11Fixed435.principalUpper]
  · convert TripleBroadBatchCell12Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell12Fixed435.principalUpper]
  · convert TripleBroadBatchCell13Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell13Fixed435.principalUpper]
  · convert TripleBroadBatchCell14Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell14Fixed435.principalUpper]
  · convert TripleBroadBatchCell15Fixed435.actual_principal_upper hN hl hu using 1 <;>
      norm_num [FirstCellPrincipalBudgetTable.principalCertificate,
        FirstCellPrincipalBudgetTable.principalNumerator, TripleBroadBatchCell15Fixed435.principalUpper]

/-- No analytic-budget premise: both the actual table bound and its allocation
are supplied by the imported principal leaves and the finite rational proof. -/
theorem principalWindows : PrincipalWindows :=
  principalWindows_of_certificates FirstCellPrincipalBudgetTable.principalCertificate
    (fun d N hN hl hu => principal_table_bound d hN hl hu)
    FirstCellPrincipalBudgetTable.fits_original_budget

theorem actual_normalized_triples_upper {N : ℕ} (hc : InCell firstCell N) :
    positiveTripleSum (quadraticCell firstCell) N (paperZ firstCell) (paperY firstCell) /
      normalizingMass (quadraticCell firstCell) N (paperZ firstCell) ≤
        (firstCell.principal : ℝ) / valueScale +
        (firstCell.character : ℝ) / valueScale + (firstCell.endpoint : ℝ) / valueScale :=
  FirstCellPrincipalWindowReduction.actual_normalized_triples_upper principalWindows hc

end
end Section4Integration.FirstCellCompleteTriples
