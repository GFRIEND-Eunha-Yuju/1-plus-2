import Section4Integration.Run1Pair1Rows00
import Section4Integration.Run1Pair1Rows01
import Section4Integration.Run1Pair1Rows02
import Section4Integration.Run1Pair1Rows03
import Section4Integration.Run1Pair1Rows04
import Section4Integration.Run1Pair1Rows05
import Section4Integration.Run1Pair1Rows06
import Section4Integration.Run1Pair1Rows07
import Section4Integration.Run1Pair1Rows08
import Section4Integration.Run1Pair1Rows09
import Section4Integration.Run1Pair1Rows10
namespace Section4Integration.Run1Pair1Rows
open Section4Integration.Run1ConductorLiterals
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1QRestSquareRows (AveragedBounds rootValue actualRow actual_integral_le_rows)
open Section4Integration.Run1PairSquareRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open Section4Integration.Run1MeanLedger FirstCellVariableIntegral
def allRows : List (List ℕ × ℤ) := rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10
def allCertificates : List (ℕ × ℕ × ℕ) := certificates00 ++ certificates01 ++ certificates02 ++ certificates03 ++ certificates04 ++ certificates05 ++ certificates06 ++ certificates07 ++ certificates08 ++ certificates09 ++ certificates10
theorem allRows_eq_actual : allRows = rows 1 := by decide +kernel

theorem append_checked {xs ys : List (List ℕ × ℤ)} {cs ds : List (ℕ × ℕ × ℕ)}
    (h : List.Forall₂ (RowCertificate 1 aOffset aSlope bUpper) xs cs)
    (k : List.Forall₂ (RowCertificate 1 aOffset aSlope bUpper) ys ds) :
    List.Forall₂ (RowCertificate 1 aOffset aSlope bUpper) (xs ++ ys) (cs ++ ds) := by
  induction h with
  | nil => exact k
  | cons hr ht ih => exact List.Forall₂.cons hr ih

theorem all_checked : List.Forall₂ (RowCertificate 1 aOffset aSlope bUpper) allRows allCertificates := by
  have h := append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (checked00) checked01) checked02) checked03) checked04) checked05) checked06) checked07) checked08) checked09) checked10
  simpa only [allRows, allCertificates, List.append_assoc] using h
theorem total_cap : (allCertificates.map (fun c => rootValue c.2.2)).sum ≤ (44917:ℚ) := by
  simp only [allCertificates, List.map_append, List.sum_append, cap00, cap01, cap02, cap03, cap04, cap05, cap06, cap07, cap08, cap09, cap10]
  norm_num
/-- CONDITIONAL: the actual envelope bound must still be proved. -/
theorem actual_meanLedgerIntegral_one_1_le (N : ℕ) (C : VariableConfig)
    (hb : AveragedBounds 1 C aOffset aSlope bUpper) :
    meanLedgerIntegral N 0 1 C ≤ (44917:ℝ) := by
  have h := checked_rows_le N 1 C aOffset aSlope bUpper hb allRows allCertificates all_checked
    (fun r hr => by simpa only [allRows_eq_actual] using hr)
  rw [allRows_eq_actual] at h
  exact (actual_integral_le_rows N 1 (by decide) C).trans (h.trans (by exact_mod_cast total_cap))
end Section4Integration.Run1Pair1Rows
