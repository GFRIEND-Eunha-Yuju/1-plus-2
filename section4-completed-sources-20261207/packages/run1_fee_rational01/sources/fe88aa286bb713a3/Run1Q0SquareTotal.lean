import Section4Integration.Run1Q0SquareRows00
import Section4Integration.Run1Q0SquareRows01
import Section4Integration.Run1Q0SquareRows02
import Section4Integration.Run1Q0SquareRows03
import Section4Integration.Run1Q0SquareRows04
import Section4Integration.Run1Q0SquareRows05
import Section4Integration.Run1Q0SquareRows06
import Section4Integration.Run1Q0SquareRows07
import Section4Integration.Run1Q0SquareRows08
import Section4Integration.Run1Q0SquareRows09
import Section4Integration.Run1Q0SquareRows10
namespace Section4Integration.Run1Q0SquareRows
open Section4Integration.Run1ConductorLiterals.Normalized
open Section4Integration.Run1MeanLedger FirstCellSignedCumulativeCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def allRows : List (List ℕ × ℤ) := rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10
def allCertificates : List (ℕ × ℕ × ℕ) := certificates00 ++ certificates01 ++ certificates02 ++ certificates03 ++ certificates04 ++ certificates05 ++ certificates06 ++ certificates07 ++ certificates08 ++ certificates09 ++ certificates10
theorem allRows_eq_actual : allRows = rows 0 := by decide +kernel

theorem append_checked {xs ys : List (List ℕ × ℤ)}
    {cs ds : List (ℕ × ℕ × ℕ)}
    (h : List.Forall₂ RowCertificate xs cs)
    (k : List.Forall₂ RowCertificate ys ds) :
    List.Forall₂ RowCertificate (xs ++ ys) (cs ++ ds) := by
  induction h with
  | nil => exact k
  | cons hr ht ih => exact List.Forall₂.cons hr ih

theorem all_checked : List.Forall₂ RowCertificate allRows allCertificates := by
  have h := append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (checked00) checked01) checked02) checked03) checked04) checked05) checked06) checked07) checked08) checked09) checked10
  simpa only [allRows, allCertificates, List.append_assoc] using h

theorem total_cap : (allCertificates.map (fun c => rootValue c.2.2)).sum ≤ (46305:ℚ) := by
  simp only [allCertificates, List.map_append, List.sum_append, cap00, cap01, cap02, cap03, cap04, cap05, cap06, cap07, cap08, cap09, cap10]
  norm_num

/-- A numerical bound on the actual first Run1 nontrivial group, including the
prime-67 exceptional LCM correction. It is not the full five-group budget. -/
theorem actual_meanLedgerIntegral_one_zero_le (N : ℕ) :
    meanLedgerIntegral N 0 0 config ≤ (46305:ℝ) := by
  have h := checked_rows_le N allRows allCertificates all_checked
    (fun r hr => by simpa only [allRows_eq_actual] using hr)
  rw [allRows_eq_actual] at h
  exact (actual_integral_le_rows N).trans (h.trans (by exact_mod_cast total_cap))
end Section4Integration.Run1Q0SquareRows
