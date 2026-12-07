import Section4Integration.Run5NextRowChunks.G2B00
import Section4Integration.Run5NextRowChunks.G2B01
import Section4Integration.Run5NextRowChunks.G2B02
import Section4Integration.Run5NextRowChunks.G2B03
import Section4Integration.Run5NextRowChunks.G2B04
import Section4Integration.Run5NextRowChunks.G2B05
import Section4Integration.Run5NextRowChunks.G2B06
import Section4Integration.Run5NextRowChunks.G2B07
import Section4Integration.Run5NextRowChunks.G2B08
import Section4Integration.Run5NextCumulativeCerts.G2

/-! Actual conductor-row total for original paper cell 5; all finite
certificates are supplied by the imported exact row blocks. -/
namespace Section4Integration.Run5NextGroupTotals.G2
open Run5NextCharacterRows Run5NextRowData Run5NextConductorLiterals.Normalized
open Run5NextMeanLedger
open FirstCellSignedCumulativeCertificate (config)
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def witnesses : List Witness := Run5NextRowChunks.G2B00.witnesses ++ Run5NextRowChunks.G2B01.witnesses ++ Run5NextRowChunks.G2B02.witnesses ++ Run5NextRowChunks.G2B03.witnesses ++ Run5NextRowChunks.G2B04.witnesses ++ Run5NextRowChunks.G2B05.witnesses ++ Run5NextRowChunks.G2B06.witnesses ++ Run5NextRowChunks.G2B07.witnesses ++ Run5NextRowChunks.G2B08.witnesses

theorem checked : List.Forall₂ (RowCertificate 2) (rows 2) witnesses := by
  rw [rows_eq_chunks]
  exact (append_checked 2 (append_checked 2 (append_checked 2 (append_checked 2 (append_checked 2 (append_checked 2 (append_checked 2 (append_checked 2 Run5NextRowChunks.G2B00.checked Run5NextRowChunks.G2B01.checked) Run5NextRowChunks.G2B02.checked) Run5NextRowChunks.G2B03.checked) Run5NextRowChunks.G2B04.checked) Run5NextRowChunks.G2B05.checked) Run5NextRowChunks.G2B06.checked) Run5NextRowChunks.G2B07.checked) Run5NextRowChunks.G2B08.checked)

theorem cap_sum : (witnesses.map (fun c => rootValue c.cap)).sum =
    (79671952683/10^6:ℚ) := by
  simp only [witnesses,List.map_append,List.sum_append,Run5NextRowChunks.G2B00.cap_sum,Run5NextRowChunks.G2B01.cap_sum,Run5NextRowChunks.G2B02.cap_sum,Run5NextRowChunks.G2B03.cap_sum,Run5NextRowChunks.G2B04.cap_sum,Run5NextRowChunks.G2B05.cap_sum,Run5NextRowChunks.G2B06.cap_sum,Run5NextRowChunks.G2B07.cap_sum,Run5NextRowChunks.G2B08.cap_sum]
  norm_num

theorem integral_le (N : ℕ) (i : Fin 1) :
    meanLedgerIntegral N i 2 config ≤ (79671952683:ℝ)/10^6 := by
  have h := checked_rows_le N i 2 Run5NextCumulativeCerts.G2.certificate
    (rows 2) witnesses checked (fun _ hr => hr)
  rw [cap_sum] at h
  exact (actual_integral_le_rows N i 2).trans (by convert h using 1 <;> norm_num)

end
end Section4Integration.Run5NextGroupTotals.G2
