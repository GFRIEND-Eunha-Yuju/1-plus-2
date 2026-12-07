import Section4Integration.Run5NextRowChunks.G4B00
import Section4Integration.Run5NextRowChunks.G4B01
import Section4Integration.Run5NextRowChunks.G4B02
import Section4Integration.Run5NextRowChunks.G4B03
import Section4Integration.Run5NextRowChunks.G4B04
import Section4Integration.Run5NextRowChunks.G4B05
import Section4Integration.Run5NextRowChunks.G4B06
import Section4Integration.Run5NextRowChunks.G4B07
import Section4Integration.Run5NextRowChunks.G4B08
import Section4Integration.Run5NextCumulativeCerts.G4

/-! Actual conductor-row total for original paper cell 5; all finite
certificates are supplied by the imported exact row blocks. -/
namespace Section4Integration.Run5NextGroupTotals.G4
open Run5NextCharacterRows Run5NextRowData Run5NextConductorLiterals.Normalized
open Run5NextMeanLedger
open FirstCellSignedCumulativeCertificate (config)
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def witnesses : List Witness := Run5NextRowChunks.G4B00.witnesses ++ Run5NextRowChunks.G4B01.witnesses ++ Run5NextRowChunks.G4B02.witnesses ++ Run5NextRowChunks.G4B03.witnesses ++ Run5NextRowChunks.G4B04.witnesses ++ Run5NextRowChunks.G4B05.witnesses ++ Run5NextRowChunks.G4B06.witnesses ++ Run5NextRowChunks.G4B07.witnesses ++ Run5NextRowChunks.G4B08.witnesses

theorem checked : List.Forall₂ (RowCertificate 4) (rows 4) witnesses := by
  rw [rows_eq_chunks]
  exact (append_checked 4 (append_checked 4 (append_checked 4 (append_checked 4 (append_checked 4 (append_checked 4 (append_checked 4 (append_checked 4 Run5NextRowChunks.G4B00.checked Run5NextRowChunks.G4B01.checked) Run5NextRowChunks.G4B02.checked) Run5NextRowChunks.G4B03.checked) Run5NextRowChunks.G4B04.checked) Run5NextRowChunks.G4B05.checked) Run5NextRowChunks.G4B06.checked) Run5NextRowChunks.G4B07.checked) Run5NextRowChunks.G4B08.checked)

theorem cap_sum : (witnesses.map (fun c => rootValue c.cap)).sum =
    (84919182079/10^6:ℚ) := by
  simp only [witnesses,List.map_append,List.sum_append,Run5NextRowChunks.G4B00.cap_sum,Run5NextRowChunks.G4B01.cap_sum,Run5NextRowChunks.G4B02.cap_sum,Run5NextRowChunks.G4B03.cap_sum,Run5NextRowChunks.G4B04.cap_sum,Run5NextRowChunks.G4B05.cap_sum,Run5NextRowChunks.G4B06.cap_sum,Run5NextRowChunks.G4B07.cap_sum,Run5NextRowChunks.G4B08.cap_sum]
  norm_num

theorem integral_le (N : ℕ) (i : Fin 1) :
    meanLedgerIntegral N i 4 config ≤ (84919182079:ℝ)/10^6 := by
  have h := checked_rows_le N i 4 Run5NextCumulativeCerts.G4.certificate
    (rows 4) witnesses checked (fun _ hr => hr)
  rw [cap_sum] at h
  exact (actual_integral_le_rows N i 4).trans (by convert h using 1 <;> norm_num)

end
end Section4Integration.Run5NextGroupTotals.G4
