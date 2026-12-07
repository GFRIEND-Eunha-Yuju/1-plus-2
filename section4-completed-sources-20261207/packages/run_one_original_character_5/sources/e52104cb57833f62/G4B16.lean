import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B15

/-! Signed segment [160,170); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B16
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(642994506202507656793/2000000000000000000000:ℚ),(3888603523872538912987/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 160 10 (⟨(1592387280529750297671/5000000000000000000000:ℚ),(1928514756683024799951/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 170 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 160 10 (sumData (slopeTerm 4) 160) := sumData_add _ 160 10
    _ = segmentData (slopeTerm 4) 160 10 G4B15.slopeValue := by rw [G4B15.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(27732179610666373849/40000000000000000000:ℚ),(8594448449795531488349/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 160 10 (⟨(841936240276067164993/1250000000000000000000:ℚ),(8387891413101229374429/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 170 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 160 10 (sumData (offsetTerm 4) 160) := sumData_add _ 160 10
    _ = segmentData (offsetTerm 4) 160 10 G4B15.offsetValue := by rw [G4B15.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B16
