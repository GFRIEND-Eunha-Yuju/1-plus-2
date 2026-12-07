import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B00

/-! Signed segment [10,20); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B01
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(50875983988874468699/2000000000000000000000:ℚ),(18703350952423726047/400000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 10 10 (⟨(15454198157690435647/2000000000000000000000:ℚ),(17754281414414059683/1250000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 20 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 10 10 (sumData (slopeTerm 4) 10) := sumData_add _ 10 10
    _ = segmentData (slopeTerm 4) 10 10 G4B00.slopeValue := by rw [G4B00.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-1208247402119698466691/10000000000000000000000:ℚ),(-465576463053910758077/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 10 10 (⟨(-356489599251120815433/10000000000000000000000:ℚ),(-816067369061372527/100000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 20 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 10 10 (sumData (offsetTerm 4) 10) := sumData_add _ 10 10
    _ = segmentData (offsetTerm 4) 10 10 G4B00.offsetValue := by rw [G4B00.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B01
