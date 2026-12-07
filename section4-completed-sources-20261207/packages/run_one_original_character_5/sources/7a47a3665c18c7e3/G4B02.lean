import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B01

/-! Signed segment [20,30); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B02
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(622723537064823843917/10000000000000000000000:ℚ),(1119250524863725997583/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 20 10 (⟨(50875983988874468699/2000000000000000000000:ℚ),(18703350952423726047/400000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 30 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 20 10 (sumData (slopeTerm 4) 20) := sumData_add _ 20 10
    _ = segmentData (slopeTerm 4) 20 10 G4B01.slopeValue := by rw [G4B01.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-213299211340145392639/1250000000000000000000:ℚ),(-185573129555828200721/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 20 10 (⟨(-1208247402119698466691/10000000000000000000000:ℚ),(-465576463053910758077/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 30 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 20 10 (sumData (offsetTerm 4) 20) := sumData_add _ 20 10
    _ = segmentData (offsetTerm 4) 20 10 G4B01.offsetValue := by rw [G4B01.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B02
