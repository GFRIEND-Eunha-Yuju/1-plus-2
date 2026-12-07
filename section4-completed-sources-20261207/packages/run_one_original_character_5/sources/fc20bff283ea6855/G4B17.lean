import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B16

/-! Signed segment [170,180); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B17
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(808350127726099418043/2500000000000000000000:ℚ),(781574243483393164911/2000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 170 10 (⟨(642994506202507656793/2000000000000000000000:ℚ),(3888603523872538912987/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 180 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 170 10 (sumData (slopeTerm 4) 170) := sumData_add _ 170 10
    _ = segmentData (slopeTerm 4) 170 10 G4B16.slopeValue := by rw [G4B16.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(7062362978232513737329/10000000000000000000000:ℚ),(2182414801727497118423/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 170 10 (⟨(27732179610666373849/40000000000000000000:ℚ),(8594448449795531488349/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 180 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 170 10 (sumData (offsetTerm 4) 170) := sumData_add _ 170 10
    _ = segmentData (offsetTerm 4) 170 10 G4B16.offsetValue := by rw [G4B16.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B17
