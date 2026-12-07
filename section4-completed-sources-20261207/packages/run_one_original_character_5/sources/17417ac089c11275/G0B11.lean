import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B10

/-! Signed segment [110,120); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B11
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1836979369995286900089/5000000000000000000000:ℚ),(3731684420856188176689/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 110 10 (⟨(3495005112184951350593/10000000000000000000000:ℚ),(3550490530415410426079/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 120 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 110 10 (sumData (slopeTerm 0) 110) := sumData_add _ 110 10
    _ = segmentData (slopeTerm 0) 110 10 G0B10.slopeValue := by rw [G0B10.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(1141167883046551007091/5000000000000000000000:ℚ),(2454307078677101920791/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 110 10 (⟨(384873705257783899731/2500000000000000000000:ℚ),(85108335049611075363/500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 120 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 110 10 (sumData (offsetTerm 0) 110) := sumData_add _ 110 10
    _ = segmentData (offsetTerm 0) 110 10 G0B10.offsetValue := by rw [G0B10.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B11
