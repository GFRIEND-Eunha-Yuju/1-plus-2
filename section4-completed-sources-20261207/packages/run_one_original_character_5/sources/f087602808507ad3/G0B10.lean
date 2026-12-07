import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B09

/-! Signed segment [100,110); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B10
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3495005112184951350593/10000000000000000000000:ℚ),(3550490530415410426079/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 100 10 (⟨(331409532956176955773/1000000000000000000000:ℚ),(3367317013010740739677/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 110 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 100 10 (sumData (slopeTerm 0) 100) := sumData_add _ 100 10
    _ = segmentData (slopeTerm 0) 100 10 G0B09.slopeValue := by rw [G0B09.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(384873705257783899731/2500000000000000000000:ℚ),(85108335049611075363/500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 100 10 (⟨(866417975959575594419/10000000000000000000000:ℚ),(63791720749117500367/625000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 110 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 100 10 (sumData (offsetTerm 0) 100) := sumData_add _ 100 10
    _ = segmentData (offsetTerm 0) 100 10 G0B09.offsetValue := by rw [G0B09.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B10
