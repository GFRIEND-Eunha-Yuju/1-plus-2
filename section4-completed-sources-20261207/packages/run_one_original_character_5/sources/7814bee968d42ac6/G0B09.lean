import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B08

/-! Signed segment [90,100); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B09
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(331409532956176955773/1000000000000000000000:ℚ),(3367317013010740739677/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 90 10 (⟨(1564457734061603408061/5000000000000000000000:ℚ),(198738855432870999493/625000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 100 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 90 10 (sumData (slopeTerm 0) 90) := sumData_add _ 90 10
    _ = segmentData (slopeTerm 0) 90 10 G0B08.slopeValue := by rw [G0B08.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(866417975959575594419/10000000000000000000000:ℚ),(63791720749117500367/625000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 90 10 (⟨(259035935458058271607/10000000000000000000000:ℚ),(202845379362911366697/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 100 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 90 10 (sumData (offsetTerm 0) 90) := sumData_add _ 90 10
    _ = segmentData (offsetTerm 0) 90 10 G0B08.offsetValue := by rw [G0B08.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B09
