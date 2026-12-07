import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B04

/-! Signed segment [50,60); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B05
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(2429659204950169645769/10000000000000000000000:ℚ),(2543335669037962409871/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 50 10 (⟨(2180273657965793630149/10000000000000000000000:ℚ),(143099454021896214341/625000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 60 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 50 10 (sumData (slopeTerm 2) 50) := sumData_add _ 50 10
    _ = segmentData (slopeTerm 2) 50 10 G2B04.slopeValue := by rw [G2B04.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-416612663456039420047/5000000000000000000000:ℚ),(-454977660635015333183/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 50 10 (⟨(-10537284696249614659/100000000000000000000:ℚ),(-136803801911377752207/2000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 60 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 50 10 (sumData (offsetTerm 2) 50) := sumData_add _ 50 10
    _ = segmentData (offsetTerm 2) 50 10 G2B04.offsetValue := by rw [G2B04.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B05
