import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B05

/-! Signed segment [60,70); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B06
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1326746942034447767351/5000000000000000000000:ℚ),(2771102552323618324521/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 60 10 (⟨(2429659204950169645769/10000000000000000000000:ℚ),(2543335669037962409871/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 70 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 60 10 (sumData (slopeTerm 2) 60) := sumData_add _ 60 10
    _ = segmentData (slopeTerm 2) 60 10 G2B05.slopeValue := by rw [G2B05.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-80494088602596787247/2000000000000000000000:ℚ),(-16655055984960065299/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 60 10 (⟨(-416612663456039420047/5000000000000000000000:ℚ),(-454977660635015333183/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 70 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 60 10 (sumData (offsetTerm 2) 60) := sumData_add _ 60 10
    _ = segmentData (offsetTerm 2) 60 10 G2B05.offsetValue := by rw [G2B05.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B06
