import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B06

/-! Signed segment [70,80); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B07
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1435440441939403069859/5000000000000000000000:ℚ),(2992319880479460706501/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 70 10 (⟨(1326746942034447767351/5000000000000000000000:ℚ),(2771102552323618324521/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 80 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 70 10 (sumData (slopeTerm 2) 70) := sumData_add _ 70 10
    _ = segmentData (slopeTerm 2) 70 10 G2B06.slopeValue := by rw [G2B06.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(16010009931361078119/1250000000000000000000:ℚ),(65405549992941177651/1250000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 70 10 (⟨(-80494088602596787247/2000000000000000000000:ℚ),(-16655055984960065299/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 80 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 70 10 (sumData (offsetTerm 2) 70) := sumData_add _ 70 10
    _ = segmentData (offsetTerm 2) 70 10 G2B06.offsetValue := by rw [G2B06.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B07
