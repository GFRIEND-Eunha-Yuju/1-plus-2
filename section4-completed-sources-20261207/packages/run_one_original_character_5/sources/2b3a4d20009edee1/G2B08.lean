import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B07

/-! Signed segment [80,90); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B08
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3076833835535158680367/10000000000000000000000:ℚ),(1600954153580011737667/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 80 10 (⟨(1435440441939403069859/5000000000000000000000:ℚ),(2992319880479460706501/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 90 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 80 10 (sumData (slopeTerm 2) 80) := sumData_add _ 80 10
    _ = segmentData (slopeTerm 2) 80 10 G2B07.slopeValue := by rw [G2B07.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(174997527195496184131/2500000000000000000000:ℚ),(221049990879689897683/2000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 80 10 (⟨(16010009931361078119/1250000000000000000000:ℚ),(65405549992941177651/1250000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 90 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 80 10 (sumData (offsetTerm 2) 80) := sumData_add _ 80 10
    _ = segmentData (offsetTerm 2) 80 10 G2B07.offsetValue := by rw [G2B07.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B08
