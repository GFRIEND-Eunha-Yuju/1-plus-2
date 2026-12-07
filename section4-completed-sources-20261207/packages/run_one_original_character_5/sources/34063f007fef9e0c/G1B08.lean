import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B07

/-! Signed segment [80,90); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B08
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1569200617451191071213/5000000000000000000000:ℚ),(402980547075897267733/1250000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 80 10 (⟨(1470558369343723006331/5000000000000000000000:ℚ),(1511804585897181071729/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 90 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 80 10 (sumData (slopeTerm 1) 80) := sumData_add _ 80 10
    _ = segmentData (slopeTerm 1) 80 10 G1B07.slopeValue := by rw [G1B07.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(48027419258050388523/1250000000000000000000:ℚ),(176545151753507024051/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 80 10 (⟨(-40904714406620835681/2500000000000000000000:ℚ),(150148429007890879477/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 90 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 80 10 (sumData (offsetTerm 1) 80) := sumData_add _ 80 10
    _ = segmentData (offsetTerm 1) 80 10 G1B07.offsetValue := by rw [G1B07.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B08
