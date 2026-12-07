import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B06

/-! Signed segment [70,80); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B07
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(2940003096774179295289/10000000000000000000000:ℚ),(373568750116263646339/1250000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 70 10 (⟨(274057001422339037891/1000000000000000000000:ℚ),(2786631149749794166839/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 80 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 70 10 (sumData (slopeTerm 0) 70) := sumData_add _ 70 10
    _ = segmentData (slopeTerm 0) 70 10 G0B06.slopeValue := by rw [G0B06.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-265553352085357824063/10000000000000000000000:ℚ),(-62725113254689792851/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 70 10 (⟨(-752282622210443834451/10000000000000000000000:ℚ),(-309123338950060047707/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 80 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 70 10 (sumData (offsetTerm 0) 70) := sumData_add _ 70 10
    _ = segmentData (offsetTerm 0) 70 10 G0B06.offsetValue := by rw [G0B06.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B07
