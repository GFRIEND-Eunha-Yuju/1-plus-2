import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B12

/-! Signed segment [130,140); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B13
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3957638618048039273659/10000000000000000000000:ℚ),(4021107482606023707707/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 130 10 (⟨(153713660429804997961/400000000000000000000:ℚ),(780693110523135545267/2000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 140 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 130 10 (sumData (slopeTerm 0) 130) := sumData_add _ 130 10
    _ = segmentData (slopeTerm 0) 130 10 G0B12.slopeValue := by rw [G0B12.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(114286855924315466627/312500000000000000000:ℚ),(1928632463872266392911/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 130 10 (⟨(3073340621078391852397/10000000000000000000000:ℚ),(407369731853301248947/1250000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 140 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 130 10 (sumData (offsetTerm 0) 130) := sumData_add _ 130 10
    _ = segmentData (offsetTerm 0) 130 10 G0B12.offsetValue := by rw [G0B12.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B13
