import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B01

/-! Signed segment [20,30); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B02
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(206170340028483256107/1250000000000000000000:ℚ),(871623267859902601207/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 20 10 (⟨(118825678897868345237/1250000000000000000000:ℚ),(516445588916508179749/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 30 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 20 10 (sumData (slopeTerm 2) 20) := sumData_add _ 20 10
    _ = segmentData (slopeTerm 2) 20 10 G2B01.slopeValue := by rw [G2B01.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-388524253398347029683/1250000000000000000000:ℚ),(-702126714263776226401/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 20 10 (⟨(-1234791526687455221891/5000000000000000000000:ℚ),(-272525687517124325573/1250000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 30 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 20 10 (sumData (offsetTerm 2) 20) := sumData_add _ 20 10
    _ = segmentData (offsetTerm 2) 20 10 G2B01.offsetValue := by rw [G2B01.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B02
