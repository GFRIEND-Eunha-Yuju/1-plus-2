import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B02

/-! Signed segment [30,40); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B03
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(74064883109418969759/400000000000000000000:ℚ),(977626626126490084849/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 30 10 (⟨(206170340028483256107/1250000000000000000000:ℚ),(871623267859902601207/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 40 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 30 10 (sumData (slopeTerm 2) 30) := sumData_add _ 30 10
    _ = segmentData (slopeTerm 2) 30 10 G2B02.slopeValue := by rw [G2B02.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-473366192203947065943/10000000000000000000000:ℚ),(-3123535719675518191/250000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 30 10 (⟨(-388524253398347029683/1250000000000000000000:ℚ),(-702126714263776226401/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 40 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 30 10 (sumData (offsetTerm 2) 30) := sumData_add _ 30 10
    _ = segmentData (offsetTerm 2) 30 10 G2B02.offsetValue := by rw [G2B02.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B03
