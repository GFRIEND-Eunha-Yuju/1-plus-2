import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B02

/-! Signed segment [30,40); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B03
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1459913075420619511107/10000000000000000000000:ℚ),(857841921332142774979/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 30 10 (⟨(249868898770305237787/2000000000000000000000:ℚ),(1493152579396623374283/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 40 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 30 10 (sumData (slopeTerm 3) 30) := sumData_add _ 30 10
    _ = segmentData (slopeTerm 3) 30 10 G3B02.slopeValue := by rw [G3B02.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(1808642711120543097/80000000000000000000:ℚ),(539007163328846013961/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 30 10 (⟨(-2524630882822908166951/10000000000000000000000:ℚ),(-216563910273947291931/1250000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 40 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 30 10 (sumData (offsetTerm 3) 30) := sumData_add _ 30 10
    _ = segmentData (offsetTerm 3) 30 10 G3B02.offsetValue := by rw [G3B02.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B03
