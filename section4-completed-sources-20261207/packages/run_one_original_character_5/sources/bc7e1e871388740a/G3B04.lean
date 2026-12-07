import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B03

/-! Signed segment [40,50); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B04
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1803257372582051005427/10000000000000000000000:ℚ),(2066006950624372448897/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 40 10 (⟨(1459913075420619511107/10000000000000000000000:ℚ),(857841921332142774979/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 50 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 40 10 (sumData (slopeTerm 3) 40) := sumData_add _ 40 10
    _ = segmentData (slopeTerm 3) 40 10 G3B03.slopeValue := by rw [G3B03.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-382870595930692294899/10000000000000000000000:ℚ),(247592774100566659309/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 40 10 (⟨(1808642711120543097/80000000000000000000:ℚ),(539007163328846013961/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 50 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 40 10 (sumData (offsetTerm 3) 40) := sumData_add _ 40 10
    _ = segmentData (offsetTerm 3) 40 10 G3B03.offsetValue := by rw [G3B03.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B04
