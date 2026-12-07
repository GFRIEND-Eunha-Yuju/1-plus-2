import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B12

/-! Signed segment [130,140); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B13
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3683873536230905397239/10000000000000000000000:ℚ),(3989670320627224324343/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 130 10 (⟨(1776994417014338310353/5000000000000000000000:ℚ),(3854437335793543973343/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 140 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 130 10 (sumData (slopeTerm 3) 130) := sumData_add _ 130 10
    _ = segmentData (slopeTerm 3) 130 10 G3B12.slopeValue := by rw [G3B12.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2658485224511923758409/5000000000000000000000:ℚ),(6339460249114415489311/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 130 10 (⟨(4656398711962535685731/10000000000000000000000:ℚ),(5651688029426588627569/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 140 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 130 10 (sumData (offsetTerm 3) 130) := sumData_add _ 130 10
    _ = segmentData (offsetTerm 3) 130 10 G3B12.offsetValue := by rw [G3B12.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B13
