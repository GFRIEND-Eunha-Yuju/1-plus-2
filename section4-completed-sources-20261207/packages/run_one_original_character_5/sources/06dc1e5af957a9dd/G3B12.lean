import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B11

/-! Signed segment [120,130); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B12
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1776994417014338310353/5000000000000000000000:ℚ),(3854437335793543973343/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 120 10 (⟨(1680989825924852474321/5000000000000000000000:ℚ),(114280111840658681979/312500000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 130 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 120 10 (sumData (slopeTerm 3) 120) := sumData_add _ 120 10
    _ = segmentData (slopeTerm 3) 120 10 G3B11.slopeValue := by rw [G3B11.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(4656398711962535685731/10000000000000000000000:ℚ),(5651688029426588627569/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 120 10 (⟨(29352551717325018827/78125000000000000000:ℚ),(4726689067517424896769/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 130 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 120 10 (sumData (offsetTerm 3) 120) := sumData_add _ 120 10
    _ = segmentData (offsetTerm 3) 120 10 G3B11.offsetValue := by rw [G3B11.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B12
