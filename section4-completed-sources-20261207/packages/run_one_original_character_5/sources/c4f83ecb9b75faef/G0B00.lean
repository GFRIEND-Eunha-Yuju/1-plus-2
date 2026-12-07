import Section4Integration.Run5NextDataSegments

/-! Signed segment [0,10); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B00
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(110605415889415933121/2000000000000000000000:ℚ),(142332038890351134483/2500000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 0 10 (⟨0,0,true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 10 = slopeValue := by
  exact slope_step

def offsetValue : Data := ⟨(-113673819094961801473/1000000000000000000000:ℚ),(-217526181189353686089/2000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 0 10 (⟨0,0,true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 10 = offsetValue := by
  exact offset_step

end Section4Integration.Run5NextDataChunks.G0B00
