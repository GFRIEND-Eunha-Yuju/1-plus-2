import Section4Integration.Run5NextDataSegments

/-! Signed segment [0,10); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B00
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(84299532634014678057/5000000000000000000000:ℚ),(9171100490994463381/400000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 0 10 (⟨0,0,true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 10 = slopeValue := by
  exact slope_step

def offsetValue : Data := ⟨(-263091382779022566371/5000000000000000000000:ℚ),(-268637591640053420571/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 0 10 (⟨0,0,true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 10 = offsetValue := by
  exact offset_step

end Section4Integration.Run5NextDataChunks.G3B00
