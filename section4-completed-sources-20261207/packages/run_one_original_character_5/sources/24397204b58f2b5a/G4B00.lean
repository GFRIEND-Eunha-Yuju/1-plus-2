import Section4Integration.Run5NextDataSegments

/-! Signed segment [0,10); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B00
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(15454198157690435647/2000000000000000000000:ℚ),(17754281414414059683/1250000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 0 10 (⟨0,0,true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 10 = slopeValue := by
  exact slope_step

def offsetValue : Data := ⟨(-356489599251120815433/10000000000000000000000:ℚ),(-816067369061372527/100000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 0 10 (⟨0,0,true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 10 = offsetValue := by
  exact offset_step

end Section4Integration.Run5NextDataChunks.G4B00
