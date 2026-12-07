import Section4Integration.Run5NextDataSegments

/-! Signed segment [0,10); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B00
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(454906423461878360383/10000000000000000000000:ℚ),(124267544498442157631/2500000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 0 10 (⟨0,0,true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 10 = slopeValue := by
  exact slope_step

def offsetValue : Data := ⟨(-66942224717075113073/625000000000000000000:ℚ),(-217778368308402064801/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 0 10 (⟨0,0,true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 10 = offsetValue := by
  exact offset_step

end Section4Integration.Run5NextDataChunks.G1B00
