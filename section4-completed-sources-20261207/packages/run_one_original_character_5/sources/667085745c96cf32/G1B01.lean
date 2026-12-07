import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B00

/-! Signed segment [10,20); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B01
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(6866823354718775053/62500000000000000000:ℚ),(1149405700612436476567/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 10 10 (⟨(454906423461878360383/10000000000000000000000:ℚ),(124267544498442157631/2500000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 20 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 10 10 (sumData (slopeTerm 1) 10) := sumData_add _ 10 10
    _ = segmentData (slopeTerm 1) 10 10 G1B00.slopeValue := by rw [G1B00.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-132884574293542888251/500000000000000000000:ℚ),(-151861582240674055469/625000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 10 10 (⟨(-66942224717075113073/625000000000000000000:ℚ),(-217778368308402064801/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 20 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 10 10 (sumData (offsetTerm 1) 10) := sumData_add _ 10 10
    _ = segmentData (offsetTerm 1) 10 10 G1B00.offsetValue := by rw [G1B00.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B01
