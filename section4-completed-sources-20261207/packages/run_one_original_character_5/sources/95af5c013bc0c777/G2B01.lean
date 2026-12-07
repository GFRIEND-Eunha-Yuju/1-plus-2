import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B00

/-! Signed segment [10,20); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B01
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(118825678897868345237/1250000000000000000000:ℚ),(516445588916508179749/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 10 10 (⟨(311783318502999399223/10000000000000000000000:ℚ),(4581997204164708549/125000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 20 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 10 10 (sumData (slopeTerm 2) 10) := sumData_add _ 10 10
    _ = segmentData (slopeTerm 2) 10 10 G2B00.slopeValue := by rw [G2B00.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-1234791526687455221891/5000000000000000000000:ℚ),(-272525687517124325573/1250000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 10 10 (⟨(-396897618197111171471/5000000000000000000000:ℚ),(-112260123676214719729/2000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 20 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 10 10 (sumData (offsetTerm 2) 10) := sumData_add _ 10 10
    _ = segmentData (offsetTerm 2) 10 10 G2B00.offsetValue := by rw [G2B00.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B01
