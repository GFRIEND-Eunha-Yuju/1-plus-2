import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B00

/-! Signed segment [10,20); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B01
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1172827433884827670397/10000000000000000000000:ℚ),(1195965048893384943433/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 10 10 (⟨(110605415889415933121/2000000000000000000000:ℚ),(142332038890351134483/2500000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 20 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 10 10 (sumData (slopeTerm 0) 10) := sumData_add _ 10 10
    _ = segmentData (slopeTerm 0) 10 10 G0B00.slopeValue := by rw [G0B00.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-1329499814014649786393/5000000000000000000000:ℚ),(-1293774481894888019857/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 10 10 (⟨(-113673819094961801473/1000000000000000000000:ℚ),(-217526181189353686089/2000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 20 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 10 10 (sumData (offsetTerm 0) 10) := sumData_add _ 10 10
    _ = segmentData (offsetTerm 0) 10 10 G0B00.offsetValue := by rw [G0B00.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B01
