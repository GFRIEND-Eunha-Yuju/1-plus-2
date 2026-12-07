import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B05

/-! Signed segment [60,70); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B06
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(274057001422339037891/1000000000000000000000:ℚ),(2786631149749794166839/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 60 10 (⟨(2535166775410302626801/10000000000000000000000:ℚ),(2578676027943848100171/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 70 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 60 10 (sumData (slopeTerm 0) 60) := sumData_add _ 60 10
    _ = segmentData (slopeTerm 0) 60 10 G0B05.slopeValue := by rw [G0B05.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-752282622210443834451/10000000000000000000000:ℚ),(-309123338950060047707/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 60 10 (⟨(-1147565336295492229901/10000000000000000000000:ℚ),(-1018440619164609649081/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 70 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 60 10 (sumData (offsetTerm 0) 60) := sumData_add _ 60 10
    _ = segmentData (offsetTerm 0) 60 10 G0B05.offsetValue := by rw [G0B05.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B06
