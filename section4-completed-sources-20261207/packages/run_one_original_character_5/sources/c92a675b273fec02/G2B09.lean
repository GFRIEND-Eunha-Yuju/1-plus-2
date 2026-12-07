import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B08

/-! Signed segment [90,100); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B09
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1639368781327524183993/5000000000000000000000:ℚ),(1703689970353292153681/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 90 10 (⟨(3076833835535158680367/10000000000000000000000:ℚ),(1600954153580011737667/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 100 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 90 10 (sumData (slopeTerm 2) 90) := sumData_add _ 90 10
    _ = segmentData (slopeTerm 2) 90 10 G2B08.slopeValue := by rw [G2B08.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(1362226397814997550241/10000000000000000000000:ℚ),(1779188984161637062257/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 90 10 (⟨(174997527195496184131/2500000000000000000000:ℚ),(221049990879689897683/2000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 100 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 90 10 (sumData (offsetTerm 2) 90) := sumData_add _ 90 10
    _ = segmentData (offsetTerm 2) 90 10 G2B08.offsetValue := by rw [G2B08.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B09
