import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B09

/-! Signed segment [100,110); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B10
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3475997582577337977779/10000000000000000000000:ℚ),(721625631270320416819/2000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 100 10 (⟨(1639368781327524183993/5000000000000000000000:ℚ),(1703689970353292153681/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 110 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 100 10 (sumData (slopeTerm 2) 100) := sumData_add _ 100 10
    _ = segmentData (slopeTerm 2) 100 10 G2B09.slopeValue := by rw [G2B09.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(262016861998192451741/1250000000000000000000:ℚ),(2526075459336114666603/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 100 10 (⟨(1362226397814997550241/10000000000000000000000:ℚ),(1779188984161637062257/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 110 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 100 10 (sumData (offsetTerm 2) 100) := sumData_add _ 100 10
    _ = segmentData (offsetTerm 2) 100 10 G2B09.offsetValue := by rw [G2B09.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B10
