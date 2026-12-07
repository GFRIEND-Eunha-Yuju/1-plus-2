import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B10

/-! Signed segment [110,120); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B11
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3671131915824539852451/10000000000000000000000:ℚ),(951678629255190505533/2500000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 110 10 (⟨(3475997582577337977779/10000000000000000000000:ℚ),(721625631270320416819/2000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 120 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 110 10 (sumData (slopeTerm 2) 110) := sumData_add _ 110 10
    _ = segmentData (slopeTerm 2) 110 10 G2B10.slopeValue := by rw [G2B10.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2906142562922877924359/10000000000000000000000:ℚ),(670082528430941444861/2000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 110 10 (⟨(262016861998192451741/1250000000000000000000:ℚ),(2526075459336114666603/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 120 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 110 10 (sumData (offsetTerm 2) 110) := sumData_add _ 110 10
    _ = segmentData (offsetTerm 2) 110 10 G2B10.offsetValue := by rw [G2B10.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B11
