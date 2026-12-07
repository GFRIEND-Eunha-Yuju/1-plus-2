import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B10

/-! Signed segment [110,120); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B11
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(74152872956306604381/200000000000000000000:ℚ),(3801615641476845616149/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 110 10 (⟨(3520740356093792981201/10000000000000000000000:ℚ),(451488816894643188391/1250000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 120 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 110 10 (sumData (slopeTerm 1) 110) := sumData_add _ 110 10
    _ = segmentData (slopeTerm 1) 110 10 G1B10.slopeValue := by rw [G1B10.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(156084726271225300111/625000000000000000000:ℚ),(1425489635830224554721/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 110 10 (⟨(430378829726009593423/2500000000000000000000:ℚ),(1031754256644127454453/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 120 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 110 10 (sumData (offsetTerm 1) 110) := sumData_add _ 110 10
    _ = segmentData (offsetTerm 1) 110 10 G1B10.offsetValue := by rw [G1B10.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B11
