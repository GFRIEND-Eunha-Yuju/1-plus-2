import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B11

/-! Signed segment [120,130); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B12
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(970968396105662929433/2500000000000000000000:ℚ),(1990733518939182321411/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 120 10 (⟨(74152872956306604381/200000000000000000000:ℚ),(3801615641476845616149/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 130 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 120 10 (sumData (slopeTerm 1) 120) := sumData_add _ 120 10
    _ = segmentData (slopeTerm 1) 120 10 G1B11.slopeValue := by rw [G1B11.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(1661379308814564746131/5000000000000000000000:ℚ),(3693432401724288296961/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 120 10 (⟨(156084726271225300111/625000000000000000000:ℚ),(1425489635830224554721/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 130 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 120 10 (sumData (offsetTerm 1) 120) := sumData_add _ 120 10
    _ = segmentData (offsetTerm 1) 120 10 G1B11.offsetValue := by rw [G1B11.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B12
