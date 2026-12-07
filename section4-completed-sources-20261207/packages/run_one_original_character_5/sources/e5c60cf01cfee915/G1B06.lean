import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B05

/-! Signed segment [60,70); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B06
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(170803925257658873241/625000000000000000000:ℚ),(562449275451432703291/2000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 60 10 (⟨(503680820752657551219/2000000000000000000000:ℚ),(648649032526954209413/2500000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 70 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 60 10 (sumData (slopeTerm 1) 60) := sumData_add _ 60 10
    _ = segmentData (slopeTerm 1) 60 10 G1B05.slopeValue := by rw [G1B05.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-134375546942006216563/2000000000000000000000:ℚ),(-91424611983740306779/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 60 10 (⟨(-542294054255207602029/5000000000000000000000:ℚ),(-196137778063836881297/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 70 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 60 10 (sumData (offsetTerm 1) 60) := sumData_add _ 60 10
    _ = segmentData (offsetTerm 1) 60 10 G1B05.offsetValue := by rw [G1B05.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B06
