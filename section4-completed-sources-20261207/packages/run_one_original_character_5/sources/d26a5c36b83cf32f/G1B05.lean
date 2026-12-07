import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B04

/-! Signed segment [50,60); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B05
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(503680820752657551219/2000000000000000000000:ℚ),(648649032526954209413/2500000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 50 10 (⟨(455882370321911778313/2000000000000000000000:ℚ),(2352066040720644236237/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 60 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 50 10 (sumData (slopeTerm 1) 50) := sumData_add _ 50 10
    _ = segmentData (slopeTerm 1) 50 10 G1B04.slopeValue := by rw [G1B04.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-542294054255207602029/5000000000000000000000:ℚ),(-196137778063836881297/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 50 10 (⟨(-1296241247074754276079/10000000000000000000000:ℚ),(-501567114425739269717/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 60 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 50 10 (sumData (offsetTerm 1) 50) := sumData_add _ 50 10
    _ = segmentData (offsetTerm 1) 50 10 G1B04.offsetValue := by rw [G1B04.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B05
