import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B05

/-! Signed segment [60,70); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B06
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(143618763185021074687/625000000000000000000:ℚ),(514165038971460510611/2000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 60 10 (⟨(1031952711847273107941/5000000000000000000000:ℚ),(291500564386355847189/1250000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 70 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 60 10 (sumData (slopeTerm 3) 60) := sumData_add _ 60 10
    _ = segmentData (slopeTerm 3) 60 10 G3B05.slopeValue := by rw [G3B05.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(148738700360601686333/5000000000000000000000:ℚ),(1195299929604542063463/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 60 10 (⟨(-152831086995360120513/10000000000000000000000:ℚ),(18392594390617005961/250000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 70 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 60 10 (sumData (offsetTerm 3) 60) := sumData_add _ 60 10
    _ = segmentData (offsetTerm 3) 60 10 G3B05.offsetValue := by rw [G3B05.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B06
