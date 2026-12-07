import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B14

/-! Signed segment [150,160); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B15
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(4069476675506380895987/10000000000000000000000:ℚ),(827143406724139806131/2000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 150 10 (⟨(503375453503023203003/1250000000000000000000:ℚ),(4092191448388028197021/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 160 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 150 10 (sumData (slopeTerm 0) 150) := sumData_add _ 150 10
    _ = segmentData (slopeTerm 0) 150 10 G0B14.slopeValue := by rw [G0B14.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2151764668540733886399/5000000000000000000000:ℚ),(451963228986226661993/1000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 150 10 (⟨(4046059026421638737299/10000000000000000000000:ℚ),(4255781521150040535333/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 160 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 150 10 (sumData (offsetTerm 0) 150) := sumData_add _ 150 10
    _ = segmentData (offsetTerm 0) 150 10 G0B14.offsetValue := by rw [G0B14.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B15
