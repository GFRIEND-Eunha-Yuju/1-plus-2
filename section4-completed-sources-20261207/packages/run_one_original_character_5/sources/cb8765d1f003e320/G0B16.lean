import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B15

/-! Signed segment [160,170); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B16
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(4095439130365792157927/10000000000000000000000:ℚ),(4162322872118781459653/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 160 10 (⟨(4069476675506380895987/10000000000000000000000:ℚ),(827143406724139806131/2000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 170 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 160 10 (sumData (slopeTerm 0) 160) := sumData_add _ 160 10
    _ = segmentData (slopeTerm 0) 160 10 G0B15.slopeValue := by rw [G0B15.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(1118343899322343363639/2500000000000000000000:ℚ),(4693687567312737757889/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 160 10 (⟨(2151764668540733886399/5000000000000000000000:ℚ),(451963228986226661993/1000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 170 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 160 10 (sumData (offsetTerm 0) 160) := sumData_add _ 160 10
    _ = segmentData (offsetTerm 0) 160 10 G0B15.offsetValue := by rw [G0B15.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B16
