import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B12

/-! Signed segment [130,140); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B13
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(4003489710523488231757/10000000000000000000000:ℚ),(2052317231360579787481/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 130 10 (⟨(970968396105662929433/2500000000000000000000:ℚ),(1990733518939182321411/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 140 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 130 10 (sumData (slopeTerm 1) 130) := sumData_add _ 130 10
    _ = segmentData (slopeTerm 1) 130 10 G1B12.slopeValue := by rw [G1B12.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(3931106104740807424237/10000000000000000000000:ℚ),(2159920606139254438697/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 130 10 (⟨(1661379308814564746131/5000000000000000000000:ℚ),(3693432401724288296961/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 140 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 130 10 (sumData (offsetTerm 1) 130) := sumData_add _ 130 10
    _ = segmentData (offsetTerm 1) 130 10 G1B12.offsetValue := by rw [G1B12.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B13
