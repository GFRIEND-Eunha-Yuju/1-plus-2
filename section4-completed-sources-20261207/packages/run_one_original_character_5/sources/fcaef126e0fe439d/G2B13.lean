import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B12

/-! Signed segment [130,140); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B13
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(497439141125211897029/1250000000000000000000:ℚ),(2061960097372536683207/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 130 10 (⟨(3854946981767981061583/10000000000000000000000:ℚ),(499373380685956921313/1250000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 140 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 130 10 (sumData (slopeTerm 2) 130) := sumData_add _ 130 10
    _ = segmentData (slopeTerm 2) 130 10 G2B12.slopeValue := by rw [G2B12.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(4400578235869239999401/10000000000000000000000:ℚ),(977608791630868122363/2000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 130 10 (⟨(117720492947388437521/312500000000000000000:ℚ),(1058077910702128519957/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 140 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 130 10 (sumData (offsetTerm 2) 130) := sumData_add _ 130 10
    _ = segmentData (offsetTerm 2) 130 10 G2B12.offsetValue := by rw [G2B12.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B13
