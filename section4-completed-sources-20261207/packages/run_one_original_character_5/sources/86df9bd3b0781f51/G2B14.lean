import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B13

/-! Signed segment [140,150); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B14
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(4054780984164255876949/10000000000000000000000:ℚ),(4201826767433335874997/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 140 10 (⟨(497439141125211897029/1250000000000000000000:ℚ),(2061960097372536683207/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 150 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 140 10 (sumData (slopeTerm 2) 140) := sumData_add _ 140 10
    _ = segmentData (slopeTerm 2) 140 10 G2B13.slopeValue := by rw [G2B13.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(482255087296212943341/1000000000000000000000:ℚ),(5324809994067952691683/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 140 10 (⟨(4400578235869239999401/10000000000000000000000:ℚ),(977608791630868122363/2000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 150 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 140 10 (sumData (offsetTerm 2) 140) := sumData_add _ 140 10
    _ = segmentData (offsetTerm 2) 140 10 G2B13.offsetValue := by rw [G2B13.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B14
