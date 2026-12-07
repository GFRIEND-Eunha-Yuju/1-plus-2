import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B14

/-! Signed segment [150,160); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B15
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3810410285536989030533/10000000000000000000000:ℚ),(64397148334162704593/156250000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 150 10 (⟨(940588768829777300293/2500000000000000000000:ℚ),(4071383506285641580429/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 160 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 150 10 (sumData (slopeTerm 3) 150) := sumData_add _ 150 10
    _ = segmentData (slopeTerm 3) 150 10 G3B14.slopeValue := by rw [G3B14.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(6048269106475040477479/10000000000000000000000:ℚ),(3550435862056341944549/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 150 10 (⟨(5756959896585931590859/10000000000000000000000:ℚ),(1359513444399458918611/2000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 160 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 150 10 (sumData (offsetTerm 3) 150) := sumData_add _ 150 10
    _ = segmentData (offsetTerm 3) 150 10 G3B14.offsetValue := by rw [G3B14.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B15
