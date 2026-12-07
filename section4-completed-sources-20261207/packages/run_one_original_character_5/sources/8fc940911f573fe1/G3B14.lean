import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B13

/-! Signed segment [140,150); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B14
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(940588768829777300293/2500000000000000000000:ℚ),(4071383506285641580429/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 140 10 (⟨(3683873536230905397239/10000000000000000000000:ℚ),(3989670320627224324343/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 150 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 140 10 (sumData (slopeTerm 3) 140) := sumData_add _ 140 10
    _ = segmentData (slopeTerm 3) 140 10 G3B13.slopeValue := by rw [G3B13.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(5756959896585931590859/10000000000000000000000:ℚ),(1359513444399458918611/2000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 140 10 (⟨(2658485224511923758409/5000000000000000000000:ℚ),(6339460249114415489311/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 150 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 140 10 (sumData (offsetTerm 3) 140) := sumData_add _ 140 10
    _ = segmentData (offsetTerm 3) 140 10 G3B13.offsetValue := by rw [G3B13.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B14
