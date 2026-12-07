import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B11

/-! Signed segment [120,130); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B12
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3854946981767981061583/10000000000000000000000:ℚ),(499373380685956921313/1250000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 120 10 (⟨(3671131915824539852451/10000000000000000000000:ℚ),(951678629255190505533/2500000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 130 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 120 10 (sumData (slopeTerm 2) 120) := sumData_add _ 120 10
    _ = segmentData (slopeTerm 2) 120 10 G2B11.slopeValue := by rw [G2B11.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(117720492947388437521/312500000000000000000:ℚ),(1058077910702128519957/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 120 10 (⟨(2906142562922877924359/10000000000000000000000:ℚ),(670082528430941444861/2000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 130 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 120 10 (sumData (offsetTerm 2) 120) := sumData_add _ 120 10
    _ = segmentData (offsetTerm 2) 120 10 G2B11.offsetValue := by rw [G2B11.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B12
