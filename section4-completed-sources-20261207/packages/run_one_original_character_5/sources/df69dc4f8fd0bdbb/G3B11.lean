import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B10

/-! Signed segment [110,120); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B11
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1680989825924852474321/5000000000000000000000:ℚ),(114280111840658681979/312500000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 110 10 (⟨(3157925900778603405301/10000000000000000000000:ℚ),(3448673243832680215691/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 120 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 110 10 (sumData (slopeTerm 3) 110) := sumData_add _ 110 10
    _ = segmentData (slopeTerm 3) 110 10 G3B10.slopeValue := by rw [G3B10.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(29352551717325018827/78125000000000000000:ℚ),(4726689067517424896769/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 110 10 (⟨(2910094111260650146541/10000000000000000000000:ℚ),(386207031804816678667/1000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 120 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 110 10 (sumData (offsetTerm 3) 110) := sumData_add _ 110 10
    _ = segmentData (offsetTerm 3) 110 10 G3B10.offsetValue := by rw [G3B10.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B11
