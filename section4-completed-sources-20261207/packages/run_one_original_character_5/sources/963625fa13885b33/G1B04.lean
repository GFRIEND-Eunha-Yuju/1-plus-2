import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B03

/-! Signed segment [40,50); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B04
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(455882370321911778313/2000000000000000000000:ℚ),(2352066040720644236237/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 40 10 (⟨(392863808912137490757/2000000000000000000000:ℚ),(2032357879890054079221/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 50 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 40 10 (sumData (slopeTerm 1) 40) := sumData_add _ 40 10
    _ = segmentData (slopeTerm 1) 40 10 G1B03.slopeValue := by rw [G1B03.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-1296241247074754276079/10000000000000000000000:ℚ),(-501567114425739269717/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 40 10 (⟨(-741930035312638758319/10000000000000000000000:ℚ),(-3728788781436387/80000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 50 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 40 10 (sumData (offsetTerm 1) 40) := sumData_add _ 40 10
    _ = segmentData (offsetTerm 1) 40 10 G1B03.offsetValue := by rw [G1B03.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B04
