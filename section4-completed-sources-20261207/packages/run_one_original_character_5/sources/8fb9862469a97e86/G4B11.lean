import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B10

/-! Signed segment [110,120); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B11
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(2723521246253509644821/10000000000000000000000:ℚ),(3377543293070699360003/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 110 10 (⟨(2513316209828504598179/10000000000000000000000:ℚ),(1581255796556335773117/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 120 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 110 10 (sumData (slopeTerm 4) 110) := sumData_add _ 110 10
    _ = segmentData (slopeTerm 4) 110 10 G4B10.slopeValue := by rw [G4B10.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2189477637289926525643/5000000000000000000000:ℚ),(5936867651814835095491/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 110 10 (⟨(1753194273628197329853/5000000000000000000000:ℚ),(5044265240399866517539/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 120 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 110 10 (sumData (offsetTerm 4) 110) := sumData_add _ 110 10
    _ = segmentData (offsetTerm 4) 110 10 G4B10.offsetValue := by rw [G4B10.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B11
