import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B14

/-! Signed segment [150,160); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B15
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1592387280529750297671/5000000000000000000000:ℚ),(1928514756683024799951/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 150 10 (⟨(1567686230135504936763/5000000000000000000000:ℚ),(951344072813324538927/2500000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 160 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 150 10 (sumData (slopeTerm 4) 150) := sumData_add _ 150 10
    _ = segmentData (slopeTerm 4) 150 10 G4B14.slopeValue := by rw [G4B14.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(841936240276067164993/1250000000000000000000:ℚ),(8387891413101229374429/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 150 10 (⟨(3218007951503145211511/5000000000000000000000:ℚ),(4037385578891688650337/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 160 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 150 10 (sumData (offsetTerm 4) 150) := sumData_add _ 150 10
    _ = segmentData (offsetTerm 4) 150 10 G4B14.offsetValue := by rw [G4B14.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B15
