import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B17

/-! Signed segment [180,188); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B18
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1621357851265631032861/5000000000000000000000:ℚ),(3917610877359471051959/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 180 8 (⟨(808350127726099418043/2500000000000000000000:ℚ),(781574243483393164911/2000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 188 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 180 8 (sumData (slopeTerm 4) 180) := sumData_add _ 180 8
    _ = segmentData (slopeTerm 4) 180 8 G4B17.slopeValue := by rw [G4B17.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(28527627711794913453/40000000000000000000:ℚ),(8802372089875499384303/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 180 8 (⟨(7062362978232513737329/10000000000000000000000:ℚ),(2182414801727497118423/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 188 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 180 8 (sumData (offsetTerm 4) 180) := sumData_add _ 180 8
    _ = segmentData (offsetTerm 4) 180 8 G4B17.offsetValue := by rw [G4B17.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B18
