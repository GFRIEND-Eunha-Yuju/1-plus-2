import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B17

/-! Signed segment [180,188); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B18
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(2059645546289108080037/5000000000000000000000:ℚ),(4186765917197628384019/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 180 8 (⟨(1027820608408850466997/2500000000000000000000:ℚ),(4178558793195966375353/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 188 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 180 8 (sumData (slopeTerm 0) 180) := sumData_add _ 180 8
    _ = segmentData (slopeTerm 0) 180 8 G0B17.slopeValue := by rw [G0B17.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2322172789236234337623/5000000000000000000000:ℚ),(194755776521726197889/400000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 180 8 (⟨(2292277871497388684479/5000000000000000000000:ℚ),(961524581112704507463/2000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 188 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 180 8 (sumData (offsetTerm 0) 180) := sumData_add _ 180 8
    _ = segmentData (offsetTerm 0) 180 8 G0B17.offsetValue := by rw [G0B17.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B18
