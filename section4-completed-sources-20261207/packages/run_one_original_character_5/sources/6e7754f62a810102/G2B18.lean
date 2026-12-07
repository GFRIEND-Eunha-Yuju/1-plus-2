import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B17

/-! Signed segment [180,188); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B18
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(4154921956071582821993/10000000000000000000000:ℚ),(861095690202445059721/2000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 180 8 (⟨(1036557943444985872421/2500000000000000000000:ℚ),(4296483610958451429229/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 188 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 180 8 (sumData (slopeTerm 2) 180) := sumData_add _ 180 8
    _ = segmentData (slopeTerm 2) 180 8 G2B17.slopeValue := by rw [G2B17.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(683968825005363514927/1250000000000000000000:ℚ),(5996769184201854872473/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 180 8 (⟨(1351718187638863405751/2500000000000000000000:ℚ),(5929616865128657600267/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 188 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 180 8 (sumData (offsetTerm 2) 180) := sumData_add _ 180 8
    _ = segmentData (offsetTerm 2) 180 8 G2B17.offsetValue := by rw [G2B17.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B18
