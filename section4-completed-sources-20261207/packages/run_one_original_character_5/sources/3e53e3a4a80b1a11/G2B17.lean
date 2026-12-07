import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B16

/-! Signed segment [170,180); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B17
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1036557943444985872421/2500000000000000000000:ℚ),(4296483610958451429229/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 170 10 (⟨(4129040232162583540409/10000000000000000000000:ℚ),(4278689373514810990811/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 180 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 170 10 (sumData (slopeTerm 2) 170) := sumData_add _ 170 10
    _ = segmentData (slopeTerm 2) 170 10 G2B16.slopeValue := by rw [G2B16.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(1351718187638863405751/2500000000000000000000:ℚ),(5929616865128657600267/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 170 10 (⟨(660778920280235798583/1250000000000000000000:ℚ),(5804746064610608085073/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 180 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 170 10 (sumData (offsetTerm 2) 170) := sumData_add _ 170 10
    _ = segmentData (offsetTerm 2) 170 10 G2B16.offsetValue := by rw [G2B16.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B17
