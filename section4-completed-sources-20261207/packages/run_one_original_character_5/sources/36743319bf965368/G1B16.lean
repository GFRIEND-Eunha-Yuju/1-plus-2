import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B15

/-! Signed segment [160,170); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B16
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1036768722941402392407/2500000000000000000000:ℚ),(2126241281552063089311/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 160 10 (⟨(2060011285044291330433/5000000000000000000000:ℚ),(4224627081526588094123/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 170 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 160 10 (sumData (slopeTerm 1) 160) := sumData_add _ 160 10
    _ = segmentData (slopeTerm 1) 160 10 G1B15.slopeValue := by rw [G1B15.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(4781565064886907989047/10000000000000000000000:ℚ),(2597774790460623296607/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 160 10 (⟨(4604588900973859885347/10000000000000000000000:ℚ),(5013319143987476640367/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 170 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 160 10 (sumData (offsetTerm 1) 160) := sumData_add _ 160 10
    _ = segmentData (offsetTerm 1) 160 10 G1B15.offsetValue := by rw [G1B15.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B16
