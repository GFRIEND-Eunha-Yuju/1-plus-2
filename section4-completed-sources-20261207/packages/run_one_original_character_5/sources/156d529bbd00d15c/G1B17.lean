import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B16

/-! Signed segment [170,180); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B17
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1040895818576205290737/2500000000000000000000:ℚ),(2134740532580976959971/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 170 10 (⟨(1036768722941402392407/2500000000000000000000:ℚ),(2126241281552063089311/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 180 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 170 10 (sumData (slopeTerm 1) 170) := sumData_add _ 170 10
    _ = segmentData (slopeTerm 1) 170 10 G1B16.slopeValue := by rw [G1B16.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2448706197251118338437/5000000000000000000000:ℚ),(5314836320029433183923/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 170 10 (⟨(4781565064886907989047/10000000000000000000000:ℚ),(2597774790460623296607/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 180 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 170 10 (sumData (offsetTerm 1) 170) := sumData_add _ 170 10
    _ = segmentData (offsetTerm 1) 170 10 G1B16.offsetValue := by rw [G1B16.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B17
