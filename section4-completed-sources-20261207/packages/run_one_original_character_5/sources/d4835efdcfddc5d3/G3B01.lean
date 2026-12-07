import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B00

/-! Signed segment [10,20); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B01
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(555036454016670604407/10000000000000000000000:ℚ),(188546051539952795341/2500000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 10 10 (⟨(84299532634014678057/5000000000000000000000:ℚ),(9171100490994463381/400000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 20 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 10 10 (sumData (slopeTerm 3) 10) := sumData_add _ 10 10
    _ = segmentData (slopeTerm 3) 10 10 G3B00.slopeValue := by rw [G3B00.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-1866289491817086136961/10000000000000000000000:ℚ),(-117047167739586294993/1000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 10 10 (⟨(-263091382779022566371/5000000000000000000000:ℚ),(-268637591640053420571/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 20 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 10 10 (sumData (offsetTerm 3) 10) := sumData_add _ 10 10
    _ = segmentData (offsetTerm 3) 10 10 G3B00.offsetValue := by rw [G3B00.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B01
