import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B01

/-! Signed segment [20,30); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B02
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(249868898770305237787/2000000000000000000000:ℚ),(1493152579396623374283/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 20 10 (⟨(555036454016670604407/10000000000000000000000:ℚ),(188546051539952795341/2500000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 30 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 20 10 (sumData (slopeTerm 3) 20) := sumData_add _ 20 10
    _ = segmentData (slopeTerm 3) 20 10 G3B01.slopeValue := by rw [G3B01.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-2524630882822908166951/10000000000000000000000:ℚ),(-216563910273947291931/1250000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 20 10 (⟨(-1866289491817086136961/10000000000000000000000:ℚ),(-117047167739586294993/1000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 30 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 20 10 (sumData (offsetTerm 3) 20) := sumData_add _ 20 10
    _ = segmentData (offsetTerm 3) 20 10 G3B01.offsetValue := by rw [G3B01.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B02
