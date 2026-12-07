import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B07

/-! Signed segment [80,90); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B08
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(2740530455205214248783/10000000000000000000000:ℚ),(3022618026538104932621/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 80 10 (⟨(2525184090123747637051/10000000000000000000000:ℚ),(2802809936960428428281/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 90 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 80 10 (sumData (slopeTerm 3) 80) := sumData_add _ 80 10
    _ = segmentData (slopeTerm 3) 80 10 G3B07.slopeValue := by rw [G3B07.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(362544718117971309871/2500000000000000000000:ℚ),(592966269566754063191/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 80 10 (⟨(213045964396016555939/2500000000000000000000:ℚ),(220185011107257426501/1250000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 90 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 80 10 (sumData (offsetTerm 3) 80) := sumData_add _ 80 10
    _ = segmentData (offsetTerm 3) 80 10 G3B07.offsetValue := by rw [G3B07.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B08
