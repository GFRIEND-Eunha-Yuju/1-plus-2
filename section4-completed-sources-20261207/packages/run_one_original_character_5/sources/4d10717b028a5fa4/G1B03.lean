import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B02

/-! Signed segment [30,40); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B03
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(392863808912137490757/2000000000000000000000:ℚ),(2032357879890054079221/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 30 10 (⟨(1769794498594343867647/10000000000000000000000:ℚ),(1829921956210529807407/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 40 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 30 10 (sumData (slopeTerm 1) 30) := sumData_add _ 30 10
    _ = segmentData (slopeTerm 1) 30 10 G1B02.slopeValue := by rw [G1B02.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-741930035312638758319/10000000000000000000000:ℚ),(-3728788781436387/80000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 30 10 (⟨(-817444560276060308899/2500000000000000000000:ℚ),(-6067008681186392287/20000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 40 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 30 10 (sumData (offsetTerm 1) 30) := sumData_add _ 30 10
    _ = segmentData (offsetTerm 1) 30 10 G1B02.offsetValue := by rw [G1B02.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B03
