import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B01

/-! Signed segment [20,30); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B02
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1769794498594343867647/10000000000000000000000:ℚ),(1829921956210529807407/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 20 10 (⟨(6866823354718775053/62500000000000000000:ℚ),(1149405700612436476567/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 30 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 20 10 (sumData (slopeTerm 1) 20) := sumData_add _ 20 10
    _ = segmentData (slopeTerm 1) 20 10 G1B01.slopeValue := by rw [G1B01.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-817444560276060308899/2500000000000000000000:ℚ),(-6067008681186392287/20000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 20 10 (⟨(-132884574293542888251/500000000000000000000:ℚ),(-151861582240674055469/625000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 30 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 20 10 (sumData (offsetTerm 1) 20) := sumData_add _ 20 10
    _ = segmentData (offsetTerm 1) 20 10 G1B01.offsetValue := by rw [G1B01.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B02
