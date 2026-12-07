import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B16

/-! Signed segment [170,180); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B17
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3857710505660117913783/10000000000000000000000:ℚ),(1042666350511900011243/2500000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 170 10 (⟨(76795698862279816297/200000000000000000000:ℚ),(2076000857908968608097/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 180 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 170 10 (sumData (slopeTerm 3) 170) := sumData_add _ 170 10
    _ = segmentData (slopeTerm 3) 170 10 G3B16.slopeValue := by rw [G3B16.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(795778793806523669643/1250000000000000000000:ℚ),(1857981429061070911193/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 170 10 (⟨(249617519246322121533/400000000000000000000:ℚ),(1825238392902634403113/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 180 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 170 10 (sumData (offsetTerm 3) 170) := sumData_add _ 170 10
    _ = segmentData (offsetTerm 3) 170 10 G3B16.offsetValue := by rw [G3B16.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B17
