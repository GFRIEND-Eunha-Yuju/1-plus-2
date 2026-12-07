import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B17

/-! Signed segment [180,188); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B18
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3866771729468500786867/10000000000000000000000:ℚ),(4180099741281374700797/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 180 8 (⟨(3857710505660117913783/10000000000000000000000:ℚ),(1042666350511900011243/2500000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 188 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 180 8 (sumData (slopeTerm 3) 180) := sumData_add _ 180 8
    _ = segmentData (slopeTerm 3) 180 8 G3B17.slopeValue := by rw [G3B17.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(6433878265614795900083/10000000000000000000000:ℚ),(937794897743963087083/1250000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 180 8 (⟨(795778793806523669643/1250000000000000000000:ℚ),(1857981429061070911193/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 188 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 180 8 (sumData (offsetTerm 3) 180) := sumData_add _ 180 8
    _ = segmentData (offsetTerm 3) 180 8 G3B17.offsetValue := by rw [G3B17.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B18
