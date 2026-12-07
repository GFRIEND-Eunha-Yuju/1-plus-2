import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B06

/-! Signed segment [70,80); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B07
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1470558369343723006331/5000000000000000000000:ℚ),(1511804585897181071729/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 70 10 (⟨(170803925257658873241/625000000000000000000:ℚ),(562449275451432703291/2000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 80 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 70 10 (sumData (slopeTerm 1) 70) := sumData_add _ 70 10
    _ = segmentData (slopeTerm 1) 70 10 G1B06.slopeValue := by rw [G1B06.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-40904714406620835681/2500000000000000000000:ℚ),(150148429007890879477/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 70 10 (⟨(-134375546942006216563/2000000000000000000000:ℚ),(-91424611983740306779/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 80 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 70 10 (sumData (offsetTerm 1) 70) := sumData_add _ 70 10
    _ = segmentData (offsetTerm 1) 70 10 G1B06.offsetValue := by rw [G1B06.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B07
