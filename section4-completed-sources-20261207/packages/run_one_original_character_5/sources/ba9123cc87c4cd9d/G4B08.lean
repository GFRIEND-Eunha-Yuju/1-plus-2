import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B07

/-! Signed segment [80,90); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B08
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1041673627634943162471/5000000000000000000000:ℚ),(680669179309218083247/2500000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 80 10 (⟨(372304542659548870943/2000000000000000000000:ℚ),(249576901323277367093/1000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 90 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 80 10 (sumData (slopeTerm 4) 80) := sumData_add _ 80 10
    _ = segmentData (slopeTerm 4) 80 10 G4B07.slopeValue := by rw [G4B07.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2002493953245944444643/10000000000000000000000:ℚ),(876465449906420185181/2500000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 80 10 (⟨(1386509402182130840179/10000000000000000000000:ℚ),(115030463047120280643/400000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 90 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 80 10 (sumData (offsetTerm 4) 80) := sumData_add _ 80 10
    _ = segmentData (offsetTerm 4) 80 10 G4B07.offsetValue := by rw [G4B07.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B08
