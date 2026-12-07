import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B08

/-! Signed segment [90,100); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B09
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(575206896204454332263/2500000000000000000000:ℚ),(1472572866822194444833/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 90 10 (⟨(1041673627634943162471/5000000000000000000000:ℚ),(680669179309218083247/2500000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 100 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 90 10 (sumData (slopeTerm 4) 90) := sumData_add _ 90 10
    _ = segmentData (slopeTerm 4) 90 10 G4B08.slopeValue := by rw [G4B08.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(678955367364912629793/2500000000000000000000:ℚ),(4235552214942421706739/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 90 10 (⟨(2002493953245944444643/10000000000000000000000:ℚ),(876465449906420185181/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 100 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 90 10 (sumData (offsetTerm 4) 90) := sumData_add _ 90 10
    _ = segmentData (offsetTerm 4) 90 10 G4B08.offsetValue := by rw [G4B08.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B09
