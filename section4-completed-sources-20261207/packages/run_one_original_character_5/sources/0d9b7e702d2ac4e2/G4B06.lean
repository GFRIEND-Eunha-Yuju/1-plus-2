import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B05

/-! Signed segment [60,70); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B06
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(162741344146650654653/1000000000000000000000:ℚ),(564076033316378272429/2500000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 60 10 (⟨(693205862767088527231/5000000000000000000000:ℚ),(502451091319856699213/2500000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 70 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 60 10 (sumData (slopeTerm 4) 60) := sumData_add _ 60 10
    _ = segmentData (slopeTerm 4) 60 10 G4B05.slopeValue := by rw [G4B05.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(815143781188598575699/10000000000000000000000:ℚ),(1145662087374577460323/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 60 10 (⟨(87837532798568934147/2500000000000000000000:ℚ),(72677970225341270799/400000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 70 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 60 10 (sumData (offsetTerm 4) 60) := sumData_add _ 60 10
    _ = segmentData (offsetTerm 4) 60 10 G4B05.offsetValue := by rw [G4B05.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B06
