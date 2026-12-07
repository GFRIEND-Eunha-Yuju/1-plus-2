import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B04

/-! Signed segment [50,60); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B05
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(693205862767088527231/5000000000000000000000:ℚ),(502451091319856699213/2500000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 50 10 (⟨(139749559659098627427/1250000000000000000000:ℚ),(867647256597674209891/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 60 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 50 10 (sumData (slopeTerm 4) 50) := sumData_add _ 50 10
    _ = segmentData (slopeTerm 4) 50 10 G4B04.slopeValue := by rw [G4B04.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(87837532798568934147/2500000000000000000000:ℚ),(72677970225341270799/400000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 50 10 (⟨(11476681810367984471/1000000000000000000000:ℚ),(392106932209188068607/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 60 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 50 10 (sumData (offsetTerm 4) 50) := sumData_add _ 50 10
    _ = segmentData (offsetTerm 4) 50 10 G4B04.offsetValue := by rw [G4B04.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B05
