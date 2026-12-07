import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B12

/-! Signed segment [130,140); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B13
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3054691242012000944411/10000000000000000000000:ℚ),(3721018646121922260901/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 130 10 (⟨(2921166133704594088417/10000000000000000000000:ℚ),(3581409156506078154389/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 140 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 130 10 (sumData (slopeTerm 4) 130) := sumData_add _ 130 10
    _ = segmentData (slopeTerm 4) 130 10 G4B12.slopeValue := by rw [G4B12.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2991847219547310377359/5000000000000000000000:ℚ),(118778728210550854111/156250000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 130 10 (⟨(2652304104613756584821/5000000000000000000000:ℚ),(3445904109215626317679/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 140 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 130 10 (sumData (offsetTerm 4) 130) := sumData_add _ 130 10
    _ = segmentData (offsetTerm 4) 130 10 G4B12.offsetValue := by rw [G4B12.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B13
