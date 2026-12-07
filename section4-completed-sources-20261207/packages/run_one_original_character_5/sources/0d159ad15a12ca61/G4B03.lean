import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G4B02

/-! Signed segment [30,40); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G4B03
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(191129833324682358581/2500000000000000000000:ℚ),(171733317035545933381/1250000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 4) 30 10 (⟨(622723537064823843917/10000000000000000000000:ℚ),(1119250524863725997583/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 4) 40 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 4) 30 10 (sumData (slopeTerm 4) 30) := sumData_add _ 30 10
    _ = segmentData (slopeTerm 4) 30 10 G4B02.slopeValue := by rw [G4B02.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(371826954863162240993/5000000000000000000000:ℚ),(17340434568356478997/80000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 4) 30 10 (⟨(-213299211340145392639/1250000000000000000000:ℚ),(-185573129555828200721/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 4) 40 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 4) 30 10 (sumData (offsetTerm 4) 30) := sumData_add _ 30 10
    _ = segmentData (offsetTerm 4) 30 10 G4B02.offsetValue := by rw [G4B02.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G4B03
