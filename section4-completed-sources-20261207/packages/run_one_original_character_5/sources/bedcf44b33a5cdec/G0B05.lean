import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B04

/-! Signed segment [50,60); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B05
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(2535166775410302626801/10000000000000000000000:ℚ),(2578676027943848100171/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 50 10 (⟨(2306212523991357776419/10000000000000000000000:ℚ),(36670203252144549749/156250000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 60 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 50 10 (sumData (slopeTerm 0) 50) := sumData_add _ 50 10
    _ = segmentData (slopeTerm 0) 50 10 G0B04.slopeValue := by rw [G0B04.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-1147565336295492229901/10000000000000000000000:ℚ),(-1018440619164609649081/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 50 10 (⟨(-1350626329023949823171/10000000000000000000000:ℚ),(-1227042654371122956113/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 60 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 50 10 (sumData (offsetTerm 0) 50) := sumData_add _ 50 10
    _ = segmentData (offsetTerm 0) 50 10 G0B04.offsetValue := by rw [G0B04.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B05
