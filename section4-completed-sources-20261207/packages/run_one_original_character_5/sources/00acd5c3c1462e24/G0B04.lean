import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B03

/-! Signed segment [40,50); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B04
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(2306212523991357776419/10000000000000000000000:ℚ),(36670203252144549749/156250000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 40 10 (⟨(2004214984360169098109/10000000000000000000000:ℚ),(1020602572079919091287/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 50 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 40 10 (sumData (slopeTerm 0) 40) := sumData_add _ 40 10
    _ = segmentData (slopeTerm 0) 40 10 G0B03.slopeValue := by rw [G0B03.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-1350626329023949823171/10000000000000000000000:ℚ),(-1227042654371122956113/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 40 10 (⟨(-410588733203822615771/5000000000000000000000:ℚ),(-711406925998337784513/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 50 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 40 10 (sumData (offsetTerm 0) 40) := sumData_add _ 40 10
    _ = segmentData (offsetTerm 0) 40 10 G0B03.offsetValue := by rw [G0B03.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B04
