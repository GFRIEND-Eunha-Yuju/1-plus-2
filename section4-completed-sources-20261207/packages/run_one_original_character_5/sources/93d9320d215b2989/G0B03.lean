import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B02

/-! Signed segment [30,40); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B03
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(2004214984360169098109/10000000000000000000000:ℚ),(1020602572079919091287/5000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 30 10 (⟨(908610518350341676337/5000000000000000000000:ℚ),(369577090357306016849/2000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 40 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 30 10 (sumData (slopeTerm 0) 30) := sumData_add _ 30 10
    _ = segmentData (slopeTerm 0) 30 10 G0B02.slopeValue := by rw [G0B02.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-410588733203822615771/5000000000000000000000:ℚ),(-711406925998337784513/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 30 10 (⟨(-649133459852381193119/2000000000000000000000:ℚ),(-3167526001754832777563/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 40 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 30 10 (sumData (offsetTerm 0) 30) := sumData_add _ 30 10
    _ = segmentData (offsetTerm 0) 30 10 G0B02.offsetValue := by rw [G0B02.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B03
