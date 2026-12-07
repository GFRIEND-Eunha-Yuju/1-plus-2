import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B14

/-! Signed segment [150,160); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B15
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(4100868416247114232039/10000000000000000000000:ℚ),(424952991866335177403/1000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 150 10 (⟨(4054780984164255876949/10000000000000000000000:ℚ),(4201826767433335874997/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 160 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 150 10 (sumData (slopeTerm 2) 150) := sumData_add _ 150 10
    _ = segmentData (slopeTerm 2) 150 10 G2B14.slopeValue := by rw [G2B14.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(5101931472172996226503/10000000000000000000000:ℚ),(17543703250944734561/31250000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 150 10 (⟨(482255087296212943341/1000000000000000000000:ℚ),(5324809994067952691683/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 160 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 150 10 (sumData (offsetTerm 2) 150) := sumData_add _ 150 10
    _ = segmentData (offsetTerm 2) 150 10 G2B14.offsetValue := by rw [G2B14.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B15
