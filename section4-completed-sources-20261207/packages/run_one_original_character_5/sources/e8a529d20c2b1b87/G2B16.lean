import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G2B15

/-! Signed segment [160,170); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G2B16
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(4129040232162583540409/10000000000000000000000:ℚ),(4278689373514810990811/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 2) 160 10 (⟨(4100868416247114232039/10000000000000000000000:ℚ),(424952991866335177403/1000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 2) 170 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 2) 160 10 (sumData (slopeTerm 2) 160) := sumData_add _ 160 10
    _ = segmentData (slopeTerm 2) 160 10 G2B15.slopeValue := by rw [G2B15.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(660778920280235798583/1250000000000000000000:ℚ),(5804746064610608085073/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 2) 160 10 (⟨(5101931472172996226503/10000000000000000000000:ℚ),(17543703250944734561/31250000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 2) 170 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 2) 160 10 (sumData (offsetTerm 2) 160) := sumData_add _ 160 10
    _ = segmentData (offsetTerm 2) 160 10 G2B15.offsetValue := by rw [G2B15.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G2B16
