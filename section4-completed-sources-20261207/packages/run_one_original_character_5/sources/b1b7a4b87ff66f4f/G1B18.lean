import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B17

/-! Signed segment [180,188); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B18
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(4171928125325104204537/10000000000000000000000:ℚ),(855614733510137378227/2000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 180 8 (⟨(1040895818576205290737/2500000000000000000000:ℚ),(2134740532580976959971/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 188 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 180 8 (sumData (slopeTerm 1) 180) := sumData_add _ 180 8
    _ = segmentData (slopeTerm 1) 180 8 G1B17.slopeValue := by rw [G1B17.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2479856060989306062071/5000000000000000000000:ℚ),(2689492836931023862001/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 180 8 (⟨(2448706197251118338437/5000000000000000000000:ℚ),(5314836320029433183923/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 188 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 180 8 (sumData (offsetTerm 1) 180) := sumData_add _ 180 8
    _ = segmentData (offsetTerm 1) 180 8 G1B17.offsetValue := by rw [G1B17.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B18
