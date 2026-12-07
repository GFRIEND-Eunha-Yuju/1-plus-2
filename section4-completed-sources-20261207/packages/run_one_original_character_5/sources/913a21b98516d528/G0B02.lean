import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B01

/-! Signed segment [20,30); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B02
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(908610518350341676337/5000000000000000000000:ℚ),(369577090357306016849/2000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 20 10 (⟨(1172827433884827670397/10000000000000000000000:ℚ),(1195965048893384943433/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 30 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 20 10 (sumData (slopeTerm 0) 20) := sumData_add _ 20 10
    _ = segmentData (slopeTerm 0) 20 10 G0B01.slopeValue := by rw [G0B01.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(-649133459852381193119/2000000000000000000000:ℚ),(-3167526001754832777563/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 20 10 (⟨(-1329499814014649786393/5000000000000000000000:ℚ),(-1293774481894888019857/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 30 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 20 10 (sumData (offsetTerm 0) 20) := sumData_add _ 20 10
    _ = segmentData (offsetTerm 0) 20 10 G0B01.offsetValue := by rw [G0B01.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B02
