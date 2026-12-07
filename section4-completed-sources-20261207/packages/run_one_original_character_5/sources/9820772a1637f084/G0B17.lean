import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G0B16

/-! Signed segment [170,180); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G0B17
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(1027820608408850466997/2500000000000000000000:ℚ),(4178558793195966375353/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 0) 170 10 (⟨(4095439130365792157927/10000000000000000000000:ℚ),(4162322872118781459653/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 0) 180 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 0) 170 10 (sumData (slopeTerm 0) 170) := sumData_add _ 170 10
    _ = segmentData (slopeTerm 0) 170 10 G0B16.slopeValue := by rw [G0B16.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2292277871497388684479/5000000000000000000000:ℚ),(961524581112704507463/2000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 0) 170 10 (⟨(1118343899322343363639/2500000000000000000000:ℚ),(4693687567312737757889/10000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 0) 180 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 0) 170 10 (sumData (offsetTerm 0) 170) := sumData_add _ 170 10
    _ = segmentData (offsetTerm 0) 170 10 G0B16.offsetValue := by rw [G0B16.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G0B17
