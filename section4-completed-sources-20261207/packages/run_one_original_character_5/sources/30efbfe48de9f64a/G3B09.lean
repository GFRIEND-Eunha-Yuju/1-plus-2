import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B08

/-! Signed segment [90,100); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B09
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(590330602130011115289/2000000000000000000000:ℚ),(809529845321622564811/2500000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 90 10 (⟨(2740530455205214248783/10000000000000000000000:ℚ),(3022618026538104932621/10000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 100 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 90 10 (sumData (slopeTerm 3) 90) := sumData_add _ 90 10
    _ = segmentData (slopeTerm 3) 90 10 G3B08.slopeValue := by rw [G3B08.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(267831612671961688111/1250000000000000000000:ℚ),(1539350787867006375659/5000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 90 10 (⟨(362544718117971309871/2500000000000000000000:ℚ),(592966269566754063191/2500000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 100 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 90 10 (sumData (offsetTerm 3) 90) := sumData_add _ 90 10
    _ = segmentData (offsetTerm 3) 90 10 G3B08.offsetValue := by rw [G3B08.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B09
