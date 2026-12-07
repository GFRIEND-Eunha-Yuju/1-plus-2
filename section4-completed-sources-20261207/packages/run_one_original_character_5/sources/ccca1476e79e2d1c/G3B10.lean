import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G3B09

/-! Signed segment [100,110); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G3B10
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(3157925900778603405301/10000000000000000000000:ℚ),(3448673243832680215691/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 3) 100 10 (⟨(590330602130011115289/2000000000000000000000:ℚ),(809529845321622564811/2500000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 3) 110 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 3) 100 10 (sumData (slopeTerm 3) 100) := sumData_add _ 100 10
    _ = segmentData (slopeTerm 3) 100 10 G3B09.slopeValue := by rw [G3B09.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(2910094111260650146541/10000000000000000000000:ℚ),(386207031804816678667/1000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 3) 100 10 (⟨(267831612671961688111/1250000000000000000000:ℚ),(1539350787867006375659/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 3) 110 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 3) 100 10 (sumData (offsetTerm 3) 100) := sumData_add _ 100 10
    _ = segmentData (offsetTerm 3) 100 10 G3B09.offsetValue := by rw [G3B09.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G3B10
