import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B14

/-! Signed segment [150,160); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B15
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(2060011285044291330433/5000000000000000000000:ℚ),(4224627081526588094123/10000000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 150 10 (⟨(4075766564664061741/10000000000000000000:ℚ),(522382144224354771833/1250000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 160 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 150 10 (sumData (slopeTerm 1) 150) := sumData_add _ 150 10
    _ = segmentData (slopeTerm 1) 150 10 G1B14.slopeValue := by rw [G1B14.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(4604588900973859885347/10000000000000000000000:ℚ),(5013319143987476640367/10000000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 150 10 (⟨(4336310353973174173277/10000000000000000000000:ℚ),(592134454183226819031/1250000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 160 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 150 10 (sumData (offsetTerm 1) 150) := sumData_add _ 150 10
    _ = segmentData (offsetTerm 1) 150 10 G1B14.offsetValue := by rw [G1B14.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B15
