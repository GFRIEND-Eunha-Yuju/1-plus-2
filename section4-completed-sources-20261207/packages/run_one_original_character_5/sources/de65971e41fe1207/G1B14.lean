import Section4Integration.Run5NextDataSegments
import Section4Integration.Run5NextDataChunks.G1B13

/-! Signed segment [140,150); exact directed rounding and four-corner products. -/
namespace Section4Integration.Run5NextDataChunks.G1B14
open Run34IntervalData Run5NextCumulativeData Run5NextDataSegments
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

def slopeValue : Data := ⟨(4075766564664061741/10000000000000000000:ℚ),(522382144224354771833/1250000000000000000000:ℚ),true⟩
theorem slope_step : segmentData (slopeTerm 1) 140 10 (⟨(4003489710523488231757/10000000000000000000000:ℚ),(2052317231360579787481/5000000000000000000000:ℚ),true⟩) = slopeValue := by
  decide +kernel
theorem slope_prefix : sumData (slopeTerm 1) 150 = slopeValue := by
  calc
    _ = segmentData (slopeTerm 1) 140 10 (sumData (slopeTerm 1) 140) := sumData_add _ 140 10
    _ = segmentData (slopeTerm 1) 140 10 G1B13.slopeValue := by rw [G1B13.slope_prefix]
    _ = _ := slope_step

def offsetValue : Data := ⟨(4336310353973174173277/10000000000000000000000:ℚ),(592134454183226819031/1250000000000000000000:ℚ),true⟩
theorem offset_step : segmentData (offsetTerm 1) 140 10 (⟨(3931106104740807424237/10000000000000000000000:ℚ),(2159920606139254438697/5000000000000000000000:ℚ),true⟩) = offsetValue := by
  decide +kernel
theorem offset_prefix : sumData (offsetTerm 1) 150 = offsetValue := by
  calc
    _ = segmentData (offsetTerm 1) 140 10 (sumData (offsetTerm 1) 140) := sumData_add _ 140 10
    _ = segmentData (offsetTerm 1) 140 10 G1B13.offsetValue := by rw [G1B13.offset_prefix]
    _ = _ := offset_step

end Section4Integration.Run5NextDataChunks.G1B14
