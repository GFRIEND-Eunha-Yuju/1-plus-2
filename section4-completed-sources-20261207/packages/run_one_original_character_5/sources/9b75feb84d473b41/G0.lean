import Section4Integration.Run5NextDataChunks.G0B18

/-! Shared signed rectangle certificate, assembled from exact rounded segments. -/
namespace Section4Integration.Run5NextCumulativeCerts.G0
open Run5NextCumulative Run5NextDataSegments Run5NextCumulativeData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem data_certificate : Run5NextCumulativeData.Certificate 0 := by
  unfold Run5NextCumulativeData.Certificate
  rw [slopeData_eq 0 _ Run5NextDataChunks.G0B18.slope_prefix,
    interceptData_eq 0 _ Run5NextDataChunks.G0B18.offset_prefix]
  decide +kernel

theorem certificate :
    (referenceSlope 0).valid = true ∧
    (referenceOffset 0).valid = true ∧
    (referenceSlope 0).hi ≤ slopeCeiling 0 ∧
    (referenceOffset 0).hi ≤ offsetCeiling 0 :=
  Run5NextCumulativeData.reference_checked_of_data 0 data_certificate

end Section4Integration.Run5NextCumulativeCerts.G0
