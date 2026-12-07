import Section4Integration.Run5NextDataChunks.G1B18

/-! Shared signed rectangle certificate, assembled from exact rounded segments. -/
namespace Section4Integration.Run5NextCumulativeCerts.G1
open Run5NextCumulative Run5NextDataSegments Run5NextCumulativeData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem data_certificate : Run5NextCumulativeData.Certificate 1 := by
  unfold Run5NextCumulativeData.Certificate
  rw [slopeData_eq 1 _ Run5NextDataChunks.G1B18.slope_prefix,
    interceptData_eq 1 _ Run5NextDataChunks.G1B18.offset_prefix]
  decide +kernel

theorem certificate :
    (referenceSlope 1).valid = true ∧
    (referenceOffset 1).valid = true ∧
    (referenceSlope 1).hi ≤ slopeCeiling 1 ∧
    (referenceOffset 1).hi ≤ offsetCeiling 1 :=
  Run5NextCumulativeData.reference_checked_of_data 1 data_certificate

end Section4Integration.Run5NextCumulativeCerts.G1
