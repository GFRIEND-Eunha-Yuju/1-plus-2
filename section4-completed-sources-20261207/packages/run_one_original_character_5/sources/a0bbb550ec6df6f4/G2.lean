import Section4Integration.Run5NextDataChunks.G2B18

/-! Shared signed rectangle certificate, assembled from exact rounded segments. -/
namespace Section4Integration.Run5NextCumulativeCerts.G2
open Run5NextCumulative Run5NextDataSegments Run5NextCumulativeData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem data_certificate : Run5NextCumulativeData.Certificate 2 := by
  unfold Run5NextCumulativeData.Certificate
  rw [slopeData_eq 2 _ Run5NextDataChunks.G2B18.slope_prefix,
    interceptData_eq 2 _ Run5NextDataChunks.G2B18.offset_prefix]
  decide +kernel

theorem certificate :
    (referenceSlope 2).valid = true ∧
    (referenceOffset 2).valid = true ∧
    (referenceSlope 2).hi ≤ slopeCeiling 2 ∧
    (referenceOffset 2).hi ≤ offsetCeiling 2 :=
  Run5NextCumulativeData.reference_checked_of_data 2 data_certificate

end Section4Integration.Run5NextCumulativeCerts.G2
