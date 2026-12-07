import Section4Integration.Run5NextDataChunks.G3B18

/-! Shared signed rectangle certificate, assembled from exact rounded segments. -/
namespace Section4Integration.Run5NextCumulativeCerts.G3
open Run5NextCumulative Run5NextDataSegments Run5NextCumulativeData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem data_certificate : Run5NextCumulativeData.Certificate 3 := by
  unfold Run5NextCumulativeData.Certificate
  rw [slopeData_eq 3 _ Run5NextDataChunks.G3B18.slope_prefix,
    interceptData_eq 3 _ Run5NextDataChunks.G3B18.offset_prefix]
  decide +kernel

theorem certificate :
    (referenceSlope 3).valid = true ∧
    (referenceOffset 3).valid = true ∧
    (referenceSlope 3).hi ≤ slopeCeiling 3 ∧
    (referenceOffset 3).hi ≤ offsetCeiling 3 :=
  Run5NextCumulativeData.reference_checked_of_data 3 data_certificate

end Section4Integration.Run5NextCumulativeCerts.G3
