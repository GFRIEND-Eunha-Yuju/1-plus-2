import Section4Integration.Run5NextDataChunks.G4B18

/-! Shared signed rectangle certificate, assembled from exact rounded segments. -/
namespace Section4Integration.Run5NextCumulativeCerts.G4
open Run5NextCumulative Run5NextDataSegments Run5NextCumulativeData
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

theorem data_certificate : Run5NextCumulativeData.Certificate 4 := by
  unfold Run5NextCumulativeData.Certificate
  rw [slopeData_eq 4 _ Run5NextDataChunks.G4B18.slope_prefix,
    interceptData_eq 4 _ Run5NextDataChunks.G4B18.offset_prefix]
  decide +kernel

theorem certificate :
    (referenceSlope 4).valid = true ∧
    (referenceOffset 4).valid = true ∧
    (referenceSlope 4).hi ≤ slopeCeiling 4 ∧
    (referenceOffset 4).hi ≤ offsetCeiling 4 :=
  Run5NextCumulativeData.reference_checked_of_data 4 data_certificate

end Section4Integration.Run5NextCumulativeCerts.G4
