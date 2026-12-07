import Section4.PlainBinFloors06
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
namespace Section4.PlainPrimeBinData
open RosserBinGap RosserDensityGap RosserLogBins PlainFiniteBinCertificate

theorem floor_49 : ⌊Real.exp ((1/8:ℝ)*49)⌋₊ = 457 := by
  have h := PrunedLogEndpoint.floor_eq 98 457 8 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor_50 : ⌊Real.exp ((1/8:ℝ)*50)⌋₊ = 518 := by
  have h := PrunedLogEndpoint.floor_eq 100 518 9 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor_51 : ⌊Real.exp ((1/8:ℝ)*51)⌋₊ = 586 := by
  have h := PrunedLogEndpoint.floor_eq 102 586 9 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor_52 : ⌊Real.exp ((1/8:ℝ)*52)⌋₊ = 665 := by
  have h := PrunedLogEndpoint.floor_eq 104 665 9 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor_53 : ⌊Real.exp ((1/8:ℝ)*53)⌋₊ = 753 := by
  have h := PrunedLogEndpoint.floor_eq 106 753 9 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor_54 : ⌊Real.exp ((1/8:ℝ)*54)⌋₊ = 854 := by
  have h := PrunedLogEndpoint.floor_eq 108 854 9 (by decide +kernel)
  norm_num only at h ⊢
  exact h

theorem floor_55 : ⌊Real.exp ((1/8:ℝ)*55)⌋₊ = 967 := by
  have h := PrunedLogEndpoint.floor_eq 110 967 9 (by decide +kernel)
  norm_num only at h ⊢
  exact h
end Section4.PlainPrimeBinData
