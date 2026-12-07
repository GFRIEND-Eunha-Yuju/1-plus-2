import Section4Integration.Run5NextConductorLiterals.Chains

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Section4Integration.Run5NextConductorLiterals
theorem floors66_05 : Table66.chainsChunk05.map floorValue = Table66.chainFloorsChunk05 := by decide +kernel
-- Signed sum always uses the COMPLETE chain list.
theorem signed66_05 : Table66.chainsChunk05.map signedValue66 = Table66.signedChunk05 := by decide +kernel
theorem upper66_05 : Table66.signedChunk05.map roundedValue66 = Table66.upperChunk05 := by decide +kernel

end Section4Integration.Run5NextConductorLiterals
