import Section4Integration.Run5NextConductorLiterals.Data66
import Section4.PrunedSelectedPrimeBindings

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Section4Integration.Run5NextConductorLiterals
open Section4.FiniteRosser Section4.PrunedSelectedPrimeBindings
open Section4Integration.RosserSparseLedger
def floorValue (ds : List ℕ) : ℤ := ((scale : ℤ)*(-1)^ds.length)/(chainPhi ds : ℤ)
theorem chains66_exact : selections tableCost true 202 primes66 = Table66.chains := by decide +kernel
theorem chains66_length : Table66.chains.length = 553 := by decide +kernel
def signedValue66 (ds : List ℕ) : ℤ := sparseSigned Table66.chains ds.toFinset scale
def roundedValue66 (z : ℤ) : ℤ := max (-z) (z+Table66.chains.length)

end Section4Integration.Run5NextConductorLiterals
