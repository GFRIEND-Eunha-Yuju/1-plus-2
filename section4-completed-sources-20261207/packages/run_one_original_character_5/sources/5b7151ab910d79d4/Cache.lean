import Section4Integration.Run5NextConductorLiterals.Signed66_00
import Section4Integration.Run5NextConductorLiterals.Signed66_01
import Section4Integration.Run5NextConductorLiterals.Signed66_02
import Section4Integration.Run5NextConductorLiterals.Signed66_03
import Section4Integration.Run5NextConductorLiterals.Signed66_04
import Section4Integration.Run5NextConductorLiterals.Signed66_05
import Section4Integration.Run5NextConductorLiterals.Signed66_06
import Section4Integration.Run5NextConductorLiterals.Signed66_07
import Section4Integration.Run5NextConductorLiterals.Signed66_08

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Section4Integration.Run5NextConductorLiterals
open Section4Integration.RosserSparseLedger Section4Integration.RosserLedgerTable
theorem floors66_exact : Table66.chains.map floorValue = Table66.chainFloors := by
  simp only [Table66.chains, Table66.chainFloors, List.map_append, floors66_00, floors66_01, floors66_02, floors66_03, floors66_04, floors66_05, floors66_06, floors66_07, floors66_08]
theorem signed66_exact : Table66.chains.map signedValue66 = Table66.signed := by
  simp only [Table66.chains, Table66.signed, List.map_append, signed66_00, signed66_01, signed66_02, signed66_03, signed66_04, signed66_05, signed66_06, signed66_07, signed66_08]
theorem upper66_exact : Table66.signed.map roundedValue66 = Table66.upper := by
  simp only [Table66.signed, Table66.upper, List.map_append, upper66_00, upper66_01, upper66_02, upper66_03, upper66_04, upper66_05, upper66_06, upper66_07, upper66_08]
theorem signedRows66_exact : signedRows Table66.chains scale = Table66.signedRows := by
  rw [signedRows_eq_zip]
  change Table66.chains.zip (Table66.chains.map signedValue66) = Table66.chains.zip Table66.signed
  rw [signed66_exact]
theorem upperFromSigned66_exact : upperFromSigned Table66.signedRows = Table66.upperRows := by decide +kernel
theorem upperRows66_exact : upperRows Table66.chains scale = Table66.upperRows := by
  rw [← upperFromSigned_signedRows, signedRows66_exact]
  exact upperFromSigned66_exact
def backwardsValue66 (ds : List ℕ) : ℤ := cachedBackwards Table66.upperRows ds.toFinset
theorem sparseBackwards66_eq_cached (F : Finset ℕ) :
    sparseBackwards Table66.chains F scale = cachedBackwards Table66.upperRows F :=
  sparseBackwards_eq_cached_of_upperRows _ _ _ upperRows66_exact F

end Section4Integration.Run5NextConductorLiterals
