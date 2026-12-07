import Section4Integration.Run5NextConductorLiterals.Backwards66_00
import Section4Integration.Run5NextConductorLiterals.Backwards66_01
import Section4Integration.Run5NextConductorLiterals.Backwards66_02
import Section4Integration.Run5NextConductorLiterals.Backwards66_03
import Section4Integration.Run5NextConductorLiterals.Backwards66_04
import Section4Integration.Run5NextConductorLiterals.Backwards66_05
import Section4Integration.Run5NextConductorLiterals.Backwards66_06
import Section4Integration.Run5NextConductorLiterals.Backwards66_07
import Section4Integration.Run5NextConductorLiterals.Backwards66_08

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Section4Integration.Run5NextConductorLiterals
open Section4Integration.RosserSparseLedger Section4Integration.RosserLedgerTable
theorem backwards66_exact : Table66.chains.map backwardsValue66 = Table66.backwards := by
  simp only [Table66.chains, Table66.backwards, List.map_append, backwards66_00, backwards66_01, backwards66_02, backwards66_03, backwards66_04, backwards66_05, backwards66_06, backwards66_07, backwards66_08]
theorem sparseBackwards66_exact : Table66.chains.map (fun ds => sparseBackwards Table66.chains ds.toFinset scale) = Table66.backwards := by
  calc
    _ = Table66.chains.map backwardsValue66 := by
      apply List.map_congr_left
      intro ds _
      exact sparseBackwards66_eq_cached ds.toFinset
    _ = _ := backwards66_exact
theorem sparseBackwardsRows66_exact : Table66.chains.map (fun ds => (ds,sparseBackwards Table66.chains ds.toFinset scale)) = Table66.backwardsRows := by
  simp only [map_pair_eq_zip,sparseBackwards66_exact,Table66.backwardsRows]

end Section4Integration.Run5NextConductorLiterals
