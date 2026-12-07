import Section4Integration.LinearProductionRows015
import Section4Integration.LinearProductionRows016

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
noncomputable section

theorem bounds_16_false : boundsCheck capacity scale 32 upper_15 lower_15 false = true := by
  decide +kernel

theorem bounds_16_true : boundsCheck capacity scale 32 upper_15 lower_15 true = true := by
  decide +kernel

theorem tail_16 : tailCheck (binData 416 16) 7 = true := by
  decide +kernel

end
end Section4Integration.LinearProductionGap
