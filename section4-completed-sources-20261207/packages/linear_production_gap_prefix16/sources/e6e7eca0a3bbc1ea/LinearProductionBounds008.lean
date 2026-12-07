import Section4Integration.LinearProductionRows007
import Section4Integration.LinearProductionRows008

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
noncomputable section

theorem bounds_8_false : boundsCheck capacity scale 13 upper_7 lower_7 false = true := by
  decide +kernel

theorem bounds_8_true : boundsCheck capacity scale 13 upper_7 lower_7 true = true := by
  decide +kernel

theorem tail_8 : tailCheck (binData 416 8) 8 = true := by
  decide +kernel

end
end Section4Integration.LinearProductionGap
