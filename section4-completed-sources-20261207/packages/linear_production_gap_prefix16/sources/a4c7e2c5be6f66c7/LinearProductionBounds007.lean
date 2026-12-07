import Section4Integration.LinearProductionRows006
import Section4Integration.LinearProductionRows007

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
noncomputable section

theorem bounds_7_false : boundsCheck capacity scale 10 upper_6 lower_6 false = true := by
  decide +kernel

theorem bounds_7_true : boundsCheck capacity scale 10 upper_6 lower_6 true = true := by
  decide +kernel

theorem tail_7 : tailCheck (binData 416 7) 8 = true := by
  decide +kernel

end
end Section4Integration.LinearProductionGap
