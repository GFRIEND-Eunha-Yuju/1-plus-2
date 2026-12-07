import Section4Integration.LinearProductionRows004
import Section4Integration.LinearProductionRows005

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
noncomputable section

theorem bounds_5_false : boundsCheck capacity scale 6 upper_4 lower_4 false = true := by
  decide +kernel

theorem bounds_5_true : boundsCheck capacity scale 6 upper_4 lower_4 true = true := by
  decide +kernel

theorem tail_5 : tailCheck (binData 416 5) 9 = true := by
  decide +kernel

end
end Section4Integration.LinearProductionGap
