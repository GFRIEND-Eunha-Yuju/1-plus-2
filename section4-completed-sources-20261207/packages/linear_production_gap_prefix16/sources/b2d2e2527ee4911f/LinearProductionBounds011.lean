import Section4Integration.LinearProductionRows010
import Section4Integration.LinearProductionRows011

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
noncomputable section

theorem bounds_11_false : boundsCheck capacity scale 21 upper_10 lower_10 false = true := by
  decide +kernel

theorem bounds_11_true : boundsCheck capacity scale 21 upper_10 lower_10 true = true := by
  decide +kernel

theorem tail_11 : tailCheck (binData 416 11) 7 = true := by
  decide +kernel

end
end Section4Integration.LinearProductionGap
