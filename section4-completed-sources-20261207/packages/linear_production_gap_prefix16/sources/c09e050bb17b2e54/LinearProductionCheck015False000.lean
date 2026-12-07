import Section4Integration.LinearProductionRows014
import Section4Integration.LinearProductionRows015

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
noncomputable section

theorem check_15_false_0 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 0 128 = true := by
  decide +kernel

theorem check_15_false_1 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 128 128 = true := by
  decide +kernel

theorem check_15_false_2 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 256 128 = true := by
  decide +kernel

theorem check_15_false_3 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 384 128 = true := by
  decide +kernel

theorem check_15_false_4 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 512 128 = true := by
  decide +kernel

theorem check_15_false_5 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 640 128 = true := by
  decide +kernel

theorem check_15_false_6 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 768 128 = true := by
  decide +kernel

theorem check_15_false_7 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 896 128 = true := by
  decide +kernel

theorem check_15_false_8 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 1024 128 = true := by
  decide +kernel

theorem check_15_false_9 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 1152 128 = true := by
  decide +kernel

theorem check_15_false_10 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 1280 128 = true := by
  decide +kernel

theorem check_15_false_11 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 1408 128 = true := by
  decide +kernel

theorem check_15_false_12 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 1536 128 = true := by
  decide +kernel

theorem check_15_false_13 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 1664 128 = true := by
  decide +kernel

theorem check_15_false_14 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 1792 128 = true := by
  decide +kernel

theorem check_15_false_15 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 1920 128 = true := by
  decide +kernel

theorem check_15_false_16 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 2048 128 = true := by
  decide +kernel

theorem check_15_false_17 :
    compactCheckRange capacity scale 15 (binData 416 15) upper_14 lower_14 upper_15 lower_15 30 7 false 2176 128 = true := by
  decide +kernel
end
end Section4Integration.LinearProductionGap
