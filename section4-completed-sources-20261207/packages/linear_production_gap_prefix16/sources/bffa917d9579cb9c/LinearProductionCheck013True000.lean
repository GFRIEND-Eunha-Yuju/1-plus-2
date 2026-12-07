import Section4Integration.LinearProductionRows012
import Section4Integration.LinearProductionRows013

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
noncomputable section

theorem check_13_true_0 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 0 128 = true := by
  decide +kernel

theorem check_13_true_1 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 128 128 = true := by
  decide +kernel

theorem check_13_true_2 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 256 128 = true := by
  decide +kernel

theorem check_13_true_3 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 384 128 = true := by
  decide +kernel

theorem check_13_true_4 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 512 128 = true := by
  decide +kernel

theorem check_13_true_5 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 640 128 = true := by
  decide +kernel

theorem check_13_true_6 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 768 128 = true := by
  decide +kernel

theorem check_13_true_7 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 896 128 = true := by
  decide +kernel

theorem check_13_true_8 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 1024 128 = true := by
  decide +kernel

theorem check_13_true_9 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 1152 128 = true := by
  decide +kernel

theorem check_13_true_10 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 1280 128 = true := by
  decide +kernel

theorem check_13_true_11 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 1408 128 = true := by
  decide +kernel

theorem check_13_true_12 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 1536 128 = true := by
  decide +kernel

theorem check_13_true_13 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 1664 128 = true := by
  decide +kernel

theorem check_13_true_14 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 1792 128 = true := by
  decide +kernel

theorem check_13_true_15 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 1920 128 = true := by
  decide +kernel

theorem check_13_true_16 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 2048 128 = true := by
  decide +kernel

theorem check_13_true_17 :
    compactCheckRange capacity scale 13 (binData 416 13) upper_12 lower_12 upper_13 lower_13 26 7 true 2176 128 = true := by
  decide +kernel
end
end Section4Integration.LinearProductionGap
