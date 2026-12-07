import Section4Integration.LinearProductionRows009
import Section4Integration.LinearProductionRows010

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
namespace Section4Integration.LinearProductionGap
open Section4.RosserMultiBin Section4.RosserLogBins Section4.RosserDensityGap
open Section4Integration.LinearFiniteTable Section4Integration.LinearFiniteCells
open Section4Integration.LinearProdGapCertificate Section4Integration.LinearProdGapFast
noncomputable section

theorem check_10_true_0 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 0 128 = true := by
  decide +kernel

theorem check_10_true_1 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 128 128 = true := by
  decide +kernel

theorem check_10_true_2 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 256 128 = true := by
  decide +kernel

theorem check_10_true_3 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 384 128 = true := by
  decide +kernel

theorem check_10_true_4 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 512 128 = true := by
  decide +kernel

theorem check_10_true_5 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 640 128 = true := by
  decide +kernel

theorem check_10_true_6 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 768 128 = true := by
  decide +kernel

theorem check_10_true_7 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 896 128 = true := by
  decide +kernel

theorem check_10_true_8 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 1024 128 = true := by
  decide +kernel

theorem check_10_true_9 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 1152 128 = true := by
  decide +kernel

theorem check_10_true_10 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 1280 128 = true := by
  decide +kernel

theorem check_10_true_11 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 1408 128 = true := by
  decide +kernel

theorem check_10_true_12 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 1536 128 = true := by
  decide +kernel

theorem check_10_true_13 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 1664 128 = true := by
  decide +kernel

theorem check_10_true_14 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 1792 128 = true := by
  decide +kernel

theorem check_10_true_15 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 1920 128 = true := by
  decide +kernel

theorem check_10_true_16 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 2048 128 = true := by
  decide +kernel

theorem check_10_true_17 :
    compactCheckRange capacity scale 10 (binData 416 10) upper_9 lower_9 upper_10 lower_10 19 7 true 2176 128 = true := by
  decide +kernel
end
end Section4Integration.LinearProductionGap
