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

theorem check_7_false_0 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 0 128 = true := by
  decide +kernel

theorem check_7_false_1 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 128 128 = true := by
  decide +kernel

theorem check_7_false_2 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 256 128 = true := by
  decide +kernel

theorem check_7_false_3 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 384 128 = true := by
  decide +kernel

theorem check_7_false_4 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 512 128 = true := by
  decide +kernel

theorem check_7_false_5 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 640 128 = true := by
  decide +kernel

theorem check_7_false_6 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 768 128 = true := by
  decide +kernel

theorem check_7_false_7 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 896 128 = true := by
  decide +kernel

theorem check_7_false_8 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 1024 128 = true := by
  decide +kernel

theorem check_7_false_9 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 1152 128 = true := by
  decide +kernel

theorem check_7_false_10 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 1280 128 = true := by
  decide +kernel

theorem check_7_false_11 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 1408 128 = true := by
  decide +kernel

theorem check_7_false_12 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 1536 128 = true := by
  decide +kernel

theorem check_7_false_13 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 1664 128 = true := by
  decide +kernel

theorem check_7_false_14 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 1792 128 = true := by
  decide +kernel

theorem check_7_false_15 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 1920 128 = true := by
  decide +kernel

theorem check_7_false_16 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 2048 128 = true := by
  decide +kernel

theorem check_7_false_17 :
    compactCheckRange capacity scale 7 (binData 416 7) upper_6 lower_6 upper_7 lower_7 10 8 false 2176 128 = true := by
  decide +kernel
end
end Section4Integration.LinearProductionGap
