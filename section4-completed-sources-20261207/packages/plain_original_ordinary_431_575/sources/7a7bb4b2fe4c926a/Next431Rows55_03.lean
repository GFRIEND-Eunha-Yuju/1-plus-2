import Section4.Next431RowsValues55
import Section4.Next431Rows55_02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows55
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource55 Next431MiddleNumeric55

theorem bound_70_71_221 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 70 71 ≤ ((354139805223013833:ℝ)/50000000000000000000)+366763096370/w+225959698701537/w^2 := by
  have hg : 0 ≤ rowGap 221 := by norm_num [rowGap,Next431RowsValues55.gap_221,Next431Gap55.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 221 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((354139805223013833:ℝ)/50000000000000000000) 366763096370 225959698701537 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_221,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_221,Next431RowsValues55.gap_221,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_221])

theorem bound_70_71_223 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 70 71 ≤ ((707580218522945449:ℝ)/100000000000000000000)+437521533500/w+267415649020361/w^2 := by
  have hg : 0 ≤ rowGap 223 := by norm_num [rowGap,Next431RowsValues55.gap_223,Next431Gap55.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 223 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((707580218522945449:ℝ)/100000000000000000000) 437521533500 267415649020361 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_223,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_223,Next431RowsValues55.gap_223,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_223])

theorem bound_71_72_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 71 72 ≤ ((17439934780050061:ℝ)/2500000000000000000)+376681843815/w+232079731653428/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues55.gap_220,Next431Gap55.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 220 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((17439934780050061:ℝ)/2500000000000000000) 376681843815 232079731653428 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_220,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_220,Next431RowsValues55.gap_220,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_220])

theorem bound_71_72_222 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 71 72 ≤ ((139376099342723853:ℝ)/20000000000000000000)+449397141944/w+274685320125507/w^2 := by
  have hg : 0 ≤ rowGap 222 := by norm_num [rowGap,Next431RowsValues55.gap_222,Next431Gap55.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 222 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((139376099342723853:ℝ)/20000000000000000000) 449397141944 274685320125507 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_222,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_222,Next431RowsValues55.gap_222,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_222])

theorem bound_72_73_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 72 73 ≤ ((174373532184226521:ℝ)/25000000000000000000)+392671531778/w+241937879599989/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues55.gap_219,Next431Gap55.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 219 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((174373532184226521:ℝ)/25000000000000000000) 392671531778 241937879599989 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_219,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_219,Next431RowsValues55.gap_219,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_219])

theorem bound_72_73_221 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 72 73 ≤ ((696752085954369631:ℝ)/100000000000000000000)+467975166353/w+286055363249818/w^2 := by
  have hg : 0 ≤ rowGap 221 := by norm_num [rowGap,Next431RowsValues55.gap_221,Next431Gap55.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 221 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((696752085954369631:ℝ)/100000000000000000000) 467975166353 286055363249818 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_221,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_221,Next431RowsValues55.gap_221,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_221])

theorem bound_73_74_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 73 74 ≤ ((352519306549195651:ℝ)/50000000000000000000)+412681910582/w+254273069333927/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues55.gap_218,Next431Gap55.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 218 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((352519306549195651:ℝ)/50000000000000000000) 412681910582 254273069333927 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_218,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_218,Next431RowsValues55.gap_218,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_218])

theorem bound_73_74_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 73 74 ≤ ((22008078891495197:ℝ)/3125000000000000000)+491747884714/w+300598509570154/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues55.gap_220,Next431Gap55.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 220 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((22008078891495197:ℝ)/3125000000000000000) 491747884714 300598509570154 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_220,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_220,Next431RowsValues55.gap_220,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_220])

theorem bound_74_75_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 74 75 ≤ ((3976078408348847:ℝ)/625000000000000000)+388241679695/w+239216415990982/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues55.gap_217,Next431Gap55.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 217 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((3976078408348847:ℝ)/625000000000000000) 388241679695 239216415990982 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_217,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_217,Next431RowsValues55.gap_217,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_217])

theorem bound_74_75_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 74 75 ≤ ((127088727737916827:ℝ)/20000000000000000000)+462291121290/w+282599708104189/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues55.gap_219,Next431Gap55.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 219 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((127088727737916827:ℝ)/20000000000000000000) 462291121290 282599708104189 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_219,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_219,Next431RowsValues55.gap_219,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_219])

theorem bound_75_76_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 75 76 ≤ ((86927381900993947:ℝ)/12500000000000000000)+442508218838/w+272648931791154/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues55.gap_216,Next431Gap55.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 216 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((86927381900993947:ℝ)/12500000000000000000) 442508218838 272648931791154 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_216,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_216,Next431RowsValues55.gap_216,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_216])

theorem bound_75_76_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 75 76 ≤ ((347298561436172279:ℝ)/50000000000000000000)+526045548989/w+321580646510555/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues55.gap_218,Next431Gap55.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 218 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((347298561436172279:ℝ)/50000000000000000000) 526045548989 321580646510555 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_218,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_218,Next431RowsValues55.gap_218,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_218])

theorem bound_76_91_206 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 76 91 ≤ ((2450610641826954651:ℝ)/25000000000000000000)+9192455121874/w+5551568517560060/w^2 := by
  have hg : 0 ≤ rowGap 206 := by norm_num [rowGap,Next431RowsValues55.gap_206,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 206 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((2450610641826954651:ℝ)/25000000000000000000) 9192455121874 5551568517560060 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_206,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_206,Next431RowsValues55.gap_206,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_206])

theorem bound_76_91_208 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 76 91 ≤ ((4892779980420461949:ℝ)/50000000000000000000)+10924072639056/w+6547413604908795/w^2 := by
  have hg : 0 ≤ rowGap 208 := by norm_num [rowGap,Next431RowsValues55.gap_208,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 208 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((4892779980420461949:ℝ)/50000000000000000000) 10924072639056 6547413604908795 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_208,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_208,Next431RowsValues55.gap_208,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_208])

theorem bound_91_103_192 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 91 103 ≤ ((835861124617817499:ℝ)/12500000000000000000)+9773794379904/w+5942953290077336/w^2 := by
  have hg : 0 ≤ rowGap 192 := by norm_num [rowGap,Next431RowsValues55.gap_192,Next431Gap55.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 192 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((835861124617817499:ℝ)/12500000000000000000) 9773794379904 5942953290077336 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_192,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_192,Next431RowsValues55.gap_192,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_192])
end
end Section4.Next431Rows55
