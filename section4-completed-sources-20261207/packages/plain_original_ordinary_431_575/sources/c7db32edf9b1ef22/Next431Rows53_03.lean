import Section4.Next431RowsValues53
import Section4.Next431Rows53_02
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows53
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource53 Next431MiddleNumeric53

theorem bound_68_69_213 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 68 69 ≤ ((11936161621661579:ℝ)/1562500000000000000)+114462005604/w+62251361811971/w^2 := by
  have hg : 0 ≤ rowGap 213 := by norm_num [rowGap,Next431RowsValues53.gap_213,Next431Gap53.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 213 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((11936161621661579:ℝ)/1562500000000000000) 114462005604 62251361811971 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_213,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_213,Next431RowsValues53.gap_213,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_213])

theorem bound_68_69_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 68 69 ≤ ((190700894521575061:ℝ)/25000000000000000000)+147601762182/w+79295467757613/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues53.gap_216,Next431Gap53.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 216 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((190700894521575061:ℝ)/25000000000000000000) 147601762182 79295467757613 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_216,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_216,Next431RowsValues53.gap_216,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_216])

theorem bound_69_70_212 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 69 70 ≤ ((724755517189334847:ℝ)/100000000000000000000)+113762410316/w+61868501948338/w^2 := by
  have hg : 0 ≤ rowGap 212 := by norm_num [rowGap,Next431RowsValues53.gap_212,Next431Gap53.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 212 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((724755517189334847:ℝ)/100000000000000000000) 113762410316 61868501948338 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_212,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_212,Next431RowsValues53.gap_212,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_212])

theorem bound_69_70_215 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 69 70 ≤ ((144732480068854891:ℝ)/20000000000000000000)+146498040580/w+78703575233077/w^2 := by
  have hg : 0 ≤ rowGap 215 := by norm_num [rowGap,Next431RowsValues53.gap_215,Next431Gap53.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 215 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((144732480068854891:ℝ)/20000000000000000000) 146498040580 78703575233077 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_215,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_215,Next431RowsValues53.gap_215,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_215])

theorem bound_70_71_211 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 70 71 ≤ ((17721567605049441:ℝ)/2500000000000000000)+116211307480/w+63197226890112/w^2 := by
  have hg : 0 ≤ rowGap 211 := by norm_num [rowGap,Next431RowsValues53.gap_211,Next431Gap53.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 211 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((17721567605049441:ℝ)/2500000000000000000) 116211307480 63197226890112 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_211,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_211,Next431RowsValues53.gap_211,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_211])

theorem bound_70_71_214 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 70 71 ≤ ((3538769668233391:ℝ)/500000000000000000)+149460528009/w+80295095062578/w^2 := by
  have hg : 0 ≤ rowGap 214 := by norm_num [rowGap,Next431RowsValues53.gap_214,Next431Gap53.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 214 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((3538769668233391:ℝ)/500000000000000000) 149460528009 80295095062578 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_214,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_214,Next431RowsValues53.gap_214,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_214])

theorem bound_71_72_210 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 71 72 ≤ ((698205260578543187:ℝ)/100000000000000000000)+119756127219/w+65122692361978/w^2 := by
  have hg : 0 ≤ rowGap 210 := by norm_num [rowGap,Next431RowsValues53.gap_210,Next431Gap53.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 210 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((698205260578543187:ℝ)/100000000000000000000) 119756127219 65122692361978 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_210,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_210,Next431RowsValues53.gap_210,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_210])

theorem bound_71_72_213 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 71 72 ≤ ((697067836637512663:ℝ)/100000000000000000000)+154011551937/w+82739151775405/w^2 := by
  have hg : 0 ≤ rowGap 213 := by norm_num [rowGap,Next431RowsValues53.gap_213,Next431Gap53.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 213 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((697067836637512663:ℝ)/100000000000000000000) 154011551937 82739151775405 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_213,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_213,Next431RowsValues53.gap_213,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_213])

theorem bound_72_73_209 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 72 73 ≤ ((174533869182920027:ℝ)/25000000000000000000)+125294243936/w+68130460903473/w^2 := by
  have hg : 0 ≤ rowGap 209 := by norm_num [rowGap,Next431RowsValues53.gap_209,Next431Gap53.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 209 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((174533869182920027:ℝ)/25000000000000000000) 125294243936 68130460903473 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_209,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_209,Next431RowsValues53.gap_209,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_209])

theorem bound_72_73_212 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 72 73 ≤ ((348474374962005339:ℝ)/50000000000000000000)+161233898547/w+86615902727673/w^2 := by
  have hg : 0 ≤ rowGap 212 := by norm_num [rowGap,Next431RowsValues53.gap_212,Next431Gap53.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 212 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((348474374962005339:ℝ)/50000000000000000000) 161233898547 86615902727673 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_212,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_212,Next431RowsValues53.gap_212,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_212])

theorem bound_73_74_208 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 73 74 ≤ ((705722476547193719:ℝ)/100000000000000000000)+132172556082/w+71866275004728/w^2 := by
  have hg : 0 ≤ rowGap 208 := by norm_num [rowGap,Next431RowsValues53.gap_208,Next431Gap53.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 208 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((705722476547193719:ℝ)/100000000000000000000) 132172556082 71866275004728 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_208,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_208,Next431RowsValues53.gap_208,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_208])

theorem bound_73_74_210 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 73 74 ≤ ((704872198253733683:ℝ)/100000000000000000000)+156389408315/w+84349392011705/w^2 := by
  have hg : 0 ≤ rowGap 210 := by norm_num [rowGap,Next431RowsValues53.gap_210,Next431Gap53.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 210 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((704872198253733683:ℝ)/100000000000000000000) 156389408315 84349392011705 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_210,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_210,Next431RowsValues53.gap_210,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_210])

theorem bound_74_75_207 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 74 75 ≤ ((318415499310679697:ℝ)/50000000000000000000)+124566287532/w+67727276716773/w^2 := by
  have hg : 0 ≤ rowGap 207 := by norm_num [rowGap,Next431RowsValues53.gap_207,Next431Gap53.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 207 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((318415499310679697:ℝ)/50000000000000000000) 124566287532 67727276716773 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_207,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_207,Next431RowsValues53.gap_207,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_207])

theorem bound_74_75_209 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 74 75 ≤ ((159006982767019601:ℝ)/25000000000000000000)+147556635367/w+79580958534309/w^2 := by
  have hg : 0 ≤ rowGap 209 := by norm_num [rowGap,Next431RowsValues53.gap_209,Next431Gap53.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 209 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((159006982767019601:ℝ)/25000000000000000000) 147556635367 79580958534309 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_209,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_209,Next431RowsValues53.gap_209,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_209])

theorem bound_75_76_206 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 75 76 ≤ ((139236599399854553:ℝ)/20000000000000000000)+142290193663/w+77358085584905/w^2 := by
  have hg : 0 ≤ rowGap 206 := by norm_num [rowGap,Next431RowsValues53.gap_206,Next431Gap53.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 206 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((139236599399854553:ℝ)/20000000000000000000) 142290193663 77358085584905 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_206,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_206,Next431RowsValues53.gap_206,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_206])
end
end Section4.Next431Rows53
