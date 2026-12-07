import Section4.Next431RowsValues50
import Section4.Next431Rows50_01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows50
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource50 Next431MiddleNumeric50

theorem bound_65_66_201 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 65 66 ≤ ((192922097660478697:ℝ)/25000000000000000000)+17903707419/w+8076976128365/w^2 := by
  have hg : 0 ≤ rowGap 201 := by norm_num [rowGap,Next431RowsValues50.gap_201,Next431Gap50.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 201 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((192922097660478697:ℝ)/25000000000000000000) 17903707419 8076976128365 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_201,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_201,Next431RowsValues50.gap_201,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_201])

theorem bound_66_67_200 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 66 67 ≤ ((757282176026225151:ℝ)/100000000000000000000)+18402997575/w+8301263767026/w^2 := by
  have hg : 0 ≤ rowGap 200 := by norm_num [rowGap,Next431RowsValues50.gap_200,Next431Gap50.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 200 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((757282176026225151:ℝ)/100000000000000000000) 18402997575 8301263767026 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_200,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_200,Next431RowsValues50.gap_200,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_200])

theorem bound_67_68_199 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 67 68 ≤ ((28080718986292547:ℝ)/4000000000000000000)+17860148953/w+8055675043011/w^2 := by
  have hg : 0 ≤ rowGap 199 := by norm_num [rowGap,Next431RowsValues50.gap_199,Next431Gap50.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 199 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((28080718986292547:ℝ)/4000000000000000000) 17860148953 8055675043011 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_199,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_199,Next431RowsValues50.gap_199,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_199])

theorem bound_68_69_198 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 68 69 ≤ ((382322356010342117:ℝ)/50000000000000000000)+20375696731/w+9189673204442/w^2 := by
  have hg : 0 ≤ rowGap 198 := by norm_num [rowGap,Next431RowsValues50.gap_198,Next431Gap50.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 198 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((382322356010342117:ℝ)/50000000000000000000) 20375696731 9189673204442 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_198,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_198,Next431RowsValues50.gap_198,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_198])

theorem bound_69_70_197 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 69 70 ≤ ((362752928106835097:ℝ)/50000000000000000000)+20303093225/w+9155892786752/w^2 := by
  have hg : 0 ≤ rowGap 197 := by norm_num [rowGap,Next431RowsValues50.gap_197,Next431Gap50.S]
  have hm : windowMass 69 70 ≤ (14325799204016254381708071:ℝ)/1000000000000000000000000000 := by
    rw [show 69 = 70-1 by omega, mass_eq_oddBin 70 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_70 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 69 70 ≤ 85 := by
    rw [show 69 = 70-1 by omega, count_eq_oddBin 70 (by omega) (by omega), PlainFiniteMass76.count_70 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=69) (b:=70)
    (by omega) (by omega) 197 (by omega) hg ((14325799204016254381708071:ℝ)/1000000000000000000000000000) 85
    ((362752928106835097:ℝ)/50000000000000000000) 20303093225 9155892786752 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_197,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_197,Next431RowsValues50.gap_197,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_197])

theorem bound_70_71_196 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 70 71 ≤ ((1774151640858349:ℝ)/250000000000000000)+20769856430/w+9365503695028/w^2 := by
  have hg : 0 ≤ rowGap 196 := by norm_num [rowGap,Next431RowsValues50.gap_196,Next431Gap50.S]
  have hm : windowMass 70 71 ≤ (875255104977173603420677:ℝ)/62500000000000000000000000 := by
    rw [show 70 = 71-1 by omega, mass_eq_oddBin 71 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_71 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 70 71 ≤ 94 := by
    rw [show 70 = 71-1 by omega, count_eq_oddBin 71 (by omega) (by omega), PlainFiniteMass76.count_71 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=70) (b:=71)
    (by omega) (by omega) 196 (by omega) hg ((875255104977173603420677:ℝ)/62500000000000000000000000) 94
    ((1774151640858349:ℝ)/250000000000000000) 20769856430 9365503695028 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_196,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_196,Next431RowsValues50.gap_196,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_196])

theorem bound_71_72_195 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 71 72 ≤ ((174763710600908579:ℝ)/25000000000000000000)+21446197321/w+9669738268193/w^2 := by
  have hg : 0 ≤ rowGap 195 := by norm_num [rowGap,Next431RowsValues50.gap_195,Next431Gap50.S]
  have hm : windowMass 71 72 ≤ (27571337410785399302720961:ℝ)/2000000000000000000000000000 := by
    rw [show 71 = 72-1 by omega, mass_eq_oddBin 72 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_72 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 71 72 ≤ 105 := by
    rw [show 71 = 72-1 by omega, count_eq_oddBin 72 (by omega) (by omega), PlainFiniteMass76.count_72 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=71) (b:=72)
    (by omega) (by omega) 195 (by omega) hg ((27571337410785399302720961:ℝ)/2000000000000000000000000000) 105
    ((174763710600908579:ℝ)/25000000000000000000) 21446197321 9669738268193 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_195,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_195,Next431RowsValues50.gap_195,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_195])

theorem bound_72_73_194 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 72 73 ≤ ((349520821601097463:ℝ)/50000000000000000000)+22523702361/w+10154180174003/w^2 := by
  have hg : 0 ≤ rowGap 194 := by norm_num [rowGap,Next431RowsValues50.gap_194,Next431Gap50.S]
  have hm : windowMass 72 73 ≤ (27552319672216330518885459:ℝ)/2000000000000000000000000000 := by
    rw [show 72 = 73-1 by omega, mass_eq_oddBin 73 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_73 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 72 73 ≤ 119 := by
    rw [show 72 = 73-1 by omega, count_eq_oddBin 73 (by omega) (by omega), PlainFiniteMass76.count_73 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=72) (b:=73)
    (by omega) (by omega) 194 (by omega) hg ((27552319672216330518885459:ℝ)/2000000000000000000000000000) 119
    ((349520821601097463:ℝ)/50000000000000000000) 22523702361 10154180174003 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_194,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_194,Next431RowsValues50.gap_194,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_194])

theorem bound_73_74_193 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 73 74 ≤ ((70670711547790067:ℝ)/10000000000000000000)+23810370095/w+10733178525296/w^2 := by
  have hg : 0 ≤ rowGap 193 := by norm_num [rowGap,Next431RowsValues50.gap_193,Next431Gap50.S]
  have hm : windowMass 73 74 ≤ (8698314766273113900159821:ℝ)/625000000000000000000000000 := by
    rw [show 73 = 74-1 by omega, mass_eq_oddBin 74 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_74 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 73 74 ≤ 136 := by
    rw [show 73 = 74-1 by omega, count_eq_oddBin 74 (by omega) (by omega), PlainFiniteMass76.count_74 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=73) (b:=74)
    (by omega) (by omega) 193 (by omega) hg ((8698314766273113900159821:ℝ)/625000000000000000000000000) 136
    ((70670711547790067:ℝ)/10000000000000000000) 23810370095 10733178525296 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_193,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_193,Next431RowsValues50.gap_193,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_193])

theorem bound_74_75_192 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 74 75 ≤ ((637782826690048473:ℝ)/100000000000000000000)+22495274947/w+10139546271711/w^2 := by
  have hg : 0 ≤ rowGap 192 := by norm_num [rowGap,Next431RowsValues50.gap_192,Next431Gap50.S]
  have hm : windowMass 74 75 ≤ (62753023808805889765694089:ℝ)/5000000000000000000000000000 := by
    rw [show 74 = 75-1 by omega, mass_eq_oddBin 75 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_75 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 74 75 ≤ 139 := by
    rw [show 74 = 75-1 by omega, count_eq_oddBin 75 (by omega) (by omega), PlainFiniteMass76.count_75 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=74) (b:=75)
    (by omega) (by omega) 192 (by omega) hg ((62753023808805889765694089:ℝ)/5000000000000000000000000000) 139
    ((637782826690048473:ℝ)/100000000000000000000) 22495274947 10139546271711 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_192,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_192,Next431RowsValues50.gap_192,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_192])

theorem bound_75_76_191 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 75 76 ≤ ((139458811167959409:ℝ)/20000000000000000000)+25761556226/w+11610586844736/w^2 := by
  have hg : 0 ≤ rowGap 191 := by norm_num [rowGap,Next431RowsValues50.gap_191,Next431Gap50.S]
  have hm : windowMass 75 76 ≤ (137111909577597479647673393:ℝ)/10000000000000000000000000000 := by
    rw [show 75 = 76-1 by omega, mass_eq_oddBin 76 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_76 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 75 76 ≤ 172 := by
    rw [show 75 = 76-1 by omega, count_eq_oddBin 76 (by omega) (by omega), PlainFiniteMass76.count_76 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=75) (b:=76)
    (by omega) (by omega) 191 (by omega) hg ((137111909577597479647673393:ℝ)/10000000000000000000000000000) 172
    ((139458811167959409:ℝ)/20000000000000000000) 25761556226 11610586844736 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_191,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_191,Next431RowsValues50.gap_191,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_191])

theorem bound_76_91_181 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 76 91 ≤ ((9850683245713847521:ℝ)/100000000000000000000)+555249895071/w+244670536448408/w^2 := by
  have hg : 0 ≤ rowGap 181 := by norm_num [rowGap,Next431RowsValues50.gap_181,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_76_91).1
  have hc := (PlainMiddleCertificate.inputs_76_91).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=76) (b:=91)
    (by omega) (by omega) 181 (by omega) hg ((383670146024837:ℝ)/2000000000000000) 7970
    ((9850683245713847521:ℝ)/100000000000000000000) 555249895071 244670536448408 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_181,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_181,Next431RowsValues50.gap_181,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_181])

theorem bound_91_103_167 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 91 103 ≤ ((675839469819390089:ℝ)/10000000000000000000)+622912501148/w+276249955542054/w^2 := by
  have hg : 0 ≤ rowGap 167 := by norm_num [rowGap,Next431RowsValues50.gap_167,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_91_103).1
  have hc := (PlainMiddleCertificate.inputs_91_103).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=91) (b:=103)
    (by omega) (by omega) 167 (by omega) hg ((1287556022383173:ℝ)/10000000000000000) 27164
    ((675839469819390089:ℝ)/10000000000000000000) 622912501148 276249955542054 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_167,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_167,Next431RowsValues50.gap_167,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_167])

theorem bound_103_112_157 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 103 112 ≤ ((144874258934346727:ℝ)/3125000000000000000)+670107033516/w+297775702850392/w^2 := by
  have hg : 0 ≤ rowGap 157 := by norm_num [rowGap,Next431RowsValues50.gap_157,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_103_112).1
  have hc := (PlainMiddleCertificate.inputs_103_112).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=103) (b:=112)
    (by omega) (by omega) 157 (by omega) hg ((43053486995003:ℝ)/500000000000000) 64072
    ((144874258934346727:ℝ)/3125000000000000000) 670107033516 297775702850392 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_157,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_157,Next431RowsValues50.gap_157,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_157])

theorem bound_112_120_149 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 112 120 ≤ ((1963930274052141661:ℝ)/50000000000000000000)+764451612878/w+339484737295587/w^2 := by
  have hg : 0 ≤ rowGap 149 := by norm_num [rowGap,Next431RowsValues50.gap_149,Next431Gap50.S]
  have hm := (PlainMiddleCertificate.inputs_112_120).1
  have hc := (PlainMiddleCertificate.inputs_112_120).2
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=112) (b:=120)
    (by omega) (by omega) 149 (by omega) hg ((351915912901333:ℝ)/5000000000000000) 149379
    ((1963930274052141661:ℝ)/50000000000000000000) 764451612878 339484737295587 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_149,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_149,Next431RowsValues50.gap_149,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_149])
end
end Section4.Next431Rows50
