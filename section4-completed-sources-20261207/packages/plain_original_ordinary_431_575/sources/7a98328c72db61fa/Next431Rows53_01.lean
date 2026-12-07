import Section4.Next431RowsValues53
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

theorem bound_53_54_228 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 53 54 ≤ ((438823688906174613:ℝ)/50000000000000000000)+69536943114/w+37794063820565/w^2 := by
  have hg : 0 ≤ rowGap 228 := by norm_num [rowGap,Next431RowsValues53.gap_228,Next431Gap53.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 228 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((438823688906174613:ℝ)/50000000000000000000) 69536943114 37794063820565 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_228,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_228,Next431RowsValues53.gap_228,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_228])

theorem bound_53_54_230 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 53 54 ≤ ((175436122736454351:ℝ)/20000000000000000000)+82727130776/w+44592369385751/w^2 := by
  have hg : 0 ≤ rowGap 230 := by norm_num [rowGap,Next431RowsValues53.gap_230,Next431Gap53.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 230 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((175436122736454351:ℝ)/20000000000000000000) 82727130776 44592369385751 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_230,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_230,Next431RowsValues53.gap_230,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_230])

theorem bound_54_55_227 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 54 55 ≤ ((177796822929697551:ℝ)/20000000000000000000)+73169007419/w+39769992943825/w^2 := by
  have hg : 0 ≤ rowGap 227 := by norm_num [rowGap,Next431RowsValues53.gap_227,Next431Gap53.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 227 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((177796822929697551:ℝ)/20000000000000000000) 73169007419 39769992943825 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_227,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_227,Next431RowsValues53.gap_227,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_227])

theorem bound_54_55_230 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 54 55 ≤ ((177651853506417499:ℝ)/20000000000000000000)+94930977457/w+50962707869429/w^2 := by
  have hg : 0 ≤ rowGap 230 := by norm_num [rowGap,Next431RowsValues53.gap_230,Next431Gap53.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 230 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((177651853506417499:ℝ)/20000000000000000000) 94930977457 50962707869429 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_230,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_230,Next431RowsValues53.gap_230,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_230])

theorem bound_55_56_226 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 55 56 ≤ ((488321270692545691:ℝ)/50000000000000000000)+84144850047/w+45738607963902/w^2 := by
  have hg : 0 ≤ rowGap 226 := by norm_num [rowGap,Next431RowsValues53.gap_226,Next431Gap53.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 226 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((488321270692545691:ℝ)/50000000000000000000) 84144850047 45738607963902 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_226,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_226,Next431RowsValues53.gap_226,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_226])

theorem bound_55_56_229 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 55 56 ≤ ((243951964893690041:ℝ)/25000000000000000000)+109244704427/w+58649283329409/w^2 := by
  have hg : 0 ≤ rowGap 229 := by norm_num [rowGap,Next431RowsValues53.gap_229,Next431Gap53.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 229 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((243951964893690041:ℝ)/25000000000000000000) 109244704427 58649283329409 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_229,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_229,Next431RowsValues53.gap_229,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_229])

theorem bound_56_57_225 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 56 57 ≤ ((53820486942887217:ℝ)/6250000000000000000)+77385894769/w+42067640062805/w^2 := by
  have hg : 0 ≤ rowGap 225 := by norm_num [rowGap,Next431RowsValues53.gap_225,Next431Gap53.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 225 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((53820486942887217:ℝ)/6250000000000000000) 77385894769 42067640062805 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_225,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_225,Next431RowsValues53.gap_225,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_225])

theorem bound_56_57_228 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 56 57 ≤ ((43017792639475289:ℝ)/5000000000000000000)+100564311617/w+53991519743664/w^2 := by
  have hg : 0 ≤ rowGap 228 := by norm_num [rowGap,Next431RowsValues53.gap_228,Next431Gap53.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 228 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((43017792639475289:ℝ)/5000000000000000000) 100564311617 53991519743664 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_228,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_228,Next431RowsValues53.gap_228,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_228])

theorem bound_57_58_224 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 57 58 ≤ ((91072244793011953:ℝ)/12500000000000000000)+67664470477/w+36785439096045/w^2 := by
  have hg : 0 ≤ rowGap 224 := by norm_num [rowGap,Next431RowsValues53.gap_224,Next431Gap53.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 224 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((91072244793011953:ℝ)/12500000000000000000) 67664470477 36785439096045 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_224,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_224,Next431RowsValues53.gap_224,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_224])

theorem bound_57_58_227 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 57 58 ≤ ((727895159992019549:ℝ)/100000000000000000000)+87960433330/w+47226866620792/w^2 := by
  have hg : 0 ≤ rowGap 227 := by norm_num [rowGap,Next431RowsValues53.gap_227,Next431Gap53.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 227 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((727895159992019549:ℝ)/100000000000000000000) 87960433330 47226866620792 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_227,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_227,Next431RowsValues53.gap_227,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_227])

theorem bound_58_59_223 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 58 59 ≤ ((945214609672101143:ℝ)/100000000000000000000)+91812714712/w+49916584142757/w^2 := by
  have hg : 0 ≤ rowGap 223 := by norm_num [rowGap,Next431RowsValues53.gap_223,Next431Gap53.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 223 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((945214609672101143:ℝ)/100000000000000000000) 91812714712 49916584142757 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_223,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_223,Next431RowsValues53.gap_223,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_223])

theorem bound_58_59_226 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 58 59 ≤ ((944292768222406099:ℝ)/100000000000000000000)+119256616774/w+64034051149462/w^2 := by
  have hg : 0 ≤ rowGap 226 := by norm_num [rowGap,Next431RowsValues53.gap_226,Next431Gap53.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 226 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((944292768222406099:ℝ)/100000000000000000000) 119256616774 64034051149462 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_226,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_226,Next431RowsValues53.gap_226,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_226])

theorem bound_59_60_222 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 59 60 ≤ ((216126654364111497:ℝ)/25000000000000000000)+87547947812/w+47600866627614/w^2 := by
  have hg : 0 ≤ rowGap 222 := by norm_num [rowGap,Next431RowsValues53.gap_222,Next431Gap53.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 222 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((216126654364111497:ℝ)/25000000000000000000) 87547947812 47600866627614 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_222,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_222,Next431RowsValues53.gap_222,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_222])

theorem bound_59_60_225 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 59 60 ≤ ((431814922939407341:ℝ)/50000000000000000000)+113594445500/w+60998078091066/w^2 := by
  have hg : 0 ≤ rowGap 225 := by norm_num [rowGap,Next431RowsValues53.gap_225,Next431Gap53.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 225 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((431814922939407341:ℝ)/50000000000000000000) 113594445500 60998078091066 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_225,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_225,Next431RowsValues53.gap_225,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_225])

theorem bound_60_61_221 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 60 61 ≤ ((783661946478352603:ℝ)/100000000000000000000)+83452019793/w+45376015704149/w^2 := by
  have hg : 0 ≤ rowGap 221 := by norm_num [rowGap,Next431RowsValues53.gap_221,Next431Gap53.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 221 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((783661946478352603:ℝ)/100000000000000000000) 83452019793 45376015704149 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_221,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_221,Next431RowsValues53.gap_221,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_221])
end
end Section4.Next431Rows53
