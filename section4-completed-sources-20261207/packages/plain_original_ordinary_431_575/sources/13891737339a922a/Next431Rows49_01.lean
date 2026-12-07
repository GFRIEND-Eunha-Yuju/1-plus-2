import Section4.Next431RowsValues49
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows49
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource49 Next431MiddleNumeric49

theorem bound_49_50_213 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 49 50 ≤ ((936363698249447577:ℝ)/100000000000000000000)+6037862696/w+2566771811892/w^2 := by
  have hg : 0 ≤ rowGap 213 := by norm_num [rowGap,Next431RowsValues49.gap_213,Next431Gap49.S]
  have hm : windowMass 49 50 ≤ (37286771194506689304718447:ℝ)/2000000000000000000000000000 := by
    rw [show 49 = 50-1 by omega, mass_eq_oddBin 50 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_50 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 49 50 ≤ 9 := by
    rw [show 49 = 50-1 by omega, count_eq_oddBin 50 (by omega) (by omega), PlainFiniteMass76.count_50 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=49) (b:=50)
    (by omega) (by omega) 213 (by omega) hg ((37286771194506689304718447:ℝ)/2000000000000000000000000000) 9
    ((936363698249447577:ℝ)/100000000000000000000) 6037862696 2566771811892 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_213,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_213,Next431RowsValues49.gap_213,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_213])

theorem bound_50_51_212 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 50 51 ≤ ((102680773890736523:ℝ)/12500000000000000000)+5594237783/w+2378269824867/w^2 := by
  have hg : 0 ≤ rowGap 212 := by norm_num [rowGap,Next431RowsValues49.gap_212,Next431Gap49.S]
  have hm : windowMass 50 51 ≤ (40877801141700859199594019:ℝ)/2500000000000000000000000000 := by
    rw [show 50 = 51-1 by omega, mass_eq_oddBin 51 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_51 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 50 51 ≤ 9 := by
    rw [show 50 = 51-1 by omega, count_eq_oddBin 51 (by omega) (by omega), PlainFiniteMass76.count_51 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=50) (b:=51)
    (by omega) (by omega) 212 (by omega) hg ((40877801141700859199594019:ℝ)/2500000000000000000000000000) 9
    ((102680773890736523:ℝ)/12500000000000000000) 5594237783 2378269824867 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_212,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_212,Next431RowsValues49.gap_212,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_212])

theorem bound_51_52_211 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 51 52 ≤ ((24205385763171273:ℝ)/2000000000000000000)+8644108000/w+3674958994849/w^2 := by
  have hg : 0 ≤ rowGap 211 := by norm_num [rowGap,Next431RowsValues49.gap_211,Next431Gap49.S]
  have hm : windowMass 51 52 ≤ (15052690708124362371312433:ℝ)/625000000000000000000000000 := by
    rw [show 51 = 52-1 by omega, mass_eq_oddBin 52 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_52 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 51 52 ≤ 15 := by
    rw [show 51 = 52-1 by omega, count_eq_oddBin 52 (by omega) (by omega), PlainFiniteMass76.count_52 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=51) (b:=52)
    (by omega) (by omega) 211 (by omega) hg ((15052690708124362371312433:ℝ)/625000000000000000000000000) 15
    ((24205385763171273:ℝ)/2000000000000000000) 8644108000 3674958994849 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_211,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_211,Next431RowsValues49.gap_211,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_211])

theorem bound_52_53_210 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 52 53 ≤ ((849300789608202683:ℝ)/100000000000000000000)+6410642323/w+2725458219423/w^2 := by
  have hg : 0 ≤ rowGap 210 := by norm_num [rowGap,Next431RowsValues49.gap_210,Next431Gap49.S]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 210 (by omega) hg ((168962811335824959887451047:ℝ)/10000000000000000000000000000) 12
    ((849300789608202683:ℝ)/100000000000000000000) 6410642323 2725458219423 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_210,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_210,Next431RowsValues49.gap_210,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_210])

theorem bound_53_54_209 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 53 54 ≤ ((877802475126607571:ℝ)/100000000000000000000)+6935893444/w+2948765226457/w^2 := by
  have hg : 0 ≤ rowGap 209 := by norm_num [rowGap,Next431RowsValues49.gap_209,Next431Gap49.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 209 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((877802475126607571:ℝ)/100000000000000000000) 6935893444 2948765226457 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_209,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_209,Next431RowsValues49.gap_209,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_209])

theorem bound_54_55_208 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 54 55 ≤ ((177831953877011959:ℝ)/20000000000000000000)+7358899616/w+3128519713456/w^2 := by
  have hg : 0 ≤ rowGap 208 := by norm_num [rowGap,Next431RowsValues49.gap_208,Next431Gap49.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 208 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((177831953877011959:ℝ)/20000000000000000000) 7358899616 3128519713456 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_208,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_208,Next431RowsValues49.gap_208,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_208])

theorem bound_55_56_207 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 55 56 ≤ ((976853575164557811:ℝ)/100000000000000000000)+8543361386/w+3631897078950/w^2 := by
  have hg : 0 ≤ rowGap 207 := by norm_num [rowGap,Next431RowsValues49.gap_207,Next431Gap49.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 207 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((976853575164557811:ℝ)/100000000000000000000) 8543361386 3631897078950 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_207,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_207,Next431RowsValues49.gap_207,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_207])

theorem bound_56_57_206 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 56 57 ≤ ((3364574866386247:ℝ)/390625000000000000)+7932048367/w+3371843104490/w^2 := by
  have hg : 0 ≤ rowGap 206 := by norm_num [rowGap,Next431RowsValues49.gap_206,Next431Gap49.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 206 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((3364574866386247:ℝ)/390625000000000000) 7932048367 3371843104490 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_206,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_206,Next431RowsValues49.gap_206,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_206])

theorem bound_57_58_205 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 57 58 ≤ ((364383705929145243:ℝ)/50000000000000000000)+6999922573/w+2975369579106/w^2 := by
  have hg : 0 ≤ rowGap 205 := by norm_num [rowGap,Next431RowsValues49.gap_205,Next431Gap49.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 205 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((364383705929145243:ℝ)/50000000000000000000) 6999922573 2975369579106 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_205,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_205,Next431RowsValues49.gap_205,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_205])

theorem bound_58_59_204 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 58 59 ≤ ((945489324138447301:ℝ)/100000000000000000000)+9576882889/w+4070399917049/w^2 := by
  have hg : 0 ≤ rowGap 204 := by norm_num [rowGap,Next431RowsValues49.gap_204,Next431Gap49.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 204 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((945489324138447301:ℝ)/100000000000000000000) 9576882889 4070399917049 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_204,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_204,Next431RowsValues49.gap_204,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_204])

theorem bound_59_60_203 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 59 60 ≤ ((432396029357440851:ℝ)/50000000000000000000)+9191764585/w+3906526795745/w^2 := by
  have hg : 0 ≤ rowGap 203 := by norm_num [rowGap,Next431RowsValues49.gap_203,Next431Gap49.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 203 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((432396029357440851:ℝ)/50000000000000000000) 9191764585 3906526795745 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_203,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_203,Next431RowsValues49.gap_203,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_203])

theorem bound_60_61_201 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 60 61 ≤ ((196073354191950697:ℝ)/25000000000000000000)+8129382155/w+3470025962322/w^2 := by
  have hg : 0 ≤ rowGap 201 := by norm_num [rowGap,Next431RowsValues49.gap_201,Next431Gap49.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 201 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((196073354191950697:ℝ)/25000000000000000000) 8129382155 3470025962322 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_201,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_201,Next431RowsValues49.gap_201,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_201])

theorem bound_61_62_200 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 61 62 ≤ ((810152063396033477:ℝ)/100000000000000000000)+8788135039/w+3750906168845/w^2 := by
  have hg : 0 ≤ rowGap 200 := by norm_num [rowGap,Next431RowsValues49.gap_200,Next431Gap49.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 200 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((810152063396033477:ℝ)/100000000000000000000) 8788135039 3750906168845 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_200,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_200,Next431RowsValues49.gap_200,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_200])

theorem bound_62_63_199 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 62 63 ≤ ((151929426930363327:ℝ)/20000000000000000000)+8616511824/w+3677235492891/w^2 := by
  have hg : 0 ≤ rowGap 199 := by norm_num [rowGap,Next431RowsValues49.gap_199,Next431Gap49.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 199 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((151929426930363327:ℝ)/20000000000000000000) 8616511824 3677235492891 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_199,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_199,Next431RowsValues49.gap_199,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_199])

theorem bound_63_64_198 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (133/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 49 63 64 ≤ ((869010245399842851:ℝ)/100000000000000000000)+10347788271/w+4415708415377/w^2 := by
  have hg : 0 ≤ rowGap 198 := by norm_num [rowGap,Next431RowsValues49.gap_198,Next431Gap49.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled49.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 198 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((869010245399842851:ℝ)/100000000000000000000) 10347788271 4415708415377 hm hc
    (by norm_num [rowGap,Next431RowsValues49.gap_198,Next431Gap49.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues49.row_198,Next431RowsValues49.gap_198,Next431Gap49.S])
    (by norm_num [rowMass,Next431RowsValues49.row_198])
end
end Section4.Next431Rows49
