import Section4.Next431RowsValues50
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

theorem bound_50_51_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 50 51 ≤ ((102666199128577787:ℝ)/12500000000000000000)+10083722114/w+4530607473955/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues50.gap_217,Next431Gap50.S]
  have hm : windowMass 50 51 ≤ (40877801141700859199594019:ℝ)/2500000000000000000000000000 := by
    rw [show 50 = 51-1 by omega, mass_eq_oddBin 51 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_51 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 50 51 ≤ 9 := by
    rw [show 50 = 51-1 by omega, count_eq_oddBin 51 (by omega) (by omega), PlainFiniteMass76.count_51 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=50) (b:=51)
    (by omega) (by omega) 217 (by omega) hg ((40877801141700859199594019:ℝ)/2500000000000000000000000000) 9
    ((102666199128577787:ℝ)/12500000000000000000) 10083722114 4530607473955 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_217,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_217,Next431RowsValues50.gap_217,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_217])

theorem bound_51_52_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 51 52 ≤ ((302521960887045931:ℝ)/25000000000000000000)+15539742304/w+6982404325744/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues50.gap_216,Next431Gap50.S]
  have hm : windowMass 51 52 ≤ (15052690708124362371312433:ℝ)/625000000000000000000000000 := by
    rw [show 51 = 52-1 by omega, mass_eq_oddBin 52 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_52 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 51 52 ≤ 15 := by
    rw [show 51 = 52-1 by omega, count_eq_oddBin 52 (by omega) (by omega), PlainFiniteMass76.count_52 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=51) (b:=52)
    (by omega) (by omega) 216 (by omega) hg ((15052690708124362371312433:ℝ)/625000000000000000000000000) 15
    ((302521960887045931:ℝ)/25000000000000000000) 15539742304 6982404325744 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_216,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_216,Next431RowsValues50.gap_216,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_216])

theorem bound_52_53_215 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 52 53 ≤ ((212290948340231773:ℝ)/25000000000000000000)+11501816714/w+5168294085031/w^2 := by
  have hg : 0 ≤ rowGap 215 := by norm_num [rowGap,Next431RowsValues50.gap_215,Next431Gap50.S]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 215 (by omega) hg ((168962811335824959887451047:ℝ)/10000000000000000000000000000) 12
    ((212290948340231773:ℝ)/25000000000000000000) 11501816714 5168294085031 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_215,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_215,Next431RowsValues50.gap_215,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_215])

theorem bound_53_54_214 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 53 54 ≤ ((877653700660445271:ℝ)/100000000000000000000)+12407340901/w+5575479998917/w^2 := by
  have hg : 0 ≤ rowGap 214 := by norm_num [rowGap,Next431RowsValues50.gap_214,Next431Gap50.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 214 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((877653700660445271:ℝ)/100000000000000000000) 12407340901 5575479998917 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_214,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_214,Next431RowsValues50.gap_214,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_214])

theorem bound_54_55_213 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 54 55 ≤ ((222251056575971199:ℝ)/25000000000000000000)+13113729089/w+5893159821746/w^2 := by
  have hg : 0 ≤ rowGap 213 := by norm_num [rowGap,Next431RowsValues50.gap_213,Next431Gap50.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 213 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((222251056575971199:ℝ)/25000000000000000000) 13113729089 5893159821746 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_213,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_213,Next431RowsValues50.gap_213,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_213])

theorem bound_55_56_212 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 55 56 ≤ ((122084348203534431:ℝ)/12500000000000000000)+15175325155/w+6819792730948/w^2 := by
  have hg : 0 ≤ rowGap 212 := by norm_num [rowGap,Next431RowsValues50.gap_212,Next431Gap50.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 212 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((122084348203534431:ℝ)/12500000000000000000) 15175325155 6819792730948 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_212,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_212,Next431RowsValues50.gap_212,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_212])

theorem bound_56_57_211 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 56 57 ≤ ((861165754476481087:ℝ)/100000000000000000000)+14047169021/w+6312894459402/w^2 := by
  have hg : 0 ≤ rowGap 211 := by norm_num [rowGap,Next431RowsValues50.gap_211,Next431Gap50.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 211 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((861165754476481087:ℝ)/100000000000000000000) 14047169021 6312894459402 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_211,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_211,Next431RowsValues50.gap_211,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_211])

theorem bound_57_58_210 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 57 58 ≤ ((728620510336661789:ℝ)/100000000000000000000)+12357955341/w+5553748467844/w^2 := by
  have hg : 0 ≤ rowGap 210 := by norm_num [rowGap,Next431RowsValues50.gap_210,Next431Gap50.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 210 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((728620510336661789:ℝ)/100000000000000000000) 12357955341 5553748467844 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_210,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_210,Next431RowsValues50.gap_210,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_210])

theorem bound_58_59_209 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 58 59 ≤ ((236320583818010467:ℝ)/25000000000000000000)+16880731648/w+7586118678802/w^2 := by
  have hg : 0 ≤ rowGap 209 := by norm_num [rowGap,Next431RowsValues50.gap_209,Next431Gap50.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 209 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((236320583818010467:ℝ)/25000000000000000000) 16880731648 7586118678802 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_209,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_209,Next431RowsValues50.gap_209,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_209])

theorem bound_59_60_208 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 59 60 ≤ ((864580017755317857:ℝ)/100000000000000000000)+16209326814/w+7284085919484/w^2 := by
  have hg : 0 ≤ rowGap 208 := by norm_num [rowGap,Next431RowsValues50.gap_208,Next431Gap50.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 208 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((864580017755317857:ℝ)/100000000000000000000) 16209326814 7284085919484 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_208,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_208,Next431RowsValues50.gap_208,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_208])

theorem bound_60_61_207 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 60 61 ≤ ((195935692066957359:ℝ)/25000000000000000000)+15543960975/w+6984738066238/w^2 := by
  have hg : 0 ≤ rowGap 207 := by norm_num [rowGap,Next431RowsValues50.gap_207,Next431Gap50.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 207 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((195935692066957359:ℝ)/25000000000000000000) 15543960975 6984738066238 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_207,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_207,Next431RowsValues50.gap_207,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_207])

theorem bound_61_62_206 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 61 62 ≤ ((101192467618946121:ℝ)/12500000000000000000)+16831309986/w+7562547086565/w^2 := by
  have hg : 0 ≤ rowGap 206 := by norm_num [rowGap,Next431RowsValues50.gap_206,Next431Gap50.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 206 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((101192467618946121:ℝ)/12500000000000000000) 16831309986 7562547086565 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_206,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_206,Next431RowsValues50.gap_206,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_206])

theorem bound_62_63_205 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 62 63 ≤ ((37952010642457247:ℝ)/5000000000000000000)+16484506897/w+7406265119349/w^2 := by
  have hg : 0 ≤ rowGap 205 := by norm_num [rowGap,Next431RowsValues50.gap_205,Next431Gap50.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 205 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((37952010642457247:ℝ)/5000000000000000000) 16484506897 7406265119349 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_205,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_205,Next431RowsValues50.gap_205,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_205])

theorem bound_63_64_203 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 63 64 ≤ ((43433725501647569:ℝ)/5000000000000000000)+18247197698/w+8233199861118/w^2 := by
  have hg : 0 ≤ rowGap 203 := by norm_num [rowGap,Next431RowsValues50.gap_203,Next431Gap50.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 203 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((43433725501647569:ℝ)/5000000000000000000) 18247197698 8233199861118 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_203,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_203,Next431RowsValues50.gap_203,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_203])

theorem bound_64_65_202 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (543/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 50 64 65 ≤ ((148846737587852587:ℝ)/20000000000000000000)+16529487545/w+7457666691367/w^2 := by
  have hg : 0 ≤ rowGap 202 := by norm_num [rowGap,Next431RowsValues50.gap_202,Next431Gap50.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled50.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 202 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((148846737587852587:ℝ)/20000000000000000000) 16529487545 7457666691367 hm hc
    (by norm_num [rowGap,Next431RowsValues50.gap_202,Next431Gap50.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues50.row_202,Next431RowsValues50.gap_202,Next431Gap50.S])
    (by norm_num [rowMass,Next431RowsValues50.row_202])
end
end Section4.Next431Rows50
