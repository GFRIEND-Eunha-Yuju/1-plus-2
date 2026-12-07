import Section4.Next431RowsValues51
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows51
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource51 Next431MiddleNumeric51

theorem bound_51_52_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 51 52 ≤ ((605037993814026223:ℝ)/50000000000000000000)+25374677723/w+12057306607697/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues51.gap_220,Next431Gap51.S]
  have hm : windowMass 51 52 ≤ (15052690708124362371312433:ℝ)/625000000000000000000000000 := by
    rw [show 51 = 52-1 by omega, mass_eq_oddBin 52 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_52 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 51 52 ≤ 15 := by
    rw [show 51 = 52-1 by omega, count_eq_oddBin 52 (by omega) (by omega), PlainFiniteMass76.count_52 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=51) (b:=52)
    (by omega) (by omega) 220 (by omega) hg ((15052690708124362371312433:ℝ)/625000000000000000000000000) 15
    ((605037993814026223:ℝ)/50000000000000000000) 25374677723 12057306607697 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_220,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_220,Next431RowsValues51.gap_220,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_220])

theorem bound_51_52_222 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 51 52 ≤ ((1209472208659999873:ℝ)/100000000000000000000)+30010013264/w+14136760905284/w^2 := by
  have hg : 0 ≤ rowGap 222 := by norm_num [rowGap,Next431RowsValues51.gap_222,Next431Gap51.S]
  have hm : windowMass 51 52 ≤ (15052690708124362371312433:ℝ)/625000000000000000000000000 := by
    rw [show 51 = 52-1 by omega, mass_eq_oddBin 52 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_52 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 51 52 ≤ 15 := by
    rw [show 51 = 52-1 by omega, count_eq_oddBin 52 (by omega) (by omega), PlainFiniteMass76.count_52 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=51) (b:=52)
    (by omega) (by omega) 222 (by omega) hg ((15052690708124362371312433:ℝ)/625000000000000000000000000) 15
    ((1209472208659999873:ℝ)/100000000000000000000) 30010013264 14136760905284 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_222,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_222,Next431RowsValues51.gap_222,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_222])

theorem bound_52_53_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 52 53 ≤ ((106144108128027059:ℝ)/12500000000000000000)+18745885533/w+8908055660616/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues51.gap_219,Next431Gap51.S]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 219 (by omega) hg ((168962811335824959887451047:ℝ)/10000000000000000000000000000) 12
    ((106144108128027059:ℝ)/12500000000000000000) 18745885533 8908055660616 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_219,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_219,Next431RowsValues51.gap_219,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_219])

theorem bound_52_53_221 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 52 53 ≤ ((424354367062928477:ℝ)/50000000000000000000)+22171692063/w+10444978002384/w^2 := by
  have hg : 0 ≤ rowGap 221 := by norm_num [rowGap,Next431RowsValues51.gap_221,Next431Gap51.S]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 221 (by omega) hg ((168962811335824959887451047:ℝ)/10000000000000000000000000000) 12
    ((424354367062928477:ℝ)/50000000000000000000) 22171692063 10444978002384 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_221,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_221,Next431RowsValues51.gap_221,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_221])

theorem bound_53_54_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 53 54 ≤ ((43881908572367117:ℝ)/5000000000000000000)+20191314869/w+9595559025247/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues51.gap_218,Next431Gap51.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 218 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((43881908572367117:ℝ)/5000000000000000000) 20191314869 9595559025247 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_218,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_218,Next431RowsValues51.gap_218,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_218])

theorem bound_53_54_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 53 54 ≤ ((27411143131507933:ℝ)/3125000000000000000)+23886452214/w+11253486167184/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues51.gap_220,Next431Gap51.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 220 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((27411143131507933:ℝ)/3125000000000000000) 23886452214 11253486167184 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_220,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_220,Next431RowsValues51.gap_220,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_220])

theorem bound_54_55_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 54 55 ≤ ((55561446866297651:ℝ)/6250000000000000000)+21315911094/w+10130525685007/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues51.gap_217,Next431Gap51.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 217 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((55561446866297651:ℝ)/6250000000000000000) 21315911094 10130525685007 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_217,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_217,Next431RowsValues51.gap_217,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_217])

theorem bound_54_55_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 54 55 ≤ ((888472680140977727:ℝ)/100000000000000000000)+25209211810/w+11877407547487/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues51.gap_219,Next431Gap51.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 219 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((888472680140977727:ℝ)/100000000000000000000) 25209211810 11877407547487 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_219,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_219,Next431RowsValues51.gap_219,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_219])

theorem bound_55_56_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 55 56 ≤ ((488324314675873991:ℝ)/50000000000000000000)+24615271414/w+11699149207209/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues51.gap_216,Next431Gap51.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 216 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((488324314675873991:ℝ)/50000000000000000000) 24615271414 11699149207209 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_216,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_216,Next431RowsValues51.gap_216,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_216])

theorem bound_55_56_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 55 56 ≤ ((195212626187385317:ℝ)/20000000000000000000)+29092522293/w+13707941464638/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues51.gap_218,Next431Gap51.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 218 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((195212626187385317:ℝ)/20000000000000000000) 29092522293 13707941464638 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_218,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_218,Next431RowsValues51.gap_218,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_218])

theorem bound_56_57_215 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 56 57 ≤ ((430570021469664833:ℝ)/50000000000000000000)+22733308217/w+10805251618832/w^2 := by
  have hg : 0 ≤ rowGap 215 := by norm_num [rowGap,Next431RowsValues51.gap_215,Next431Gap51.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 215 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((430570021469664833:ℝ)/50000000000000000000) 22733308217 10805251618832 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_215,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_215,Next431RowsValues51.gap_215,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_215])

theorem bound_56_57_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 56 57 ≤ ((860599054599742159:ℝ)/100000000000000000000)+26873789956/w+12663157106259/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues51.gap_217,Next431Gap51.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 217 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((860599054599742159:ℝ)/100000000000000000000) 26873789956 12663157106259 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_217,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_217,Next431RowsValues51.gap_217,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_217])

theorem bound_57_58_214 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 57 58 ≤ ((728596060909178469:ℝ)/100000000000000000000)+19956363927/w+9485699123426/w^2 := by
  have hg : 0 ≤ rowGap 214 := by norm_num [rowGap,Next431RowsValues51.gap_214,Next431Gap51.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 214 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((728596060909178469:ℝ)/100000000000000000000) 19956363927 9485699123426 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_214,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_214,Next431RowsValues51.gap_214,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_214])

theorem bound_57_58_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 57 58 ≤ ((91014692668646809:ℝ)/12500000000000000000)+23585409605/w+11114191746849/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues51.gap_216,Next431Gap51.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 216 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((91014692668646809:ℝ)/12500000000000000000) 23585409605 11114191746849 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_216,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_216,Next431RowsValues51.gap_216,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_216])

theorem bound_58_59_213 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 58 59 ≤ ((236312372145374117:ℝ)/25000000000000000000)+27181811602/w+12920503947449/w^2 := by
  have hg : 0 ≤ rowGap 213 := by norm_num [rowGap,Next431RowsValues51.gap_213,Next431Gap51.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 213 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((236312372145374117:ℝ)/25000000000000000000) 27181811602 12920503947449 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_213,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_213,Next431RowsValues51.gap_213,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_213])
end
end Section4.Next431Rows51
