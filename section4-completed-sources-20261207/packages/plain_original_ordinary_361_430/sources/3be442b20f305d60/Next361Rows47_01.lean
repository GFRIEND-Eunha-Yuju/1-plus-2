import Section4.Next361RowsValues47
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Rows47
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next361MiddleSource47 Next361MiddleNumeric47

theorem bound_47_48 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 47 48 ≤ ((1058216437269531251:ℝ)/100000000000000000000)+1867797364/w+716599752759/w^2 := by
  have hg : 0 ≤ rowGap 205 := by norm_num [rowGap,Next361RowsValues47.gap_205,Next361Gap47.S]
  have hm : windowMass 47 48 ≤ (210795843750591530765821679:ℝ)/10000000000000000000000000000 := by
    rw [show 47 = 48-1 by omega, mass_eq_oddBin 48 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_48 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 47 48 ≤ 8 := by
    rw [show 47 = 48-1 by omega, count_eq_oddBin 48 (by omega) (by omega), PlainFiniteMass76.count_48 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=47) (b:=48)
    (by omega) (by omega) 205 (by omega) hg ((210795843750591530765821679:ℝ)/10000000000000000000000000000) 8
    ((1058216437269531251:ℝ)/100000000000000000000) 1867797364 716599752759 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_205,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_205,Next361RowsValues47.gap_205,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_205])

theorem bound_48_49 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 48 49 ≤ ((523101966209697029:ℝ)/50000000000000000000)+1958031784/w+751177138997/w^2 := by
  have hg : 0 ≤ rowGap 204 := by norm_num [rowGap,Next361RowsValues47.gap_204,Next361Gap47.S]
  have hm : windowMass 48 49 ≤ (104176736279544183108351857:ℝ)/5000000000000000000000000000 := by
    rw [show 48 = 49-1 by omega, mass_eq_oddBin 49 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_49 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 48 49 ≤ 9 := by
    rw [show 48 = 49-1 by omega, count_eq_oddBin 49 (by omega) (by omega), PlainFiniteMass76.count_49 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=48) (b:=49)
    (by omega) (by omega) 204 (by omega) hg ((104176736279544183108351857:ℝ)/5000000000000000000000000000) 9
    ((523101966209697029:ℝ)/50000000000000000000) 1958031784 751177138997 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_204,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_204,Next361RowsValues47.gap_204,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_204])

theorem bound_49_50 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 49 50 ≤ ((93613910466148097:ℝ)/10000000000000000000)+1967211284/w+751177138997/w^2 := by
  have hg : 0 ≤ rowGap 204 := by norm_num [rowGap,Next361RowsValues47.gap_204,Next361Gap47.S]
  have hm : windowMass 49 50 ≤ (37286771194506689304718447:ℝ)/2000000000000000000000000000 := by
    rw [show 49 = 50-1 by omega, mass_eq_oddBin 50 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_50 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 49 50 ≤ 9 := by
    rw [show 49 = 50-1 by omega, count_eq_oddBin 50 (by omega) (by omega), PlainFiniteMass76.count_50 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=49) (b:=50)
    (by omega) (by omega) 204 (by omega) hg ((37286771194506689304718447:ℝ)/2000000000000000000000000000) 9
    ((93613910466148097:ℝ)/10000000000000000000) 1967211284 751177138997 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_204,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_204,Next361RowsValues47.gap_204,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_204])

theorem bound_50_51 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 50 51 ≤ ((164292139703073603:ℝ)/20000000000000000000)+1699447464/w+651879507180/w^2 := by
  have hg : 0 ≤ rowGap 202 := by norm_num [rowGap,Next361RowsValues47.gap_202,Next361Gap47.S]
  have hm : windowMass 50 51 ≤ (40877801141700859199594019:ℝ)/2500000000000000000000000000 := by
    rw [show 50 = 51-1 by omega, mass_eq_oddBin 51 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_51 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 50 51 ≤ 9 := by
    rw [show 50 = 51-1 by omega, count_eq_oddBin 51 (by omega) (by omega), PlainFiniteMass76.count_51 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=50) (b:=51)
    (by omega) (by omega) 202 (by omega) hg ((40877801141700859199594019:ℝ)/2500000000000000000000000000) 9
    ((164292139703073603:ℝ)/20000000000000000000) 1699447464 651879507180 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_202,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_202,Next361RowsValues47.gap_202,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_202])

theorem bound_51_52 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 51 52 ≤ ((60515538440973787:ℝ)/5000000000000000000)+2633262275/w+1010029428583/w^2 := by
  have hg : 0 ≤ rowGap 201 := by norm_num [rowGap,Next361RowsValues47.gap_201,Next361Gap47.S]
  have hm : windowMass 51 52 ≤ (15052690708124362371312433:ℝ)/625000000000000000000000000 := by
    rw [show 51 = 52-1 by omega, mass_eq_oddBin 52 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_52 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 51 52 ≤ 15 := by
    rw [show 51 = 52-1 by omega, count_eq_oddBin 52 (by omega) (by omega), PlainFiniteMass76.count_52 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=51) (b:=52)
    (by omega) (by omega) 201 (by omega) hg ((15052690708124362371312433:ℝ)/625000000000000000000000000) 15
    ((60515538440973787:ℝ)/5000000000000000000) 2633262275 1010029428583 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_201,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_201,Next361RowsValues47.gap_201,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_201])

theorem bound_52_53 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 52 53 ≤ ((849339305597438107:ℝ)/100000000000000000000)+1962033432/w+752492402273/w^2 := by
  have hg : 0 ≤ rowGap 200 := by norm_num [rowGap,Next361RowsValues47.gap_200,Next361Gap47.S]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 200 (by omega) hg ((168962811335824959887451047:ℝ)/10000000000000000000000000000) 12
    ((849339305597438107:ℝ)/100000000000000000000) 1962033432 752492402273 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_200,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_200,Next361RowsValues47.gap_200,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_200])

theorem bound_53_54 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 53 54 ≤ ((877862161795317023:ℝ)/100000000000000000000)+2126478428/w+815511202779/w^2 := by
  have hg : 0 ≤ rowGap 199 := by norm_num [rowGap,Next361RowsValues47.gap_199,Next361Gap47.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 199 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((877862161795317023:ℝ)/100000000000000000000) 2126478428 815511202779 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_199,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_199,Next361RowsValues47.gap_199,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_199])

theorem bound_54_55 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 54 55 ≤ ((13894486845054751:ℝ)/1562500000000000000)+2256796123/w+865433282546/w^2 := by
  have hg : 0 ≤ rowGap 198 := by norm_num [rowGap,Next361RowsValues47.gap_198,Next361Gap47.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 198 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((13894486845054751:ℝ)/1562500000000000000) 2256796123 865433282546 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_198,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_198,Next361RowsValues47.gap_198,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_198])

theorem bound_55_56 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 55 56 ≤ ((488487093453446349:ℝ)/50000000000000000000)+2625492578/w+1006691546635/w^2 := by
  have hg : 0 ≤ rowGap 197 := by norm_num [rowGap,Next361RowsValues47.gap_197,Next361Gap47.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 197 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((488487093453446349:ℝ)/50000000000000000000) 2625492578 1006691546635 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_197,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_197,Next361RowsValues47.gap_197,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_197])

theorem bound_56_57 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 56 57 ≤ ((430733657495877239:ℝ)/50000000000000000000)+2437812740/w+934643195420/w^2 := by
  have hg : 0 ≤ rowGap 196 := by norm_num [rowGap,Next361RowsValues47.gap_196,Next361Gap47.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 196 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((430733657495877239:ℝ)/50000000000000000000) 2437812740 934643195420 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_196,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_196,Next361RowsValues47.gap_196,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_196])

theorem bound_57_58 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 57 58 ≤ ((72891203163723287:ℝ)/10000000000000000000)+2149290381/w+823960733068/w^2 := by
  have hg : 0 ≤ rowGap 195 := by norm_num [rowGap,Next361RowsValues47.gap_195,Next361Gap47.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 195 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((72891203163723287:ℝ)/10000000000000000000) 2149290381 823960733068 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_195,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_195,Next361RowsValues47.gap_195,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_195])

theorem bound_58_59 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 58 59 ≤ ((472849180962724381:ℝ)/50000000000000000000)+2951092892/w+1131132425670/w^2 := by
  have hg : 0 ≤ rowGap 194 := by norm_num [rowGap,Next361RowsValues47.gap_194,Next361Gap47.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 194 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((472849180962724381:ℝ)/50000000000000000000) 2951092892 1131132425670 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_194,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_194,Next361RowsValues47.gap_194,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_194])

theorem bound_59_60 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 59 60 ≤ ((54063121109753137:ℝ)/6250000000000000000)+2838643837/w+1087901734768/w^2 := by
  have hg : 0 ≤ rowGap 193 := by norm_num [rowGap,Next361RowsValues47.gap_193,Next361Gap47.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 193 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((54063121109753137:ℝ)/6250000000000000000) 2838643837 1087901734768 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_193,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_193,Next361RowsValues47.gap_193,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_193])

theorem bound_60_61 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 60 61 ≤ ((784181194780921739:ℝ)/100000000000000000000)+2725848922/w+1044568028754/w^2 := by
  have hg : 0 ≤ rowGap 192 := by norm_num [rowGap,Next361RowsValues47.gap_192,Next361Gap47.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 192 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((784181194780921739:ℝ)/100000000000000000000) 2725848922 1044568028754 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_192,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_192,Next361RowsValues47.gap_192,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_192])

theorem bound_61_62 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1027/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 47 61 62 ≤ ((810033833087637631:ℝ)/100000000000000000000)+2963361332/w+1135359154822/w^2 := by
  have hg : 0 ≤ rowGap 191 := by norm_num [rowGap,Next361RowsValues47.gap_191,Next361Gap47.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next361Scaled47.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 191 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((810033833087637631:ℝ)/100000000000000000000) 2963361332 1135359154822 hm hc
    (by norm_num [rowGap,Next361RowsValues47.gap_191,Next361Gap47.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues47.row_191,Next361RowsValues47.gap_191,Next361Gap47.S])
    (by norm_num [rowMass,Next361RowsValues47.row_191])
end
end Section4.Next361Rows47
