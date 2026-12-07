import Section4.Next321RowsValues
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next321Rows
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational Next318MiddleWindows Next318MiddleSource
open PlainFoldTableCertificate Next318MiddleNumeric
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section

theorem bound_46_47 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 46 47 ≤ ((4461618315438553:ℝ)/500000000000000000)+859957571/w+315695936798/w^2 := by
  have hg : 0 ≤ rowGap 201 := by norm_num [rowGap,Next321RowsValues.gap_201,Next318Gap.S]
  have hm : windowMass 46 47 ≤ (88878480941116713667257011:ℝ)/5000000000000000000000000000 := by
    rw [show 46 = 47-1 by omega, mass_eq_oddBin 47 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_47 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 46 47 ≤ 6 := by
    rw [show 46 = 47-1 by omega, count_eq_oddBin 47 (by omega) (by omega), PlainFiniteMass76.count_47 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=46) (b:=47)
    (by omega) (by omega) 201 (by omega) hg ((88878480941116713667257011:ℝ)/5000000000000000000000000000) 6
    ((4461618315438553:ℝ)/500000000000000000) 859957571 315695936798 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_201,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_201,Next321RowsValues.gap_201,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_201])

theorem bound_47_48 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 47 48 ≤ ((1323046310255197:ℝ)/125000000000000000)+1067802784/w+391980518656/w^2 := by
  have hg : 0 ≤ rowGap 200 := by norm_num [rowGap,Next321RowsValues.gap_200,Next318Gap.S]
  have hm : windowMass 47 48 ≤ (210795843750591530765821679:ℝ)/10000000000000000000000000000 := by
    rw [show 47 = 48-1 by omega, mass_eq_oddBin 48 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_48 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 47 48 ≤ 8 := by
    rw [show 47 = 48-1 by omega, count_eq_oddBin 48 (by omega) (by omega), PlainFiniteMass76.count_48 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=47) (b:=48)
    (by omega) (by omega) 200 (by omega) hg ((210795843750591530765821679:ℝ)/10000000000000000000000000000) 8
    ((1323046310255197:ℝ)/125000000000000000) 1067802784 391980518656 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_200,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_200,Next321RowsValues.gap_200,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_200])

theorem bound_48_49 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 48 49 ≤ ((10464448569792121:ℝ)/1000000000000000000)+1119070966/w+410769250122/w^2 := by
  have hg : 0 ≤ rowGap 199 := by norm_num [rowGap,Next321RowsValues.gap_199,Next318Gap.S]
  have hm : windowMass 48 49 ≤ (104176736279544183108351857:ℝ)/5000000000000000000000000000 := by
    rw [show 48 = 49-1 by omega, mass_eq_oddBin 49 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_49 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 48 49 ≤ 9 := by
    rw [show 48 = 49-1 by omega, count_eq_oddBin 49 (by omega) (by omega), PlainFiniteMass76.count_49 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=48) (b:=49)
    (by omega) (by omega) 199 (by omega) hg ((104176736279544183108351857:ℝ)/5000000000000000000000000000) 9
    ((10464448569792121:ℝ)/1000000000000000000) 1119070966 410769250122 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_199,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_199,Next321RowsValues.gap_199,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_199])

theorem bound_49_50 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 49 50 ≤ ((468307517196867:ℝ)/50000000000000000)+1041098936/w+382125854499/w^2 := by
  have hg : 0 ≤ rowGap 198 := by norm_num [rowGap,Next321RowsValues.gap_198,Next318Gap.S]
  have hm : windowMass 49 50 ≤ (37286771194506689304718447:ℝ)/2000000000000000000000000000 := by
    rw [show 49 = 50-1 by omega, mass_eq_oddBin 50 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_50 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 49 50 ≤ 9 := by
    rw [show 49 = 50-1 by omega, count_eq_oddBin 50 (by omega) (by omega), PlainFiniteMass76.count_50 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=49) (b:=50)
    (by omega) (by omega) 198 (by omega) hg ((37286771194506689304718447:ℝ)/2000000000000000000000000000) 9
    ((468307517196867:ℝ)/50000000000000000) 1041098936 382125854499 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_198,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_198,Next321RowsValues.gap_198,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_198])

theorem bound_50_51 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 50 51 ≤ ((4108462477752829:ℝ)/500000000000000000)+969507132/w+355813755711/w^2 := by
  have hg : 0 ≤ rowGap 197 := by norm_num [rowGap,Next321RowsValues.gap_197,Next318Gap.S]
  have hm : windowMass 50 51 ≤ (40877801141700859199594019:ℝ)/2500000000000000000000000000 := by
    rw [show 50 = 51-1 by omega, mass_eq_oddBin 51 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_51 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 50 51 ≤ 9 := by
    rw [show 50 = 51-1 by omega, count_eq_oddBin 51 (by omega) (by omega), PlainFiniteMass76.count_51 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=50) (b:=51)
    (by omega) (by omega) 197 (by omega) hg ((40877801141700859199594019:ℝ)/2500000000000000000000000000) 9
    ((4108462477752829:ℝ)/500000000000000000) 969507132 355813755711 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_197,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_197,Next321RowsValues.gap_197,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_197])

theorem bound_51_52 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 51 52 ≤ ((6053362819913183:ℝ)/500000000000000000)+1506223850/w+552715087249/w^2 := by
  have hg : 0 ≤ rowGap 196 := by norm_num [rowGap,Next321RowsValues.gap_196,Next318Gap.S]
  have hm : windowMass 51 52 ≤ (15052690708124362371312433:ℝ)/625000000000000000000000000 := by
    rw [show 51 = 52-1 by omega, mass_eq_oddBin 52 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_52 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 51 52 ≤ 15 := by
    rw [show 51 = 52-1 by omega, count_eq_oddBin 52 (by omega) (by omega), PlainFiniteMass76.count_52 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=51) (b:=52)
    (by omega) (by omega) 196 (by omega) hg ((15052690708124362371312433:ℝ)/625000000000000000000000000) 15
    ((6053362819913183:ℝ)/500000000000000000) 1506223850 552715087249 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_196,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_196,Next321RowsValues.gap_196,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_196])

theorem bound_52_53 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 52 53 ≤ ((1062027006374021:ℝ)/125000000000000000)+1119724870/w+410856008071/w^2 := by
  have hg : 0 ≤ rowGap 195 := by norm_num [rowGap,Next321RowsValues.gap_195,Next318Gap.S]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 195 (by omega) hg ((168962811335824959887451047:ℝ)/10000000000000000000000000000) 12
    ((1062027006374021:ℝ)/125000000000000000) 1119724870 410856008071 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_195,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_195,Next321RowsValues.gap_195,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_195])

theorem bound_53_54 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 53 54 ≤ ((8781712887780803:ℝ)/1000000000000000000)+1215927890/w+446100971239/w^2 := by
  have hg : 0 ≤ rowGap 194 := by norm_num [rowGap,Next321RowsValues.gap_194,Next318Gap.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 194 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((8781712887780803:ℝ)/1000000000000000000) 1215927890 446100971239 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_194,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_194,Next321RowsValues.gap_194,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_194])

theorem bound_54_55 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 54 55 ≤ ((8895730716660837:ℝ)/1000000000000000000)+1295142785/w+475082476427/w^2 := by
  have hg : 0 ≤ rowGap 193 := by norm_num [rowGap,Next321RowsValues.gap_193,Next318Gap.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 193 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((8895730716660837:ℝ)/1000000000000000000) 1295142785 475082476427 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_193,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_193,Next321RowsValues.gap_193,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_193])

theorem bound_55_56 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 55 56 ≤ ((9773617791683911:ℝ)/1000000000000000000)+1506403201/w+552499490882/w^2 := by
  have hg : 0 ≤ rowGap 192 := by norm_num [rowGap,Next321RowsValues.gap_192,Next318Gap.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 192 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((9773617791683911:ℝ)/1000000000000000000) 1506403201 552499490882 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_192,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_192,Next321RowsValues.gap_192,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_192])

theorem bound_56_57 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 56 57 ≤ ((430911800023633:ℝ)/50000000000000000)+1403309287/w+514603567709/w^2 := by
  have hg : 0 ≤ rowGap 191 := by norm_num [rowGap,Next321RowsValues.gap_191,Next318Gap.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 191 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((430911800023633:ℝ)/50000000000000000) 1403309287 514603567709 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_191,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_191,Next321RowsValues.gap_191,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_191])

theorem bound_57_58 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 57 58 ≤ ((3646134182750339:ℝ)/500000000000000000)+1241081041/w+455039665011/w^2 := by
  have hg : 0 ≤ rowGap 190 := by norm_num [rowGap,Next321RowsValues.gap_190,Next318Gap.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 190 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((3646134182750339:ℝ)/500000000000000000) 1241081041 455039665011 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_190,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_190,Next321RowsValues.gap_190,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_190])

theorem bound_58_59 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 58 59 ≤ ((1182685252104787:ℝ)/125000000000000000)+1699888927/w+623189102836/w^2 := by
  have hg : 0 ≤ rowGap 189 := by norm_num [rowGap,Next321RowsValues.gap_189,Next318Gap.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 189 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((1182685252104787:ℝ)/125000000000000000) 1699888927 623189102836 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_189,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_189,Next321RowsValues.gap_189,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_189])

theorem bound_59_60 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ 63) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next318MiddleWindows.windowSum N 59 60 ≤ ((8654407364184573:ℝ)/1000000000000000000)+1639208014/w+600851754485/w^2 := by
  have hg : 0 ≤ rowGap 188 := by norm_num [rowGap,Next321RowsValues.gap_188,Next318Gap.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next321Scaled.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 188 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((8654407364184573:ℝ)/1000000000000000000) 1639208014 600851754485 hm hc
    (by norm_num [rowGap,Next321RowsValues.gap_188,Next318Gap.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next321RowsValues.row_188,Next321RowsValues.gap_188,Next318Gap.S])
    (by norm_num [rowMass,Next321RowsValues.row_188])
end
end Section4.Next321Rows
