import Section4.Next361RowsValues48
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next361Rows48
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next361MiddleSource48 Next361MiddleNumeric48

theorem bound_48_49 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 48 49 ≤ ((130776452679488299:ℝ)/12500000000000000000)+3547917750/w+1425010907213/w^2 := by
  have hg : 0 ≤ rowGap 209 := by norm_num [rowGap,Next361RowsValues48.gap_209,Next361Gap48.S]
  have hm : windowMass 48 49 ≤ (104176736279544183108351857:ℝ)/5000000000000000000000000000 := by
    rw [show 48 = 49-1 by omega, mass_eq_oddBin 49 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_49 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 48 49 ≤ 9 := by
    rw [show 48 = 49-1 by omega, count_eq_oddBin 49 (by omega) (by omega), PlainFiniteMass76.count_49 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=48) (b:=49)
    (by omega) (by omega) 209 (by omega) hg ((104176736279544183108351857:ℝ)/5000000000000000000000000000) 9
    ((130776452679488299:ℝ)/12500000000000000000) 3547917750 1425010907213 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_209,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_209,Next361RowsValues48.gap_209,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_209])

theorem bound_49_50 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 49 50 ≤ ((117047033212963801:ℝ)/12500000000000000000)+3298806757/w+1324934238539/w^2 := by
  have hg : 0 ≤ rowGap 208 := by norm_num [rowGap,Next361RowsValues48.gap_208,Next361Gap48.S]
  have hm : windowMass 49 50 ≤ (37286771194506689304718447:ℝ)/2000000000000000000000000000 := by
    rw [show 49 = 50-1 by omega, mass_eq_oddBin 50 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_50 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 49 50 ≤ 9 := by
    rw [show 49 = 50-1 by omega, count_eq_oddBin 50 (by omega) (by omega), PlainFiniteMass76.count_50 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=49) (b:=50)
    (by omega) (by omega) 208 (by omega) hg ((37286771194506689304718447:ℝ)/2000000000000000000000000000) 9
    ((117047033212963801:ℝ)/12500000000000000000) 3298806757 1324934238539 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_208,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_208,Next361RowsValues48.gap_208,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_208])

theorem bound_50_51 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 50 51 ≤ ((410727919375309467:ℝ)/50000000000000000000)+3069155153/w+1232649138120/w^2 := by
  have hg : 0 ≤ rowGap 207 := by norm_num [rowGap,Next361RowsValues48.gap_207,Next361Gap48.S]
  have hm : windowMass 50 51 ≤ (40877801141700859199594019:ℝ)/2500000000000000000000000000 := by
    rw [show 50 = 51-1 by omega, mass_eq_oddBin 51 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_51 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 50 51 ≤ 9 := by
    rw [show 50 = 51-1 by omega, count_eq_oddBin 51 (by omega) (by omega), PlainFiniteMass76.count_51 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=50) (b:=51)
    (by omega) (by omega) 207 (by omega) hg ((40877801141700859199594019:ℝ)/2500000000000000000000000000) 9
    ((410727919375309467:ℝ)/50000000000000000000) 3069155153 1232649138120 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_207,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_207,Next361RowsValues48.gap_207,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_207])

theorem bound_51_52 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 51 52 ≤ ((605142415387175293:ℝ)/50000000000000000000)+4758618156/w+1911095277721/w^2 := by
  have hg : 0 ≤ rowGap 206 := by norm_num [rowGap,Next361RowsValues48.gap_206,Next361Gap48.S]
  have hm : windowMass 51 52 ≤ (15052690708124362371312433:ℝ)/625000000000000000000000000 := by
    rw [show 51 = 52-1 by omega, mass_eq_oddBin 52 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_52 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 51 52 ≤ 15 := by
    rw [show 51 = 52-1 by omega, count_eq_oddBin 52 (by omega) (by omega), PlainFiniteMass76.count_52 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=51) (b:=52)
    (by omega) (by omega) 206 (by omega) hg ((15052690708124362371312433:ℝ)/625000000000000000000000000) 15
    ((605142415387175293:ℝ)/50000000000000000000) 4758618156 1911095277721 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_206,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_206,Next361RowsValues48.gap_206,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_206])

theorem bound_52_53 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 52 53 ≤ ((849313025113571859:ℝ)/100000000000000000000)+3540457609/w+1421800991561/w^2 := by
  have hg : 0 ≤ rowGap 205 := by norm_num [rowGap,Next361RowsValues48.gap_205,Next361Gap48.S]
  have hm : windowMass 52 53 ≤ (168962811335824959887451047:ℝ)/10000000000000000000000000000 := by
    rw [show 52 = 53-1 by omega, mass_eq_oddBin 53 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_53 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 52 53 ≤ 12 := by
    rw [show 52 = 53-1 by omega, count_eq_oddBin 53 (by omega) (by omega), PlainFiniteMass76.count_53 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=52) (b:=53)
    (by omega) (by omega) 205 (by omega) hg ((168962811335824959887451047:ℝ)/10000000000000000000000000000) 12
    ((849313025113571859:ℝ)/100000000000000000000) 3540457609 1421800991561 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_205,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_205,Next361RowsValues48.gap_205,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_205])

theorem bound_53_54 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 53 54 ≤ ((877815385624621033:ℝ)/100000000000000000000)+3845558066/w+1544178509777/w^2 := by
  have hg : 0 ≤ rowGap 204 := by norm_num [rowGap,Next361RowsValues48.gap_204,Next361Gap48.S]
  have hm : windowMass 53 54 ≤ (174581653905581023613540729:ℝ)/10000000000000000000000000000 := by
    rw [show 53 = 54-1 by omega, mass_eq_oddBin 54 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_54 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 53 54 ≤ 14 := by
    rw [show 53 = 54-1 by omega, count_eq_oddBin 54 (by omega) (by omega), PlainFiniteMass76.count_54 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=53) (b:=54)
    (by omega) (by omega) 204 (by omega) hg ((174581653905581023613540729:ℝ)/10000000000000000000000000000) 14
    ((877815385624621033:ℝ)/100000000000000000000) 3845558066 1544178509777 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_204,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_204,Next361RowsValues48.gap_204,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_204])

theorem bound_54_55 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 54 55 ≤ ((222295955344521661:ℝ)/25000000000000000000)+4082483261/w+1639233007586/w^2 := by
  have hg : 0 ≤ rowGap 203 := by norm_num [rowGap,Next361RowsValues48.gap_203,Next361Gap48.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 203 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((222295955344521661:ℝ)/25000000000000000000) 4082483261 1639233007586 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_203,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_203,Next361RowsValues48.gap_203,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_203])

theorem bound_55_56 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 55 56 ≤ ((976895322719810469:ℝ)/100000000000000000000)+4739939607/w+1903092704360/w^2 := by
  have hg : 0 ≤ rowGap 202 := by norm_num [rowGap,Next361RowsValues48.gap_202,Next361Gap48.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 202 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((976895322719810469:ℝ)/100000000000000000000) 4739939607 1903092704360 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_202,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_202,Next361RowsValues48.gap_202,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_202])

theorem bound_56_57 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 56 57 ≤ ((861380811269272639:ℝ)/100000000000000000000)+4403436422/w+1767831510937/w^2 := by
  have hg : 0 ≤ rowGap 201 := by norm_num [rowGap,Next361RowsValues48.gap_201,Next361Gap48.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 201 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((861380811269272639:ℝ)/100000000000000000000) 4403436422 1767831510937 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_201,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_201,Next361RowsValues48.gap_201,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_201])

theorem bound_57_58 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 57 58 ≤ ((364413281408830563:ℝ)/50000000000000000000)+3879939124/w+1557574644851/w^2 := by
  have hg : 0 ≤ rowGap 200 := by norm_num [rowGap,Next361RowsValues48.gap_200,Next361Gap48.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 200 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((364413281408830563:ℝ)/50000000000000000000) 3879939124 1557574644851 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_200,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_200,Next361RowsValues48.gap_200,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_200])

theorem bound_58_59 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 58 59 ≤ ((236396395968475881:ℝ)/25000000000000000000)+5305093685/w+2129513453791/w^2 := by
  have hg : 0 ≤ rowGap 199 := by norm_num [rowGap,Next361RowsValues48.gap_199,Next361Gap48.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 199 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((236396395968475881:ℝ)/25000000000000000000) 5305093685 2129513453791 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_199,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_199,Next361RowsValues48.gap_199,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_199])

theorem bound_59_60 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 59 60 ≤ ((864891436810001911:ℝ)/100000000000000000000)+5100786066/w+2047291117046/w^2 := by
  have hg : 0 ≤ rowGap 198 := by norm_num [rowGap,Next361RowsValues48.gap_198,Next361Gap48.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 198 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((864891436810001911:ℝ)/100000000000000000000) 5100786066 2047291117046 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_198,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_198,Next361RowsValues48.gap_198,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_198])

theorem bound_60_61 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 60 61 ≤ ((196015380881227453:ℝ)/25000000000000000000)+4891062437/w+1962948306534/w^2 := by
  have hg : 0 ≤ rowGap 197 := by norm_num [rowGap,Next361RowsValues48.gap_197,Next361Gap48.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 197 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((196015380881227453:ℝ)/25000000000000000000) 4891062437 1962948306534 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_197,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_197,Next361RowsValues48.gap_197,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_197])

theorem bound_61_62 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 61 62 ≤ ((809910388372733727:ℝ)/100000000000000000000)+5293973782/w+2124425765349/w^2 := by
  have hg : 0 ≤ rowGap 196 := by norm_num [rowGap,Next361RowsValues48.gap_196,Next361Gap48.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 196 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((809910388372733727:ℝ)/100000000000000000000) 5293973782 2124425765349 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_196,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_196,Next361RowsValues48.gap_196,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_196])

theorem bound_62_63 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (261/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 48 62 63 ≤ ((94927258044662641:ℝ)/12500000000000000000)+5197440885/w+2085405195825/w^2 := by
  have hg : 0 ≤ rowGap 195 := by norm_num [rowGap,Next361RowsValues48.gap_195,Next361Gap48.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next361Scaled48.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 195 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((94927258044662641:ℝ)/12500000000000000000) 5197440885 2085405195825 hm hc
    (by norm_num [rowGap,Next361RowsValues48.gap_195,Next361Gap48.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next361RowsValues48.row_195,Next361RowsValues48.gap_195,Next361Gap48.S])
    (by norm_num [rowMass,Next361RowsValues48.row_195])
end
end Section4.Next361Rows48
