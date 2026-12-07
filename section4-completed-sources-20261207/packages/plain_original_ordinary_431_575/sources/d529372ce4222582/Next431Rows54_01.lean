import Section4.Next431RowsValues54
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows54
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource54 Next431MiddleNumeric54

theorem bound_54_55_232 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 54 55 ≤ ((888823411848625721:ℝ)/100000000000000000000)+132973297636/w+76990105131928/w^2 := by
  have hg : 0 ≤ rowGap 232 := by norm_num [rowGap,Next431RowsValues54.gap_232,Next431Gap54.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 232 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((888823411848625721:ℝ)/100000000000000000000) 132973297636 76990105131928 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_232,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_232,Next431RowsValues54.gap_232,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_232])

theorem bound_54_55_233 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 54 55 ≤ ((888583655158046319:ℝ)/100000000000000000000)+145080289020/w+83660663567864/w^2 := by
  have hg : 0 ≤ rowGap 233 := by norm_num [rowGap,Next431RowsValues54.gap_233,Next431Gap54.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 233 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((888583655158046319:ℝ)/100000000000000000000) 145080289020 83660663567864 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_233,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_233,Next431RowsValues54.gap_233,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_233])

theorem bound_54_55_235 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 54 55 ≤ ((888133707460143003:ℝ)/100000000000000000000)+172751314154/w+98819789776734/w^2 := by
  have hg : 0 ≤ rowGap 235 := by norm_num [rowGap,Next431RowsValues54.gap_235,Next431Gap54.S]
  have hm : windowMass 54 55 ≤ (35357318573591252678367669:ℝ)/2000000000000000000000000000 := by
    rw [show 54 = 55-1 by omega, mass_eq_oddBin 55 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_55 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 54 55 ≤ 16 := by
    rw [show 54 = 55-1 by omega, count_eq_oddBin 55 (by omega) (by omega), PlainFiniteMass76.count_55 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=54) (b:=55)
    (by omega) (by omega) 235 (by omega) hg ((35357318573591252678367669:ℝ)/2000000000000000000000000000) 16
    ((888133707460143003:ℝ)/100000000000000000000) 172751314154 98819789776734 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_235,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_235,Next431RowsValues54.gap_235,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_235])

theorem bound_55_56_231 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 55 56 ≤ ((488225594748909851:ℝ)/50000000000000000000)+152852816775/w+88503506261551/w^2 := by
  have hg : 0 ≤ rowGap 231 := by norm_num [rowGap,Next431RowsValues54.gap_231,Next431Gap54.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 231 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((488225594748909851:ℝ)/50000000000000000000) 152852816775 88503506261551 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_231,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_231,Next431RowsValues54.gap_231,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_231])

theorem bound_55_56_232 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 55 56 ≤ ((48808692281398911:ℝ)/5000000000000000000)+166886261830/w+96237631414910/w^2 := by
  have hg : 0 ≤ rowGap 232 := by norm_num [rowGap,Next431RowsValues54.gap_232,Next431Gap54.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 232 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((48808692281398911:ℝ)/5000000000000000000) 166886261830 96237631414910 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_232,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_232,Next431RowsValues54.gap_232,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_232])

theorem bound_55_56_234 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 55 56 ≤ ((487829077732714599:ℝ)/50000000000000000000)+198673493852/w+113650548496721/w^2 := by
  have hg : 0 ≤ rowGap 234 := by norm_num [rowGap,Next431RowsValues54.gap_234,Next431Gap54.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 234 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((487829077732714599:ℝ)/50000000000000000000) 198673493852 113650548496721 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_234,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_234,Next431RowsValues54.gap_234,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_234])

theorem bound_56_57_230 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 56 57 ≤ ((172189032080901969:ℝ)/20000000000000000000)+140515005638/w+81363611099539/w^2 := by
  have hg : 0 ≤ rowGap 230 := by norm_num [rowGap,Next431RowsValues54.gap_230,Next431Gap54.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 230 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((172189032080901969:ℝ)/20000000000000000000) 140515005638 81363611099539 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_230,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_230,Next431RowsValues54.gap_230,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_230])

theorem bound_56_57_231 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 56 57 ≤ ((860688880430185313:ℝ)/100000000000000000000)+153468641042/w+88503506261551/w^2 := by
  have hg : 0 ≤ rowGap 231 := by norm_num [rowGap,Next431RowsValues54.gap_231,Next431Gap54.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 231 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((860688880430185313:ℝ)/100000000000000000000) 153468641042 88503506261551 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_231,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_231,Next431RowsValues54.gap_231,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_231])

theorem bound_56_57_233 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 56 57 ≤ ((860212315252062817:ℝ)/100000000000000000000)+182805678390/w+104575829459830/w^2 := by
  have hg : 0 ≤ rowGap 233 := by norm_num [rowGap,Next431RowsValues54.gap_233,Next431Gap54.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 233 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((860212315252062817:ℝ)/100000000000000000000) 182805678390 104575829459830 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_233,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_233,Next431RowsValues54.gap_233,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_233])

theorem bound_57_58_229 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 57 58 ≤ ((182103450832615427:ℝ)/25000000000000000000)+122695345995/w+71049038783469/w^2 := by
  have hg : 0 ≤ rowGap 229 := by norm_num [rowGap,Next431RowsValues54.gap_229,Next431Gap54.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 229 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((182103450832615427:ℝ)/25000000000000000000) 122695345995 71049038783469 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_229,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_229,Next431RowsValues54.gap_229,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_229])

theorem bound_57_58_230 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 57 58 ≤ ((728187106194151349:ℝ)/100000000000000000000)+134027091695/w+77295430544562/w^2 := by
  have hg : 0 ≤ rowGap 230 := by norm_num [rowGap,Next431RowsValues54.gap_230,Next431Gap54.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 230 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((728187106194151349:ℝ)/100000000000000000000) 134027091695 77295430544562 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_230,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_230,Next431RowsValues54.gap_230,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_230])

theorem bound_57_58_232 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 57 58 ≤ ((727763577449329241:ℝ)/100000000000000000000)+159814264331/w+91425749844164/w^2 := by
  have hg : 0 ≤ rowGap 232 := by norm_num [rowGap,Next431RowsValues54.gap_232,Next431Gap54.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 232 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((727763577449329241:ℝ)/100000000000000000000) 159814264331 91425749844164 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_232,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_232,Next431RowsValues54.gap_232,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_232])

theorem bound_58_59_228 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 58 59 ≤ ((944989530935728439:ℝ)/100000000000000000000)+166207498834/w+96250930933529/w^2 := by
  have hg : 0 ≤ rowGap 228 := by norm_num [rowGap,Next431RowsValues54.gap_228,Next431Gap54.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 228 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((944989530935728439:ℝ)/100000000000000000000) 166207498834 96250930933529 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_228,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_228,Next431RowsValues54.gap_228,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_228])

theorem bound_58_59_229 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 58 59 ≤ ((59042679870309271:ℝ)/6250000000000000000)+181542743420/w+104703846628270/w^2 := by
  have hg : 0 ≤ rowGap 229 := by norm_num [rowGap,Next431RowsValues54.gap_229,Next431Gap54.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 229 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((59042679870309271:ℝ)/6250000000000000000) 181542743420 104703846628270 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_229,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_229,Next431RowsValues54.gap_229,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_229])

theorem bound_58_59_231 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 58 59 ≤ ((118013469321293577:ℝ)/12500000000000000000)+216580405407/w+123904908766171/w^2 := by
  have hg : 0 ≤ rowGap 231 := by norm_num [rowGap,Next431RowsValues54.gap_231,Next431Gap54.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 231 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((118013469321293577:ℝ)/12500000000000000000) 216580405407 123904908766171 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_231,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_231,Next431RowsValues54.gap_231,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_231])
end
end Section4.Next431Rows54
