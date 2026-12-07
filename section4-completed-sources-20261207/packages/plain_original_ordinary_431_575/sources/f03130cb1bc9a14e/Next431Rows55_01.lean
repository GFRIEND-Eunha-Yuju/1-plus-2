import Section4.Next431RowsValues55
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows55
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource55 Next431MiddleNumeric55

theorem bound_55_56_236 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 55 56 ≤ ((976312450467204773:ℝ)/100000000000000000000)+278812659450/w+171647068455973/w^2 := by
  have hg : 0 ≤ rowGap 236 := by norm_num [rowGap,Next431RowsValues55.gap_236,Next431Gap55.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 236 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((976312450467204773:ℝ)/100000000000000000000) 278812659450 171647068455973 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_236,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_236,Next431RowsValues55.gap_236,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_236])

theorem bound_55_56_237 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 55 56 ≤ ((122005783386769993:ℝ)/12500000000000000000)+304624500784/w+186796307240453/w^2 := by
  have hg : 0 ≤ rowGap 237 := by norm_num [rowGap,Next431RowsValues55.gap_237,Next431Gap55.S]
  have hm : windowMass 55 56 ≤ (194160556433195626833077609:ℝ)/10000000000000000000000000000 := by
    rw [show 55 = 56-1 by omega, mass_eq_oddBin 56 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_56 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 55 56 ≤ 20 := by
    rw [show 55 = 56-1 by omega, count_eq_oddBin 56 (by omega) (by omega), PlainFiniteMass76.count_56 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=55) (b:=56)
    (by omega) (by omega) 237 (by omega) hg ((194160556433195626833077609:ℝ)/10000000000000000000000000000) 20
    ((122005783386769993:ℝ)/12500000000000000000) 304624500784 186796307240453 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_237,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_237,Next431RowsValues55.gap_237,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_237])

theorem bound_56_57_235 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 56 57 ≤ ((430405480192716559:ℝ)/50000000000000000000)+256224569112/w+157744772139379/w^2 := by
  have hg : 0 ≤ rowGap 235 := by norm_num [rowGap,Next431RowsValues55.gap_235,Next431Gap55.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 235 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((430405480192716559:ℝ)/50000000000000000000) 256224569112 157744772139379 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_235,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_235,Next431RowsValues55.gap_235,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_235])

theorem bound_56_57_236 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 56 57 ≤ ((430283294741454929:ℝ)/50000000000000000000)+279913356282/w+171647068455973/w^2 := by
  have hg : 0 ≤ rowGap 236 := by norm_num [rowGap,Next431RowsValues55.gap_236,Next431Gap55.S]
  have hm : windowMass 56 57 ≤ (34228404601797476574575129:ℝ)/2000000000000000000000000000 := by
    rw [show 56 = 57-1 by omega, mass_eq_oddBin 57 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_57 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 56 57 ≤ 20 := by
    rw [show 56 = 57-1 by omega, count_eq_oddBin 57 (by omega) (by omega), PlainFiniteMass76.count_57 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=56) (b:=57)
    (by omega) (by omega) 236 (by omega) hg ((34228404601797476574575129:ℝ)/2000000000000000000000000000) 20
    ((430283294741454929:ℝ)/50000000000000000000) 279913356282 171647068455973 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_236,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_236,Next431RowsValues55.gap_236,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_236])

theorem bound_57_58_234 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 57 58 ≤ ((364144015002811909:ℝ)/50000000000000000000)+223804952313/w+137788835851594/w^2 := by
  have hg : 0 ≤ rowGap 234 := by norm_num [rowGap,Next431RowsValues55.gap_234,Next431Gap55.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 234 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((364144015002811909:ℝ)/50000000000000000000) 223804952313 137788835851594 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_234,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_234,Next431RowsValues55.gap_234,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_234])

theorem bound_57_58_236 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 57 58 ≤ ((363933455522591589:ℝ)/50000000000000000000)+266963350458/w+163064715033174/w^2 := by
  have hg : 0 ≤ rowGap 236 := by norm_num [rowGap,Next431RowsValues55.gap_236,Next431Gap55.S]
  have hm : windowMass 57 58 ≤ (144751861343379682670987177:ℝ)/10000000000000000000000000000 := by
    rw [show 57 = 58-1 by omega, mass_eq_oddBin 58 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_58 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 57 58 ≤ 19 := by
    rw [show 57 = 58-1 by omega, count_eq_oddBin 58 (by omega) (by omega), PlainFiniteMass76.count_58 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=57) (b:=58)
    (by omega) (by omega) 236 (by omega) hg ((144751861343379682670987177:ℝ)/10000000000000000000000000000) 19
    ((363933455522591589:ℝ)/50000000000000000000) 266963350458 163064715033174 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_236,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_236,Next431RowsValues55.gap_236,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_236])

theorem bound_58_59_233 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 58 59 ≤ ((944813958234053831:ℝ)/100000000000000000000)+302890194679/w+186486237430335/w^2 := by
  have hg : 0 ≤ rowGap 233 := by norm_num [rowGap,Next431RowsValues55.gap_233,Next431Gap55.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 233 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((944813958234053831:ℝ)/100000000000000000000) 302890194679 186486237430335 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_233,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_233,Next431RowsValues55.gap_233,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_233])

theorem bound_58_59_235 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 58 59 ≤ ((944241666643628159:ℝ)/100000000000000000000)+361546729884/w+220842680995131/w^2 := by
  have hg : 0 ≤ rowGap 235 := by norm_num [rowGap,Next431RowsValues55.gap_235,Next431Gap55.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 235 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((944241666643628159:ℝ)/100000000000000000000) 361546729884 220842680995131 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_235,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_235,Next431RowsValues55.gap_235,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_235])

theorem bound_59_60_232 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 59 60 ≤ ((8641169079770933:ℝ)/1000000000000000000)+288003287716/w+177328816361731/w^2 := by
  have hg : 0 ≤ rowGap 232 := by norm_num [rowGap,Next431RowsValues55.gap_232,Next431Gap55.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 232 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((8641169079770933:ℝ)/1000000000000000000) 288003287716 177328816361731 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_232,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_232,Next431RowsValues55.gap_232,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_232])

theorem bound_59_60_234 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 59 60 ≤ ((17271327095997671:ℝ)/2000000000000000000)+344294273452/w+210309275773485/w^2 := by
  have hg : 0 ≤ rowGap 234 := by norm_num [rowGap,Next431RowsValues55.gap_234,Next431Gap55.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 234 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((17271327095997671:ℝ)/2000000000000000000) 344294273452 210309275773485 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_234,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_234,Next431RowsValues55.gap_234,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_234])

theorem bound_60_61_231 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 60 61 ≤ ((7832872590844041:ℝ)/1000000000000000000)+273655547203/w+168502582240365/w^2 := by
  have hg : 0 ≤ rowGap 231 := by norm_num [rowGap,Next431RowsValues55.gap_231,Next431Gap55.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 231 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((7832872590844041:ℝ)/1000000000000000000) 273655547203 168502582240365 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_231,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_231,Next431RowsValues55.gap_231,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_231])

theorem bound_60_61_233 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 60 61 ≤ ((156553523097223403:ℝ)/20000000000000000000)+327087752580/w+199806682961073/w^2 := by
  have hg : 0 ≤ rowGap 233 := by norm_num [rowGap,Next431RowsValues55.gap_233,Next431Gap55.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 233 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((156553523097223403:ℝ)/20000000000000000000) 327087752580 199806682961073 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_233,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_233,Next431RowsValues55.gap_233,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_233])

theorem bound_61_62_230 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 61 62 ≤ ((161807222423336973:ℝ)/20000000000000000000)+293030716478/w+180443208815631/w^2 := by
  have hg : 0 ≤ rowGap 230 := by norm_num [rowGap,Next431RowsValues55.gap_230,Next431Gap55.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 230 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((161807222423336973:ℝ)/20000000000000000000) 293030716478 180443208815631 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_230,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_230,Next431RowsValues55.gap_230,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_230])

theorem bound_61_62_232 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 61 62 ≤ ((101059477346153157:ℝ)/12500000000000000000)+350334974681/w+214017536988296/w^2 := by
  have hg : 0 ≤ rowGap 232 := by norm_num [rowGap,Next431RowsValues55.gap_232,Next431Gap55.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 232 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((101059477346153157:ℝ)/12500000000000000000) 350334974681 214017536988296 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_232,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_232,Next431RowsValues55.gap_232,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_232])

theorem bound_62_63_229 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (149/2)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 55 62 63 ≤ ((758528117648050017:ℝ)/100000000000000000000)+284310911020/w+175084691300497/w^2 := by
  have hg : 0 ≤ rowGap 229 := by norm_num [rowGap,Next431RowsValues55.gap_229,Next431Gap55.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled55.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 229 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((758528117648050017:ℝ)/100000000000000000000) 284310911020 175084691300497 hm hc
    (by norm_num [rowGap,Next431RowsValues55.gap_229,Next431Gap55.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues55.row_229,Next431RowsValues55.gap_229,Next431Gap55.S])
    (by norm_num [rowMass,Next431RowsValues55.row_229])
end
end Section4.Next431Rows55
