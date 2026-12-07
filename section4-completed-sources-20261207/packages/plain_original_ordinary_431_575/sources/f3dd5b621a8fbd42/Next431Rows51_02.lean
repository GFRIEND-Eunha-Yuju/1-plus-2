import Section4.Next431RowsValues51
import Section4.Next431Rows51_01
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

theorem bound_58_59_215 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 58 59 ≤ ((236150661056440609:ℝ)/25000000000000000000)+32100075742/w+15127352266365/w^2 := by
  have hg : 0 ≤ rowGap 215 := by norm_num [rowGap,Next431RowsValues51.gap_215,Next431Gap51.S]
  have hm : windowMass 58 59 ≤ (11733080524904919278789959:ℝ)/625000000000000000000000000 := by
    rw [show 58 = 59-1 by omega, mass_eq_oddBin 59 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_59 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 58 59 ≤ 28 := by
    rw [show 58 = 59-1 by omega, count_eq_oddBin 59 (by omega) (by omega), PlainFiniteMass76.count_59 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=58) (b:=59)
    (by omega) (by omega) 215 (by omega) hg ((11733080524904919278789959:ℝ)/625000000000000000000000000) 28
    ((236150661056440609:ℝ)/25000000000000000000) 32100075742 15127352266365 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_215,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_215,Next431RowsValues51.gap_215,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_215])

theorem bound_59_60_212 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 59 60 ≤ ((432274568470404491:ℝ)/50000000000000000000)+26024706882/w+12370717122062/w^2 := by
  have hg : 0 ≤ rowGap 212 := by norm_num [rowGap,Next431RowsValues51.gap_212,Next431Gap51.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 212 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((432274568470404491:ℝ)/50000000000000000000) 26024706882 12370717122062 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_212,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_212,Next431RowsValues51.gap_212,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_212])

theorem bound_59_60_214 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 59 60 ≤ ((431965800973026143:ℝ)/50000000000000000000)+30721422928/w+14478172346282/w^2 := by
  have hg : 0 ≤ rowGap 214 := by norm_num [rowGap,Next431RowsValues51.gap_214,Next431Gap51.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 214 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((431965800973026143:ℝ)/50000000000000000000) 30721422928 14478172346282 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_214,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_214,Next431RowsValues51.gap_214,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_214])

theorem bound_60_61_211 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 60 61 ≤ ((195927611336749647:ℝ)/25000000000000000000)+24911136318/w+11841309026483/w^2 := by
  have hg : 0 ≤ rowGap 211 := by norm_num [rowGap,Next431RowsValues51.gap_211,Next431Gap51.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 211 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((195927611336749647:ℝ)/25000000000000000000) 24911136318 11841309026483 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_211,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_211,Next431RowsValues51.gap_211,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_211])

theorem bound_60_61_213 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 60 61 ≤ ((391564223712027003:ℝ)/50000000000000000000)+29373604846/w+13843397086553/w^2 := by
  have hg : 0 ≤ rowGap 213 := by norm_num [rowGap,Next431RowsValues51.gap_213,Next431Gap51.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 213 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((391564223712027003:ℝ)/50000000000000000000) 29373604846 13843397086553 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_213,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_213,Next431RowsValues51.gap_213,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_213])

theorem bound_61_62_210 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 61 62 ≤ ((50593995550271591:ℝ)/6250000000000000000)+26902994087/w+12787808275436/w^2 := by
  have hg : 0 ≤ rowGap 210 := by norm_num [rowGap,Next431RowsValues51.gap_210,Next431Gap51.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 210 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((50593995550271591:ℝ)/6250000000000000000) 26902994087 12787808275436 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_210,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_210,Next431RowsValues51.gap_210,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_210])

theorem bound_61_62_212 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 61 62 ≤ ((808880216209096983:ℝ)/100000000000000000000)+31679009038/w+14930175836971/w^2 := by
  have hg : 0 ≤ rowGap 212 := by norm_num [rowGap,Next431RowsValues51.gap_212,Next431Gap51.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 212 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((808880216209096983:ℝ)/100000000000000000000) 31679009038 14930175836971 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_212,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_212,Next431RowsValues51.gap_212,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_212])

theorem bound_62_63_209 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 62 63 ≤ ((189749335764769969:ℝ)/25000000000000000000)+26327076234/w+12513620322537/w^2 := by
  have hg : 0 ≤ rowGap 209 := by norm_num [rowGap,Next431RowsValues51.gap_209,Next431Gap51.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 209 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((189749335764769969:ℝ)/25000000000000000000) 26327076234 12513620322537 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_209,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_209,Next431RowsValues51.gap_209,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_209])

theorem bound_62_63_211 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 62 63 ≤ ((758387807906809883:ℝ)/100000000000000000000)+30987723912/w+14604281132662/w^2 := by
  have hg : 0 ≤ rowGap 211 := by norm_num [rowGap,Next431RowsValues51.gap_211,Next431Gap51.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 211 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((758387807906809883:ℝ)/100000000000000000000) 30987723912 14604281132662 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_211,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_211,Next431RowsValues51.gap_211,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_211])

theorem bound_63_64_208 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 63 64 ≤ ((868206100461387367:ℝ)/100000000000000000000)+31631046002/w+15033848972981/w^2 := by
  have hg : 0 ≤ rowGap 208 := by norm_num [rowGap,Next431RowsValues51.gap_208,Next431Gap51.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 208 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((868206100461387367:ℝ)/100000000000000000000) 31631046002 15033848972981 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_208,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_208,Next431RowsValues51.gap_208,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_208])

theorem bound_63_64_210 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 63 64 ≤ ((173495876536327019:ℝ)/20000000000000000000)+37212546344/w+17537565634884/w^2 := by
  have hg : 0 ≤ rowGap 210 := by norm_num [rowGap,Next431RowsValues51.gap_210,Next431Gap51.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 210 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((173495876536327019:ℝ)/20000000000000000000) 37212546344 17537565634884 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_210,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_210,Next431RowsValues51.gap_210,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_210])

theorem bound_64_65_207 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 64 65 ≤ ((743799217848084281:ℝ)/100000000000000000000)+28693158005/w+13636510823483/w^2 := by
  have hg : 0 ≤ rowGap 207 := by norm_num [rowGap,Next431RowsValues51.gap_207,Next431Gap51.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 207 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((743799217848084281:ℝ)/100000000000000000000) 28693158005 13636510823483 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_207,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_207,Next431RowsValues51.gap_207,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_207])

theorem bound_64_65_209 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 64 65 ≤ ((743151376332162393:ℝ)/100000000000000000000)+33729834869/w+15895679869168/w^2 := by
  have hg : 0 ≤ rowGap 209 := by norm_num [rowGap,Next431RowsValues51.gap_209,Next431Gap51.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 209 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((743151376332162393:ℝ)/100000000000000000000) 33729834869 15895679869168 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_209,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_209,Next431RowsValues51.gap_209,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_209])

theorem bound_65_66_206 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 65 66 ≤ ((771208304110508479:ℝ)/100000000000000000000)+31072273948/w+14766334674692/w^2 := by
  have hg : 0 ≤ rowGap 206 := by norm_num [rowGap,Next431RowsValues51.gap_206,Next431Gap51.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 206 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((771208304110508479:ℝ)/100000000000000000000) 31072273948 14766334674692 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_206,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_206,Next431RowsValues51.gap_206,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_206])

theorem bound_65_66_208 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1107/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 51 65 66 ≤ ((385251916992898651:ℝ)/50000000000000000000)+36555291718/w+17226285281541/w^2 := by
  have hg : 0 ≤ rowGap 208 := by norm_num [rowGap,Next431RowsValues51.gap_208,Next431Gap51.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled51.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 208 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((385251916992898651:ℝ)/50000000000000000000) 36555291718 17226285281541 hm hc
    (by norm_num [rowGap,Next431RowsValues51.gap_208,Next431Gap51.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues51.row_208,Next431RowsValues51.gap_208,Next431Gap51.S])
    (by norm_num [rowMass,Next431RowsValues51.row_208])
end
end Section4.Next431Rows51
