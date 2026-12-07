import Section4.Next431RowsValues52
import Section4.Next431Rows52_01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows52
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource52 Next431MiddleNumeric52

theorem bound_59_60_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 59 60 ≤ ((864164655613743927:ℝ)/100000000000000000000)+58282431648/w+29659449355466/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues52.gap_219,Next431Gap52.S]
  have hm : windowMass 59 60 ≤ (171639285695571983062391749:ℝ)/10000000000000000000000000000 := by
    rw [show 59 = 60-1 by omega, mass_eq_oddBin 60 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_60 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 59 60 ≤ 29 := by
    rw [show 59 = 60-1 by omega, count_eq_oddBin 60 (by omega) (by omega), PlainFiniteMass76.count_60 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=59) (b:=60)
    (by omega) (by omega) 219 (by omega) hg ((171639285695571983062391749:ℝ)/10000000000000000000000000000) 29
    ((864164655613743927:ℝ)/100000000000000000000) 58282431648 29659449355466 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_219,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_219,Next431RowsValues52.gap_219,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_219])

theorem bound_60_61_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 60 61 ≤ ((156788481555024609:ℝ)/20000000000000000000)+46847335699/w+24044412276487/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues52.gap_216,Next431Gap52.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 216 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((156788481555024609:ℝ)/20000000000000000000) 46847335699 24044412276487 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_216,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_216,Next431RowsValues52.gap_216,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_216])

theorem bound_60_61_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 60 61 ≤ ((156669442889386063:ℝ)/20000000000000000000)+55551080119/w+28271308491464/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues52.gap_218,Next431Gap52.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 218 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((156669442889386063:ℝ)/20000000000000000000) 55551080119 28271308491464 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_218,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_218,Next431RowsValues52.gap_218,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_218])

theorem bound_61_62_215 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 61 62 ≤ ((101218951359359053:ℝ)/12500000000000000000)+50422117901/w+25880014745716/w^2 := by
  have hg : 0 ≤ rowGap 215 := by norm_num [rowGap,Next431RowsValues52.gap_215,Next431Gap52.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 215 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((101218951359359053:ℝ)/12500000000000000000) 50422117901 25880014745716 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_215,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_215,Next431RowsValues52.gap_215,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_215])

theorem bound_61_62_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 61 62 ≤ ((161822410438160419:ℝ)/20000000000000000000)+59749873233/w+30409794600202/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues52.gap_217,Next431Gap52.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 217 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((161822410438160419:ℝ)/20000000000000000000) 59749873233 30409794600202 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_217,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_217,Next431RowsValues52.gap_217,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_217])

theorem bound_62_63_214 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 62 63 ≤ ((379617508855467211:ℝ)/50000000000000000000)+49208178601/w+25257504650180/w^2 := by
  have hg : 0 ≤ rowGap 214 := by norm_num [rowGap,Next431RowsValues52.gap_214,Next431Gap52.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 214 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((379617508855467211:ℝ)/50000000000000000000) 49208178601 25257504650180 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_214,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_214,Next431RowsValues52.gap_214,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_214])

theorem bound_62_63_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 62 63 ≤ ((23706633604588357:ℝ)/3125000000000000000)+58264128273/w+29654775141000/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues52.gap_216,Next431Gap52.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 216 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((23706633604588357:ℝ)/3125000000000000000) 58264128273 29654775141000 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_216,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_216,Next431RowsValues52.gap_216,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_216])

theorem bound_63_64_213 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 63 64 ≤ ((6947891120282349:ℝ)/800000000000000000)+58937782697/w+30251558878462/w^2 := by
  have hg : 0 ≤ rowGap 213 := by norm_num [rowGap,Next431RowsValues52.gap_213,Next431Gap52.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 213 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((6947891120282349:ℝ)/800000000000000000) 58937782697 30251558878462 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_213,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_213,Next431RowsValues52.gap_213,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_213])

theorem bound_63_64_215 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 63 64 ≤ ((867744803369536381:ℝ)/100000000000000000000)+69731704595/w+35492591651267/w^2 := by
  have hg : 0 ≤ rowGap 215 := by norm_num [rowGap,Next431RowsValues52.gap_215,Next431Gap52.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 215 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((867744803369536381:ℝ)/100000000000000000000) 69731704595 35492591651267 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_215,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_215,Next431RowsValues52.gap_215,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_215])

theorem bound_64_65_211 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 64 65 ≤ ((744392689313602597:ℝ)/100000000000000000000)+49080337534/w+25297134206760/w^2 := by
  have hg : 0 ≤ rowGap 211 := by norm_num [rowGap,Next431RowsValues52.gap_211,Next431Gap52.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 211 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((744392689313602597:ℝ)/100000000000000000000) 49080337534 25297134206760 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_211,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_211,Next431RowsValues52.gap_211,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_211])

theorem bound_64_65_214 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 64 65 ≤ ((148676817786313533:ℝ)/20000000000000000000)+63033222461/w+32083857258337/w^2 := by
  have hg : 0 ≤ rowGap 214 := by norm_num [rowGap,Next431RowsValues52.gap_214,Next431Gap52.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 214 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((148676817786313533:ℝ)/20000000000000000000) 63033222461 32083857258337 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_214,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_214,Next431RowsValues52.gap_214,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_214])

theorem bound_65_66_211 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 65 66 ≤ ((771461362970578367:ℝ)/100000000000000000000)+57676887520/w+29603029390890/w^2 := by
  have hg : 0 ≤ rowGap 211 := by norm_num [rowGap,Next431RowsValues52.gap_211,Next431Gap52.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 211 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((771461362970578367:ℝ)/100000000000000000000) 57676887520 29603029390890 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_211,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_211,Next431RowsValues52.gap_211,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_211])

theorem bound_65_66_213 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 65 66 ≤ ((385376290797232811:ℝ)/50000000000000000000)+68100662702/w+34663244548238/w^2 := by
  have hg : 0 ≤ rowGap 213 := by norm_num [rowGap,Next431RowsValues52.gap_213,Next431Gap52.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 213 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((385376290797232811:ℝ)/50000000000000000000) 68100662702 34663244548238 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_213,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_213,Next431RowsValues52.gap_213,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_213])

theorem bound_66_67_209 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 66 67 ≤ ((151484195983631343:ℝ)/20000000000000000000)+54402568553/w+28037846729591/w^2 := by
  have hg : 0 ≤ rowGap 209 := by norm_num [rowGap,Next431RowsValues52.gap_209,Next431Gap52.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 209 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((151484195983631343:ℝ)/20000000000000000000) 54402568553 28037846729591 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_209,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_209,Next431RowsValues52.gap_209,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_209])

theorem bound_66_67_212 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (1129/16)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 52 66 67 ≤ ((378155067373999161:ℝ)/50000000000000000000)+69766499601/w+35510787590291/w^2 := by
  have hg : 0 ≤ rowGap 212 := by norm_num [rowGap,Next431RowsValues52.gap_212,Next431Gap52.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled52.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 212 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((378155067373999161:ℝ)/50000000000000000000) 69766499601 35510787590291 hm hc
    (by norm_num [rowGap,Next431RowsValues52.gap_212,Next431Gap52.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues52.row_212,Next431RowsValues52.gap_212,Next431Gap52.S])
    (by norm_num [rowMass,Next431RowsValues52.row_212])
end
end Section4.Next431Rows52
