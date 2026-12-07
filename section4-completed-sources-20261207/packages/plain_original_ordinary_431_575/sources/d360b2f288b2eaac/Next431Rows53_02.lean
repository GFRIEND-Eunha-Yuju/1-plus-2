import Section4.Next431RowsValues53
import Section4.Next431Rows53_01
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Section4.Next431Rows53
open scoped BigOperators Classical
open PlainMiddleWindows PlainPsiWindowRational
open PlainFoldTableCertificate
open OrdinaryLowerParametric OrdinaryLowerNumerical
open Section4Integration.OrdinaryProgressions Section4Integration.OrdinaryCorrections
noncomputable section
open Next431MiddleSource53 Next431MiddleNumeric53

theorem bound_60_61_224 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 60 61 ≤ ((391417698316176399:ℝ)/50000000000000000000)+108157335330/w+58082272256913/w^2 := by
  have hg : 0 ≤ rowGap 224 := by norm_num [rowGap,Next431RowsValues53.gap_224,Next431Gap53.S]
  have hm : windowMass 60 61 ≤ (155531579689236542258202633:ℝ)/10000000000000000000000000000 := by
    rw [show 60 = 61-1 by omega, mass_eq_oddBin 61 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_61 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 60 61 ≤ 30 := by
    rw [show 60 = 61-1 by omega, count_eq_oddBin 61 (by omega) (by omega), PlainFiniteMass76.count_61 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=60) (b:=61)
    (by omega) (by omega) 224 (by omega) hg ((155531579689236542258202633:ℝ)/10000000000000000000000000000) 30
    ((391417698316176399:ℝ)/50000000000000000000) 108157335330 58082272256913 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_224,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_224,Next431RowsValues53.gap_224,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_224])

theorem bound_61_62_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 61 62 ≤ ((809442952855437739:ℝ)/100000000000000000000)+89744536085/w+48799548746139/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues53.gap_220,Next431Gap53.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 220 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((809442952855437739:ℝ)/100000000000000000000) 89744536085 48799548746139 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_220,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_220,Next431RowsValues53.gap_220,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_220])

theorem bound_61_62_223 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 61 62 ≤ ((161711020485850867:ℝ)/20000000000000000000)+116182523708/w+62395730178446/w^2 := by
  have hg : 0 ≤ rowGap 223 := by norm_num [rowGap,Next431RowsValues53.gap_223,Next431Gap53.S]
  have hm : windowMass 61 62 ≤ (160587312613226932504539301:ℝ)/10000000000000000000000000000 := by
    rw [show 61 = 62-1 by omega, mass_eq_oddBin 62 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_62 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 61 62 ≤ 35 := by
    rw [show 61 = 62-1 by omega, count_eq_oddBin 62 (by omega) (by omega), PlainFiniteMass76.count_62 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=61) (b:=62)
    (by omega) (by omega) 223 (by omega) hg ((160587312613226932504539301:ℝ)/10000000000000000000000000000) 35
    ((161711020485850867:ℝ)/20000000000000000000) 116182523708 62395730178446 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_223,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_223,Next431RowsValues53.gap_223,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_223])

theorem bound_62_63_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 62 63 ≤ ((94866573290090699:ℝ)/12500000000000000000)+87362774872/w+47507088007844/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues53.gap_219,Next431Gap53.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 219 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((94866573290090699:ℝ)/12500000000000000000) 87362774872 47507088007844 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_219,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_219,Next431RowsValues53.gap_219,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_219])

theorem bound_62_63_222 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 62 63 ≤ ((94758008986016293:ℝ)/12500000000000000000)+113077966058/w+60732140180060/w^2 := by
  have hg : 0 ≤ rowGap 222 := by norm_num [rowGap,Next431RowsValues53.gap_222,Next431Gap53.S]
  have hm : windowMass 62 63 ≤ (30101233046237629161948601:ℝ)/2000000000000000000000000000 := by
    rw [show 62 = 63-1 by omega, mass_eq_oddBin 63 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_63 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 62 63 ≤ 37 := by
    rw [show 62 = 63-1 by omega, count_eq_oddBin 63 (by omega) (by omega), PlainFiniteMass76.count_63 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=62) (b:=63)
    (by omega) (by omega) 222 (by omega) hg ((30101233046237629161948601:ℝ)/2000000000000000000000000000) 37
    ((94758008986016293:ℝ)/12500000000000000000) 113077966058 60732140180060 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_222,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_222,Next431RowsValues53.gap_222,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_222])

theorem bound_63_64_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 63 64 ≤ ((86812459833482263:ℝ)/10000000000000000000)+104359949151/w+56752939799224/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues53.gap_218,Next431Gap53.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 218 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((86812459833482263:ℝ)/10000000000000000000) 104359949151 56752939799224 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_218,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_218,Next431RowsValues53.gap_218,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_218])

theorem bound_63_64_221 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 63 64 ≤ ((867084867170776183:ℝ)/100000000000000000000)+135171576232/w+72601625126639/w^2 := by
  have hg : 0 ≤ rowGap 221 := by norm_num [rowGap,Next431RowsValues53.gap_221,Next431Gap53.S]
  have hm : windowMass 63 64 ≤ (172088334417330193220954131:ℝ)/10000000000000000000000000000 := by
    rw [show 63 = 64-1 by omega, mass_eq_oddBin 64 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_64 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 63 64 ≤ 48 := by
    rw [show 63 = 64-1 by omega, count_eq_oddBin 64 (by omega) (by omega), PlainFiniteMass76.count_64 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=63) (b:=64)
    (by omega) (by omega) 221 (by omega) hg ((172088334417330193220954131:ℝ)/10000000000000000000000000000) 48
    ((867084867170776183:ℝ)/100000000000000000000) 135171576232 72601625126639 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_221,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_221,Next431RowsValues53.gap_221,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_221])

theorem bound_64_65_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 64 65 ≤ ((371861071922764991:ℝ)/50000000000000000000)+94127922886/w+51190746978879/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues53.gap_217,Next431Gap53.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 217 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((371861071922764991:ℝ)/50000000000000000000) 94127922886 51190746978879 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_217,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_217,Next431RowsValues53.gap_217,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_217])

theorem bound_64_65_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 64 65 ≤ ((185697623567213739:ℝ)/25000000000000000000)+122001900638/w+65530822601957/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues53.gap_220,Next431Gap53.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 220 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((185697623567213739:ℝ)/25000000000000000000) 122001900638 65530822601957 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_220,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_220,Next431RowsValues53.gap_220,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_220])

theorem bound_65_66_216 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 65 66 ≤ ((192778534631804253:ℝ)/25000000000000000000)+101507332276/w+55205705400870/w^2 := by
  have hg : 0 ≤ rowGap 216 := by norm_num [rowGap,Next431RowsValues53.gap_216,Next431Gap53.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 216 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((192778534631804253:ℝ)/25000000000000000000) 101507332276 55205705400870 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_216,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_216,Next431RowsValues53.gap_216,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_216])

theorem bound_65_66_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 65 66 ≤ ((385054600596361507:ℝ)/50000000000000000000)+131466907299/w+70618644335984/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues53.gap_219,Next431Gap53.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 219 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((385054600596361507:ℝ)/50000000000000000000) 131466907299 70618644335984 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_219,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_219,Next431RowsValues53.gap_219,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_219])

theorem bound_66_67_215 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 66 67 ≤ ((756674332918284743:ℝ)/100000000000000000000)+103851536644/w+56481389284914/w^2 := by
  have hg : 0 ≤ rowGap 215 := by norm_num [rowGap,Next431RowsValues53.gap_215,Next431Gap53.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 215 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((756674332918284743:ℝ)/100000000000000000000) 103851536644 56481389284914 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_215,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_215,Next431RowsValues53.gap_215,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_215])

theorem bound_66_67_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 66 67 ≤ ((755653128495605573:ℝ)/100000000000000000000)+134261591884/w+72123527661514/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues53.gap_218,Next431Gap53.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 218 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((755653128495605573:ℝ)/100000000000000000000) 134261591884 72123527661514 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_218,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_218,Next431RowsValues53.gap_218,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_218])

theorem bound_67_68_214 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 67 68 ≤ ((701403994240161169:ℝ)/100000000000000000000)+100519156598/w+54669000893670/w^2 := by
  have hg : 0 ≤ rowGap 214 := by norm_num [rowGap,Next431RowsValues53.gap_214,Next431Gap53.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 214 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((701403994240161169:ℝ)/100000000000000000000) 100519156598 54669000893670 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_214,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_214,Next431RowsValues53.gap_214,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_214])

theorem bound_67_68_217 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (575/8)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 53 67 68 ≤ ((350211153706680401:ℝ)/50000000000000000000)+129756807706/w+69706549077622/w^2 := by
  have hg : 0 ≤ rowGap 217 := by norm_num [rowGap,Next431RowsValues53.gap_217,Next431Gap53.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled53.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 217 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((350211153706680401:ℝ)/50000000000000000000) 129756807706 69706549077622 hm hc
    (by norm_num [rowGap,Next431RowsValues53.gap_217,Next431Gap53.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues53.row_217,Next431RowsValues53.gap_217,Next431Gap53.S])
    (by norm_num [rowMass,Next431RowsValues53.row_217])
end
end Section4.Next431Rows53
