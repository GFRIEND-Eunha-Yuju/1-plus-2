import Section4.Next431RowsValues54
import Section4.Next431Rows54_02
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

theorem bound_64_65_222 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 64 65 ≤ ((185868143079645087:ℝ)/25000000000000000000)+168641458777/w+97695645725315/w^2 := by
  have hg : 0 ≤ rowGap 222 := by norm_num [rowGap,Next431RowsValues54.gap_222,Next431Gap54.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 222 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((185868143079645087:ℝ)/25000000000000000000) 168641458777 97695645725315 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_222,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_222,Next431RowsValues54.gap_222,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_222])

theorem bound_64_65_223 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 64 65 ≤ ((148633103524370871:ℝ)/20000000000000000000)+184014356860/w+106167969211034/w^2 := by
  have hg : 0 ≤ rowGap 223 := by norm_num [rowGap,Next431RowsValues54.gap_223,Next431Gap54.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 223 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((148633103524370871:ℝ)/20000000000000000000) 184014356860 106167969211034 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_223,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_223,Next431RowsValues54.gap_223,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_223])

theorem bound_64_65_225 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 64 65 ≤ ((742588771851018899:ℝ)/100000000000000000000)+219106275496/w+125394296443282/w^2 := by
  have hg : 0 ≤ rowGap 225 := by norm_num [rowGap,Next431RowsValues54.gap_225,Next431Gap54.S]
  have hm : windowMass 64 65 ≤ (7368198641330887469702879:ℝ)/500000000000000000000000000 := by
    rw [show 64 = 65-1 by omega, mass_eq_oddBin 65 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_65 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 64 65 ≤ 47 := by
    rw [show 64 = 65-1 by omega, count_eq_oddBin 65 (by omega) (by omega), PlainFiniteMass76.count_65 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=64) (b:=65)
    (by omega) (by omega) 225 (by omega) hg ((7368198641330887469702879:ℝ)/500000000000000000000000000) 47
    ((742588771851018899:ℝ)/100000000000000000000) 219106275496 125394296443282 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_225,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_225,Next431RowsValues54.gap_225,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_225])

theorem bound_65_66_221 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 65 66 ≤ ((192709756964608517:ℝ)/25000000000000000000)+181619517245/w+105218969854055/w^2 := by
  have hg : 0 ≤ rowGap 221 := by norm_num [rowGap,Next431RowsValues54.gap_221,Next431Gap54.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 221 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((192709756964608517:ℝ)/25000000000000000000) 181619517245 105218969854055 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_221,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_221,Next431RowsValues54.gap_221,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_221])

theorem bound_65_66_222 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 65 66 ≤ ((385253893681444153:ℝ)/50000000000000000000)+198141880914/w+114324691806219/w^2 := by
  have hg : 0 ≤ rowGap 222 := by norm_num [rowGap,Next431RowsValues54.gap_222,Next431Gap54.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 222 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((385253893681444153:ℝ)/50000000000000000000) 198141880914 114324691806219 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_222,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_222,Next431RowsValues54.gap_222,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_222])

theorem bound_65_66_224 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 65 66 ≤ ((48117786660147007:ℝ)/6250000000000000000)+235893353765/w+135008962922178/w^2 := by
  have hg : 0 ≤ rowGap 224 := by norm_num [rowGap,Next431RowsValues54.gap_224,Next431Gap54.S]
  have hm : windowMass 65 66 ≤ (152722632773852496339836053:ℝ)/10000000000000000000000000000 := by
    rw [show 65 = 66-1 by omega, mass_eq_oddBin 66 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_66 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 65 66 ≤ 55 := by
    rw [show 65 = 66-1 by omega, count_eq_oddBin 66 (by omega) (by omega), PlainFiniteMass76.count_66 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=65) (b:=66)
    (by omega) (by omega) 224 (by omega) hg ((152722632773852496339836053:ℝ)/10000000000000000000000000000) 55
    ((48117786660147007:ℝ)/6250000000000000000) 235893353765 135008962922178 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_224,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_224,Next431RowsValues54.gap_224,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_224])

theorem bound_66_67_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 66 67 ≤ ((756392193689998897:ℝ)/100000000000000000000)+185347167365/w+107383779789506/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues54.gap_220,Next431Gap54.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 220 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((756392193689998897:ℝ)/100000000000000000000) 185347167365 107383779789506 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_220,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_220,Next431RowsValues54.gap_220,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_220])

theorem bound_66_67_221 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 66 67 ≤ ((756052835667176929:ℝ)/100000000000000000000)+202244558246/w+116697402929043/w^2 := by
  have hg : 0 ≤ rowGap 221 := by norm_num [rowGap,Next431RowsValues54.gap_221,Next431Gap54.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 221 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((756052835667176929:ℝ)/100000000000000000000) 202244558246 116697402929043 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_221,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_221,Next431RowsValues54.gap_221,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_221])

theorem bound_66_67_223 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 66 67 ≤ ((755415832832808517:ℝ)/100000000000000000000)+240744716533/w+137792470678150/w^2 := by
  have hg : 0 ≤ rowGap 223 := by norm_num [rowGap,Next431RowsValues54.gap_223,Next431Gap54.S]
  have hm : windowMass 66 67 ≤ (74896557780695110846895299:ℝ)/5000000000000000000000000000 := by
    rw [show 66 = 67-1 by omega, mass_eq_oddBin 67 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_67 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 66 67 ≤ 61 := by
    rw [show 66 = 67-1 by omega, count_eq_oddBin 67 (by omega) (by omega), PlainFiniteMass76.count_67 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=66) (b:=67)
    (by omega) (by omega) 223 (by omega) hg ((74896557780695110846895299:ℝ)/5000000000000000000000000000) 61
    ((755415832832808517:ℝ)/100000000000000000000) 240744716533 137792470678150 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_223,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_223,Next431RowsValues54.gap_223,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_223])

theorem bound_67_68_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 67 68 ≤ ((701130160344528513:ℝ)/100000000000000000000)+178948965003/w+103681397825031/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues54.gap_219,Next431Gap54.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 219 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((701130160344528513:ℝ)/100000000000000000000) 178948965003 103681397825031 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_219,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_219,Next431RowsValues54.gap_219,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_219])

theorem bound_67_68_220 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 67 68 ≤ ((700802693426840551:ℝ)/100000000000000000000)+195246545999/w+112664949287350/w^2 := by
  have hg : 0 ≤ rowGap 220 := by norm_num [rowGap,Next431RowsValues54.gap_220,Next431Gap54.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 220 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((700802693426840551:ℝ)/100000000000000000000) 195246545999 112664949287350 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_220,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_220,Next431RowsValues54.gap_220,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_220])

theorem bound_67_68_222 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 67 68 ≤ ((350093633026264137:ℝ)/50000000000000000000)+232416426915/w+133032368647237/w^2 := by
  have hg : 0 ≤ rowGap 222 := by norm_num [rowGap,Next431RowsValues54.gap_222,Next431Gap54.S]
  have hm : windowMass 67 68 ≤ (69392188151827727560821219:ℝ)/5000000000000000000000000000 := by
    rw [show 67 = 68-1 by omega, mass_eq_oddBin 68 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_68 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 67 68 ≤ 64 := by
    rw [show 67 = 68-1 by omega, count_eq_oddBin 68 (by omega) (by omega), PlainFiniteMass76.count_68 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=67) (b:=68)
    (by omega) (by omega) 222 (by omega) hg ((69392188151827727560821219:ℝ)/5000000000000000000000000000) 64
    ((350093633026264137:ℝ)/50000000000000000000) 232416426915 133032368647237 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_222,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_222,Next431RowsValues54.gap_222,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_222])

theorem bound_68_69_218 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 68 69 ≤ ((152720632362271817:ℝ)/20000000000000000000)+203215395857/w+117746169751393/w^2 := by
  have hg : 0 ≤ rowGap 218 := by norm_num [rowGap,Next431RowsValues54.gap_218,Next431Gap54.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 218 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((152720632362271817:ℝ)/20000000000000000000) 203215395857 117746169751393 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_218,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_218,Next431RowsValues54.gap_218,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_218])

theorem bound_68_69_219 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 68 69 ≤ ((381615084719931159:ℝ)/50000000000000000000)+221780649891/w+127981725440272/w^2 := by
  have hg : 0 ≤ rowGap 219 := by norm_num [rowGap,Next431RowsValues54.gap_219,Next431Gap54.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 219 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((381615084719931159:ℝ)/50000000000000000000) 221780649891 127981725440272 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_219,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_219,Next431RowsValues54.gap_219,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_219])

theorem bound_68_69_221 {N : ℕ} (hlo : 237/4 ≤ Real.log (N:ℝ))
    (hhi : Real.log (N:ℝ) ≤ (293/4)) (w : ℝ) (hw : 0 < w) (hs : w ≤ Real.sqrt (N:ℝ)) :
    Next361MiddleWindows.windowSum N 54 68 69 ≤ ((190632858094789347:ℝ)/25000000000000000000)+264026500607/w+151132702154006/w^2 := by
  have hg : 0 ≤ rowGap 221 := by norm_num [rowGap,Next431RowsValues54.gap_221,Next431Gap54.S]
  have hm : windowMass 68 69 ≤ (18884586099853830782423301:ℝ)/1250000000000000000000000000 := by
    rw [show 68 = 69-1 by omega, mass_eq_oddBin 69 (by omega) (by omega)]
    convert PlainFiniteMass76.mass_69 165 (by omega) using 1 <;> norm_num
  have hc : windowCount 68 69 ≤ 79 := by
    rw [show 68 = 69-1 by omega, count_eq_oddBin 69 (by omega) (by omega), PlainFiniteMass76.count_69 165 (by omega)]
    norm_num
  exact Next431Scaled54.row_window_bound_coeffs hlo hhi w hw hs (a:=68) (b:=69)
    (by omega) (by omega) 221 (by omega) hg ((18884586099853830782423301:ℝ)/1250000000000000000000000000) 79
    ((190632858094789347:ℝ)/25000000000000000000) 264026500607 151132702154006 hm hc
    (by norm_num [rowGap,Next431RowsValues54.gap_221,Next431Gap54.S])
    (by norm_num [rowGap,rowMass,rowMoment,Next431RowsValues54.row_221,Next431RowsValues54.gap_221,Next431Gap54.S])
    (by norm_num [rowMass,Next431RowsValues54.row_221])
end
end Section4.Next431Rows54
